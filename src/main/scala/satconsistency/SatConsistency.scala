package satconsistency

/**
 * Propositional consistency checking with a smallest unsatisfiable core.
 *
 * Give it a set of named rules, each a Boolean formula over shared propositions. It answers:
 *
 *   - consistent?         is there an assignment of truth values satisfying every rule at once?
 *   - conflictingRules    if not, a SMALLEST set of rules that already clash (a minimum-cardinality
 *                         unsatisfiable core), reported as rule ids, never as clauses or variables.
 *   - minToDrop           the fewest rules you would have to remove to make the set consistent again
 *                         (the MaxSAT degree). incoherenceIndex scales this to 0..100.
 *   - model               when consistent, a satisfying assignment (the witness).
 *
 * COMPLETENESS. The solver is a complete DPLL (unit propagation, pure-literal elimination, branching)
 * over classical propositional logic. A contradiction is found however many rules or inference steps it
 * takes to surface: a deep implication chain, or a clash among four rules where no three disagree, is
 * found with the same certainty as a direct P and not-P. The guarantee is over the rules as encoded. It
 * says nothing about facts the rules leave out.
 *
 * SCALE. This is built for small instances: tens of rules and variables. DPLL is exponential in the
 * worst case, so every search is bounded by a node budget. An instance that exhausts the budget returns
 * an explicit BudgetExceeded, or is handed to a CDCL engine when `checkRobust` is used.
 */
object SatConsistency {

  // ── Formula language (what a rule is) ──────────────────────────────────────
  sealed trait Formula
  final case class Var(name: String) extends Formula
  final case class Not(f: Formula) extends Formula
  final case class And(fs: List[Formula]) extends Formula
  final case class Or(fs: List[Formula]) extends Formula
  final case class Implies(a: Formula, b: Formula) extends Formula
  final case class Iff(a: Formula, b: Formula) extends Formula

  /** Convenience constructors. */
  def v(name: String): Formula = Var(name)
  def not(f: Formula): Formula = Not(f)
  def and(fs: Formula*): Formula = And(fs.toList)
  def or(fs: Formula*): Formula = Or(fs.toList)
  def implies(a: Formula, b: Formula): Formula = Implies(a, b)
  def iff(a: Formula, b: Formula): Formula = Iff(a, b)

  /** A named rule. `id` is what a human sees in a conflict report; it never leaks clause structure. */
  final case class Rule(id: String, formula: Formula)

  /** A fact: proposition `name` is asserted true (or, with truth=false, asserted false). */
  def fact(id: String, name: String, truth: Boolean = true): Rule =
    Rule(id, if (truth) Var(name) else Not(Var(name)))

  /** Human-readable rendering of a rule's formula, so a person can confirm what is being checked. */
  def render(f: Formula): String = {
    def wrap(g: Formula): String = g match {
      case Var(_) | Not(Var(_)) => render(g)
      case _                    => s"(${render(g)})"
    }
    f match {
      case Var(n)       => n
      case Not(Var(n))  => s"¬$n"
      case Not(g)       => s"¬${wrap(g)}"
      case And(Nil)     => "⊤"
      case And(gs)      => gs.map(wrap).mkString(" ∧ ")
      case Or(Nil)      => "⊥"
      case Or(gs)       => gs.map(wrap).mkString(" ∨ ")
      case Implies(a, b) => s"${wrap(a)} → ${wrap(b)}"
      case Iff(a, b)     => s"${wrap(a)} ↔ ${wrap(b)}"
    }
  }

  sealed trait Status
  case object Consistent extends Status
  case object Contradiction extends Status
  case object BudgetExceeded extends Status

  final case class Result(
    status: Status,
    consistent: Boolean,
    conflictingRules: List[String],   // minimum-cardinality core (rule ids); empty when consistent
    minToDrop: Int,                   // MaxSAT degree: fewest rules to remove to regain consistency
    incoherenceIndex: Int,            // 0..100, = round(100 * minToDrop / rulesChecked)
    model: Map[String, Boolean],      // a satisfying assignment when consistent; empty otherwise
    rulesChecked: Int
  )

  private val DefaultNodeBudget: Long = 500000L

  // ── Public entry point ─────────────────────────────────────────────────────
  /** The same check, but any solve DPLL cannot finish within its budget is handed to SMTInterpol's CDCL
   *  engine. Ordinary instances never leave the DPLL path. */
  def checkRobust(rules: List[Rule], nodeBudget: Long = DefaultNodeBudget): Result =
    check(rules, nodeBudget, altSolver = Some(cs => SmtBoolean.sat(cs)))

  /** `altSolver`, when given, decides any clause set DPLL abandons at the node budget (None). Default
   *  None keeps the pure, dependency-free DPLL behavior unchanged. */
  def check(rules: List[Rule], nodeBudget: Long = DefaultNodeBudget,
            altSolver: Option[List[Set[Int]] => Option[Boolean]] = None): Result = {
    val n = rules.size
    if (n == 0) return Result(Consistent, consistent = true, Nil, 0, 0, Map.empty, 0)

    // Compile each rule to CNF once. Shared name→int index across all rules.
    val index = scala.collection.mutable.LinkedHashMap.empty[String, Int]
    def idOf(name: String): Int = index.getOrElseUpdate(name, index.size + 1)
    // ruleClauses(i) = the CNF (list of signed-int clauses) contributed by rules(i).
    val ruleClauses: Vector[List[Set[Int]]] = rules.toVector.map(r => toCnf(r.formula, idOf))

    val budget = new Budget(nodeBudget)
    def satOfSubset(ids: List[Int]): Option[Boolean] = {
      val cs = ids.flatMap(ruleClauses(_))
      solve(cs, budget).orElse(altSolver.flatMap(f => f(cs))) // DPLL first; escalate only on budget-out
    }

    val allIds = rules.indices.toList

    // 1) Whole-set decision.
    satOfSubset(allIds) match {
      case None => Result(BudgetExceeded, consistent = false, Nil, 0, 0, Map.empty, n)
      case Some(true) =>
        // Consistent: recover a witnessing model over all named propositions.
        val model = solveModel(allIds.flatMap(ruleClauses(_)), index.toMap, budget).getOrElse(Map.empty)
        Result(Consistent, consistent = true, Nil, 0, 0, model, n)
      case Some(false) =>
        // 2) Smallest core: least k with an unsatisfiable subset of size k (iterative deepening).
        val core = smallestUnsatSubset(allIds, satOfSubset, n)
        // 3) minToDrop: least d with a satisfiable subset that keeps n-d rules.
        val drop = fewestToDrop(allIds, satOfSubset, n)
        (core, drop) match {
          case (Some(c), Some(d)) =>
            val ids = c.map(rules(_).id)
            Result(Contradiction, consistent = false, ids, d, pct(d, n), Map.empty, n)
          case _ =>
            Result(BudgetExceeded, consistent = false, Nil, 0, 0, Map.empty, n)
        }
    }
  }

  private def pct(part: Int, whole: Int): Int =
    if (whole <= 0) 0 else math.round(100.0 * part / whole).toInt

  // Least-size unsatisfiable subset. Deepens from k=1; contradictions almost always have a tiny core.
  private def smallestUnsatSubset(
      allIds: List[Int], sat: List[Int] => Option[Boolean], n: Int): Option[List[Int]] = {
    var k = 1
    while (k <= n) {
      val it = allIds.combinations(k)
      while (it.hasNext) {
        val subset = it.next()
        sat(subset) match {
          case Some(false) => return Some(subset)
          case Some(true)  => () // keep looking at this size
          case None        => return None // budget out
        }
      }
      k += 1
    }
    None
  }

  // Fewest rules to remove so the remainder is satisfiable. Deepens from d=1 (whole set is already UNSAT).
  private def fewestToDrop(
      allIds: List[Int], sat: List[Int] => Option[Boolean], n: Int): Option[Int] = {
    var d = 1
    while (d <= n) {
      val keep = n - d
      val it = allIds.combinations(keep)
      while (it.hasNext) {
        val subset = it.next()
        sat(subset) match {
          case Some(true)  => return Some(d)
          case Some(false) => () // keep looking at this drop-count
          case None        => return None // budget out
        }
      }
      d += 1
    }
    Some(n) // dropping everything (empty set) is trivially satisfiable
  }

  // ── DPLL over signed-int clauses ───────────────────────────────────────────
  // A clause is a Set[Int] of nonzero signed var ids (+i = var i true, -i = var i false).
  private final class Budget(var remaining: Long)
  private object BudgetOut extends scala.util.control.ControlThrowable

  /** Some(true)=SAT, Some(false)=UNSAT, None=node budget exceeded. */
  private def solve(clauses: List[Set[Int]], budget: Budget): Option[Boolean] =
    try Some(dpllImpl(normalize(clauses))(budget).isDefined)
    catch { case BudgetOut => None }

  // Model-returning solve, filling unconstrained propositions with `false`.
  private def solveModel(
      clauses: List[Set[Int]], index: Map[String, Int], budget: Budget): Option[Map[String, Boolean]] =
    try dpllImpl(normalize(clauses))(budget).map { lits =>
      val assigned = lits.map(l => math.abs(l) -> (l > 0)).toMap
      index.map { case (name, id) => name -> assigned.getOrElse(id, false) }
    } catch { case BudgetOut => None }

  // Drop tautological clauses (contain both i and -i); a present empty clause makes it trivially UNSAT.
  private def normalize(clauses: List[Set[Int]]): List[Set[Int]] =
    clauses.filterNot(c => c.exists(l => c.contains(-l)))

  // Standard recursive DPLL. Returns the chosen literals (a partial model) or None if UNSAT.
  private def dpllImpl(clauses: List[Set[Int]])(implicit budget: Budget): Option[List[Int]] = {
    budget.remaining -= 1
    if (budget.remaining < 0) throw BudgetOut
    if (clauses.isEmpty) return Some(Nil)
    if (clauses.exists(_.isEmpty)) return None
    // Unit propagation.
    clauses.find(_.size == 1) match {
      case Some(unit) =>
        val l = unit.head
        dpllImpl(assignLit(clauses, l))(budget).map(l :: _)
      case None =>
        // Pure-literal elimination.
        pureLiteral(clauses) match {
          case Some(l) => dpllImpl(assignLit(clauses, l))(budget).map(l :: _)
          case None =>
            val l = clauses.head.head // decision literal
            dpllImpl(assignLit(clauses, l))(budget).map(l :: _)
              .orElse(dpllImpl(assignLit(clauses, -l))(budget).map(-l :: _))
        }
    }
  }

  // Assign literal l true: satisfied clauses drop out; the falsified literal -l is removed from the rest.
  private def assignLit(clauses: List[Set[Int]], l: Int): List[Set[Int]] =
    clauses.filterNot(_.contains(l)).map(_ - (-l))

  private def pureLiteral(clauses: List[Set[Int]]): Option[Int] = {
    val lits = clauses.iterator.flatten.toSet
    lits.find(l => !lits.contains(-l))
  }

  // ── Formula → CNF (list of signed-int clauses), introducing NO auxiliary variables ────────────────
  private def toCnf(f: Formula, idOf: String => Int): List[Set[Int]] = {
    val clauses = cnfClauses(nnf(elimImp(f)))
    clauses.map(_.map { case (name, pos) => if (pos) idOf(name) else -idOf(name) })
      .filterNot(c => c.exists(l => c.contains(-l))) // drop tautologies
  }

  private type LitPair = (String, Boolean) // (proposition, polarity)

  private def elimImp(f: Formula): Formula = f match {
    case Implies(a, b) => Or(List(Not(elimImp(a)), elimImp(b)))
    case Iff(a, b) =>
      val (ea, eb) = (elimImp(a), elimImp(b))
      And(List(Or(List(Not(ea), eb)), Or(List(Not(eb), ea))))
    case Not(g)  => Not(elimImp(g))
    case And(gs) => And(gs.map(elimImp))
    case Or(gs)  => Or(gs.map(elimImp))
    case other   => other
  }

  // Negation normal form: push negations to the leaves.
  private def nnf(f: Formula): Formula = f match {
    case Not(Not(g))  => nnf(g)
    case Not(And(gs)) => Or(gs.map(g => nnf(Not(g))))
    case Not(Or(gs))  => And(gs.map(g => nnf(Not(g))))
    case Not(g)       => Not(nnf0(g))
    case And(gs)      => And(gs.map(nnf))
    case Or(gs)       => Or(gs.map(nnf))
    case other        => other
  }
  // nnf of a formula known to sit directly under a Not that could not be pushed further (a Var).
  private def nnf0(f: Formula): Formula = f match {
    case Var(_) => f
    case other  => nnf(other)
  }

  // CNF of an NNF formula: distribute Or over And. No aux vars, so clauses name only real propositions.
  private def cnfClauses(f: Formula): List[Set[LitPair]] = f match {
    case Var(n)      => List(Set((n, true)))
    case Not(Var(n)) => List(Set((n, false)))
    case And(gs)     => gs.flatMap(cnfClauses)
    case Or(gs) =>
      gs.map(cnfClauses) match {
        case Nil => List(Set.empty[LitPair]) // empty Or = false
        case lists => lists.reduce((a, b) => for (c1 <- a; c2 <- b) yield c1 ++ c2)
      }
    case other => sys.error(s"cnfClauses expects NNF, got $other")
  }
}
