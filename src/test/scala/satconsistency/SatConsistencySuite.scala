package satconsistency

import munit.FunSuite
import SatConsistency._

/**
 * Logical consistency: a contradiction entailed by the rules is detected however deep or indirect, the
 * reported core is minimum-cardinality at rule granularity, and consistent sets return a real witness.
 * The load-bearing test is `brute-force cross-check`: it decides hundreds of random instances by full
 * enumeration and asserts DPLL agrees.
 */
class SatConsistencySuite extends FunSuite {

  // Evaluate a formula under a total assignment (test-side oracle; independent of the solver).
  private def eval(f: Formula, a: Map[String, Boolean]): Boolean = f match {
    case Var(n)        => a.getOrElse(n, false)
    case Not(g)        => !eval(g, a)
    case And(gs)       => gs.forall(eval(_, a))
    case Or(gs)        => gs.exists(eval(_, a))
    case Implies(x, y) => !eval(x, a) || eval(y, a)
    case Iff(x, y)     => eval(x, a) == eval(y, a)
  }

  private def satisfiesAll(rules: List[Rule], a: Map[String, Boolean]): Boolean =
    rules.forall(r => eval(r.formula, a))

  // Brute-force: is there ANY assignment over `vars` satisfying every rule?
  private def bruteConsistent(rules: List[Rule], vars: List[String]): Boolean = {
    val k = vars.size
    (0 until (1 << k)).exists { mask =>
      val a = vars.zipWithIndex.map { case (nm, i) => nm -> (((mask >> i) & 1) == 1) }.toMap
      satisfiesAll(rules, a)
    }
  }

  test("empty rule set is trivially consistent") {
    val r = check(Nil)
    assert(r.consistent)
    assertEquals(r.status, Consistent: Status)
  }

  test("direct P and not-P: contradiction, core is exactly those two rules") {
    val r = check(List(fact("r1", "P"), fact("r2", "P", truth = false)))
    assert(!r.consistent)
    assertEquals(r.status, Contradiction: Status)
    assertEquals(r.conflictingRules.toSet, Set("r1", "r2"))
    assertEquals(r.minToDrop, 1)
  }

  test("depth does not matter: a long implication chain is caught, whole chain is the minimal core") {
    // P1 true; P1->P2->...->P10; P10 false.  Contradiction surfaces only after chaining all 10 steps.
    val n = 10
    val head = fact("assert-P1", "P1", truth = true)
    val chain = (1 until n).map(i => Rule(s"step-$i", implies(v(s"P$i"), v(s"P${i + 1}")))).toList
    val tail = fact(s"deny-P$n", s"P$n", truth = false)
    val rules = head :: chain ::: List(tail)
    val r = check(rules)
    assert(!r.consistent, "the deep contradiction must be detected")
    // Every rule is load-bearing: removing any one makes it satisfiable, so the smallest core is all of them.
    assertEquals(r.conflictingRules.size, rules.size)
    assertEquals(r.conflictingRules.toSet, rules.map(_.id).toSet)
    assertEquals(r.minToDrop, 1)
  }

  test("no two rules disagree, yet all four are jointly unsatisfiable") {
    // (A∨B) (A∨¬B) (¬A∨B) (¬A∨¬B): any three are satisfiable; the four together are not.
    val rules = List(
      Rule("c1", or(v("A"), v("B"))),
      Rule("c2", or(v("A"), not(v("B")))),
      Rule("c3", or(not(v("A")), v("B"))),
      Rule("c4", or(not(v("A")), not(v("B"))))
    )
    val r = check(rules)
    assert(!r.consistent)
    assertEquals(r.conflictingRules.toSet, Set("c1", "c2", "c3", "c4"))
    assertEquals(r.minToDrop, 1) // dropping any single clause restores satisfiability
    assertEquals(r.incoherenceIndex, 25) // round(100 * 1/4)
    // Confirm the "any three satisfiable" claim directly.
    rules.combinations(3).foreach { three =>
      assert(check(three).consistent, s"three rules should be satisfiable: ${three.map(_.id)}")
    }
  }

  test("smallest core ignores satisfiable distractor rules") {
    val rules = List(
      fact("noise-1", "X"),
      Rule("noise-2", implies(v("X"), v("Y"))),
      fact("bad-a", "Z", truth = true),
      Rule("noise-3", or(v("Y"), v("W"))),
      fact("bad-b", "Z", truth = false),
      Rule("noise-4", implies(v("W"), v("X")))
    )
    val r = check(rules)
    assert(!r.consistent)
    assertEquals(r.conflictingRules.toSet, Set("bad-a", "bad-b"))
    assert(!r.conflictingRules.exists(_.startsWith("noise")), "distractors must never appear in the core")
  }

  test("consistent set returns a model that actually satisfies every rule") {
    val rules = List(
      fact("a", "P"),
      Rule("b", implies(v("P"), v("Q"))),
      Rule("c", implies(v("Q"), v("R"))),
      Rule("d", or(not(v("R")), v("S")))
    )
    val r = check(rules)
    assert(r.consistent)
    assert(satisfiesAll(rules, r.model), s"returned model must satisfy all rules: ${r.model}")
    assertEquals(r.incoherenceIndex, 0)
  }

  test("iff is handled: P iff Q with P true and Q false is a contradiction") {
    val r = check(List(Rule("equiv", iff(v("P"), v("Q"))), fact("p", "P"), fact("q", "Q", truth = false)))
    assert(!r.consistent)
    assertEquals(r.conflictingRules.toSet, Set("equiv", "p", "q"))
  }

  test("MaxSAT degree: two independent contradictions require dropping two rules") {
    val rules = List(
      fact("a1", "A"), fact("a2", "A", truth = false), // clash 1
      fact("b1", "B"), fact("b2", "B", truth = false)  // clash 2 (independent)
    )
    val r = check(rules)
    assert(!r.consistent)
    assertEquals(r.minToDrop, 2) // one drop clears only one clash
    // The smallest single core is one of the two pairs (both size 2).
    assertEquals(r.conflictingRules.size, 2)
  }

  test("escalation: when DPLL bails at the node budget, the SMT engine decides instead") {
    val rules = List(fact("r1", "P"), fact("r2", "P", truth = false)) // UNSAT
    // Zero budget → plain DPLL gives up with no answer.
    assertEquals(check(rules, nodeBudget = 0L).status, BudgetExceeded: Status)
    // Same zero budget, but escalate to the CDCL engine → decided, with the core.
    val r = checkRobust(rules, nodeBudget = 0L)
    assert(!r.consistent, "SMT escalation must still catch the contradiction")
    assertEquals(r.conflictingRules.toSet, Set("r1", "r2"))
  }

  test("brute-force cross-check: DPLL agrees with full enumeration on random instances") {
    val rnd = new scala.util.Random(20260828L)
    val vars = (0 until 7).map(i => s"v$i").toList
    var contradictions = 0
    val instances = 250
    (1 to instances).foreach { _ =>
      val m = 1 + rnd.nextInt(7) // 1..7 rules
      val rules = (0 until m).map { j =>
        val width = 1 + rnd.nextInt(3) // clause of 1..3 literals
        val lits = (0 until width).map { _ =>
          val name = vars(rnd.nextInt(vars.size))
          if (rnd.nextBoolean()) v(name) else not(v(name))
        }.toList
        Rule(s"r$j", Or(lits))
      }.toList
      val got = check(rules).consistent
      val expected = bruteConsistent(rules, vars)
      assertEquals(got, expected, s"disagreement on rules: ${rules.map(_.formula)}")
      if (!expected) contradictions += 1
    }
    // Sanity: the random generator actually produced a mix of both verdicts.
    assert(contradictions > 0 && contradictions < instances,
      s"expected a mix of sat/unsat, got $contradictions unsat of $instances")
  }
}
