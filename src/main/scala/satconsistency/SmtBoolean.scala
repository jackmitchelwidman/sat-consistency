package satconsistency

import de.uni_freiburg.informatik.ultimate.smtinterpol.smtlib2.SMTInterpol
import de.uni_freiburg.informatik.ultimate.logic.{Script, Sort, Term}

/**
 * Boolean satisfiability through SMTInterpol's CDCL core. [[SatConsistency.checkRobust]] uses it when
 * DPLL abandons a clause set at its node budget. It has a wall-clock timeout, so it cannot hang.
 * Pure Boolean (QF_UF); no native libraries.
 *
 * Clauses are the same signed-int CNF SatConsistency uses: a Set[Int] of nonzero literals (+i = var i
 * true, -i = false). Returns Some(true) for SAT, Some(false) for UNSAT, None for timeout, unknown or error.
 */
object SmtBoolean {
  def sat(clauses: List[Set[Int]], timeoutMs: Long = 5000L): Option[Boolean] =
    try {
      val s: Script = new SMTInterpol()
      s.setOption(":verbosity", java.math.BigInteger.valueOf(0L))
      try s.setOption(":timeout", java.math.BigInteger.valueOf(timeoutMs)) catch { case _: Throwable => () }
      s.setLogic("QF_UF")
      val bool: Sort = s.sort("Bool")
      clauses.iterator.flatten.map(math.abs).toSet.foreach(v => s.declareFun(s"p$v", Array.empty[Sort], bool))
      def lit(l: Int): Term = { val p = s.term(s"p${math.abs(l)}"); if (l > 0) p else s.term("not", p) }
      clauses.foreach { c =>
        val ors = c.toList.map(lit)
        val term = if (ors.isEmpty) s.term("false") else if (ors.size == 1) ors.head else s.term("or", ors: _*)
        s.assertTerm(term)
      }
      s.checkSat() match {
        case Script.LBool.SAT   => Some(true)
        case Script.LBool.UNSAT => Some(false)
        case _                  => None
      }
    } catch { case _: Throwable => None }
}
