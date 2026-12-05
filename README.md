# sat-consistency

A small SAT solver in Scala 3 that checks a set of named rules for consistency. When the rules clash,
it returns a smallest set of rules that already clash.

## What it answers

You give it rules. Each rule has an id and a Boolean formula over shared propositions.

- **consistent?** Is there an assignment that satisfies every rule at once?
- **conflictingRules.** If not, a smallest unsatisfiable subset of the rules (a minimum-cardinality core), reported as rule ids.
- **minToDrop.** The fewest rules to remove so the rest is consistent (the MaxSAT degree).
- **model.** If consistent, a satisfying assignment.

```scala
import satconsistency.SatConsistency.*

val rules = List(
  fact("customer-is-verified", "verified"),
  Rule("verified-implies-may-trade", implies(v("verified"), v("may_trade"))),
  Rule("frozen-implies-no-trade",    implies(v("frozen"), not(v("may_trade")))),
  fact("account-is-frozen", "frozen")
)

val r = check(rules)
// r.consistent        == false
// r.conflictingRules  == all four ids: remove any one and the rest is satisfiable
// r.minToDrop         == 1
```

No two of those rules disagree. The clash only appears when all four are taken together.

## How it works

1. **Formula to CNF.** Remove `→` and `↔`, push negations to the leaves, distribute `∨` over `∧`.
   No auxiliary variables are added, so every clause names only the caller's own propositions.
2. **DPLL.** Unit propagation, pure-literal elimination, then branching. Every call counts against a
   node budget, so a hard instance returns `BudgetExceeded` and never hangs.
3. **Smallest core.** Try every subset of size 1, then 2, and so on. The first unsatisfiable subset
   found is a smallest one.
4. **Fewest to drop.** Try dropping 1 rule, then 2, and so on, until a satisfiable remainder is found.
5. **Escalation.** `checkRobust` hands any clause set DPLL abandons to SMTInterpol's CDCL engine.

## Limits

- It is built for tens of rules. The core search enumerates subsets, which is exponential in the number of rules.
- CNF by distribution can grow exponentially on deeply nested formulas. A Tseitin encoding would avoid that at the cost of auxiliary variables.
- DPLL here has no clause learning and no watched literals. SMTInterpol covers the hard cases.
- The guarantee is over the rules as written. It says nothing about facts the rules leave out.

## Tests

    sbt test

Ten tests. The main one decides 250 random instances by full enumeration of all assignments and
checks that the solver agrees on every one. Others cover a ten-step implication chain, four clauses
where any three are satisfiable, a core hidden among unrelated rules, and escalation to SMTInterpol.

## Author

Jack Widman, PhD. Apache-2.0.
