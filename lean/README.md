# The effective Bogomolov conjecture up to logarithms — Lean 4

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_effective-bogomolov).

This folder proves in Lean 4 selected numerical and algebraic steps of the paper: the facts about the
obstruction index and the implication from (2) to (3), the numerical inequality behind the constants in (4),
the implication from (9) to the rank bound, the counts behind (10), the algebra of (13) from its local data,
the distinct weights of §5.2, the usable prime of §6.3, the incompatibility for large `B` of the inequalities
collected in §7.2 and in §8.1, and the degree bookkeeping of §8.2. Only Lean's three standard axioms are used.
The statements with explicit premises prove implications and do not establish those premises. Theorem 1 and
Theorem 2 themselves are not formalized: they need abelian varieties, heights, degrees of projective varieties
and reduction modulo primes in a combination that Lean's library does not provide.

What each result says, and what it takes as given: [WHAT_TO_READ.md](WHAT_TO_READ.md).

## How to verify

Install Lean with `elan`, then run in this folder:

```bash
lake build && lake env lean PrintAxioms.lean
```

Each line printed by the last command reads `... depends on axioms: [propext, Classical.choice, Quot.sound]`
(some list fewer).

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see LICENSE.
