# What to read

This folder proves in Lean 4 selected numerical and algebraic steps of the paper *The effective Bogomolov
conjecture up to logarithms for all abelian varieties and their products with tori*. Each result is listed
with its place in the paper in [CLAIM_MAP.tsv](CLAIM_MAP.tsv). The statements are in
`EffectiveBogomolov/Paper/Statements.lean`; the definitions they use are in `EffectiveBogomolov/Defs/Core.lean`.

## What is proved

Every declaration in `Paper/Statements.lean` is proved. Only Lean's three standard axioms (`propext`,
`Classical.choice`, `Quot.sound`) are used. Statements with explicit numerical or algebraic premises prove
implications and do not establish those premises.

- **The obstruction index (§1.1).** The minimum in (1) exists and is at least `1/D`; the bound (2) implies (3).
- **Comparison of logarithms (§1.2).** `D max(1, δ) ≤ D²δ ≤ (D max(1, δ))²`.
- **Level three (§2.1).** An integral matrix congruent to the identity modulo 3 and of finite order is the
  identity.
- **The constants in (4) (§2.2).** The numerical binomial inequality that gives `C_N = 2(N+1)` and
  `c_N = 2^(-N)/N!` once the geometric lower estimate is supplied.
- **The rank bound (§3.2).** Inequality (9) implies `m ≤ 2R_*` for a suitable `C₁` depending only on the field
  degree and `C₀`.
- **The counts behind (10) (§3.3).**
- **The algebra of (13) (§4.3).** The degree filtration of a finite algebra is full in degree one less than its
  dimension; an element of a Noetherian ring that vanishes in the localizations at every associated prime is zero; on finitely many
  Noetherian charts the associated primes are finitely many and detect sections; over an infinite field one
  choice of forms gives a basis at finitely many points with different residue fields; and the local data of
  §4.3 imply that the map of (13) is injective, over local rings that may be nonreduced.
- **Distinct weights (§5.2).**
- **The repeated dimension (§6.2) and the usable prime (§6.3)**, with the lower bound for the number of primes
  up to `2m`.
- **Numerical steps toward (18) (§7).** The exponent inequalities for (17), the two contradictions, and
  `sec7_2_two_cases`: the inequalities that §7.2 collects cannot all hold once `B` is large.
- **Numerical steps in the cut (§8.1) and the degree bookkeeping (§8.2).** The exponents `β`, `d`;
  `sec8_1_two_cases`: the inequalities that §8.1 collects cannot all hold once `B` is large; the cost ratios of
  both steps, the cost recursion and the choice of `C_4`.

## What each implication takes as given

These are direct hypotheses of the Lean statements, for real numbers or abstract algebraic data. Lean proves
that they imply the conclusion; it does not prove them.

- `sec1_1_eq3_of_eq2`: the bound (2).
- `sec3_2_rank_bound`: inequality (9).
- `sec4_3_eq13_local_injective`: the local data of §4.3 — section values that detect sections, surjective
  restrictions to the orbit scheme over the residue fields, the residues of the pulled-back forms, and the
  identity given by the projection formula.
- `sec7_2_two_cases`: the upper bound in (20), inequality (24), (21) when `r' = r`, the bound from (6) and (19)
  when `r' > r`, and the ranges of the degrees and of the prime.
- `sec8_2_enlarge_ratio` and `sec8_2_cut_ratio`: the degree bounds of the enlargement step (from the choice of
  `U` in `Λ(W)`) and of the cut step (from Bézout).
- `sec8_1_two_cases`: the display of §8.1 from (4) and (16), (8) when `r' = r`, the degree bound from (6) and
  `Λ(W) ≤ M` when `r' > r`, and the ranges of the degree and of the prime.

## Where the Lean proof takes another route

- **The usable prime (§6.3).** The paper counts primes up to `B^(2σ)` with the central binomial coefficient.
  The Lean proof compares Chebyshev's function `θ` at `B^σ` and `B^(2σ)` with `log M`, using the bounds for `θ`
  in Lean's library; the lower bound for the number of primes up to `2m` uses the library's Chebyshev bound.
- **The thresholds.** Where the paper says "for sufficiently large `B`" or "a sufficiently large `C₁`", the
  Lean statements assert that such a threshold exists; whether it is effective is not part of the statements.

## What is not formalized

Theorem 1, Theorem 2, Proposition 5.1 and Lemma 7.1 are not formalized. They need abelian varieties over number
fields with the Néron–Tate height, degrees and Hilbert functions of projective varieties in arbitrary
dimension, abelian schemes over discrete valuation rings, and the Frobenius and Verschiebung isogenies, in a
combination that Lean's library does not provide. For the same reason the background geometric results of the
paper — the estimates (4)–(8), Proposition 5.1 with (16), the bounds (19)–(21) and (24), and the construction
of the group action, orbit schemes and local bases in §4 — are not formalized; where an implication above
uses one of them, it appears as a direct hypothesis.

## How the release was checked

The checks below ran on a tree whose Lean sources, Lake files and comparator inputs are identical, by hash, to
this release's;
only this guide, the claim map and the comparator README changed afterwards.

- From an empty build directory, the command in [README.md](README.md) exited 0 and printed the lines that the
  README describes; the working tree stayed clean.
- `#print axioms`: all 29 results use only `propext`, `Classical.choice` and `Quot.sound`; two of them
  (`sec6_2_consecutive_repeat`, `sec8_2_increment`) use only `propext` and `Quot.sound`.
- The library was exported and replayed by seven checker runs, and all seven checker runs passed: Lean's kernel
  checker in default mode and in paranoid mode, Lean4Lean, con-leche and con-ron in verified mode, the NanoDa
  bundled with `lake comparator`, and the standalone NanoDa 0.4.32.
- `lake comparator` (see `../comparator/README.md`) accepted all 29 statements in standard mode and in
  `--paranoid` mode.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see LICENSE.
