# Effective Bogomolov Conjecture Proved for Every Abelian Variety, up to Logarithms

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Release:** `v201` (December 17, 2026)  
**Zenodo Concept DOI:** [10.5281/zenodo.25319068](https://doi.org/10.5281/zenodo.25319068)

This repository contains the frozen manuscript (`v201`), public LaTeX source, and Lean 4 formalization companion (`lean/` and `comparator/`) for *Effective Bogomolov Conjecture Proved for Every Abelian Variety, up to Logarithms*.

## Summary

For every abelian variety `A` over a number field and every proper transverse irreducible subvariety `V` of `A` — without any ordinary-reduction density hypothesis — we prove an effective lower bound on the essential minimum of the Néron–Tate height of the form `c / (δ (log(3 + δ))^C)`, where `δ` is the geometric obstruction index of `V`, giving the conjectured exponent `1 / codim(V)` in the degree up to logarithms. More generally, in `A × 𝔾_m^b`, we obtain a uniform height lower bound inside the smallest translate `H` of a connected algebraic subgroup containing `V`, with `deg(H)` entering the numerator, and bound the weighted degree of the closure of all sufficiently small points on sets cut out by forms of bounded degree.

## Repository Contents

| Path | Description |
| --- | --- |
| `paper/effective_bogomolov_v201.pdf` | Frozen `v201` manuscript PDF (17 pages) |
| `paper/effective_bogomolov.tex` | Public LaTeX source for `v201` |
| `lean/` | Pure-Mathlib Lean 4 (`v4.35.0`) formalization (`EffectiveBogomolov`, `22` unconditional `PROVED` + `7` conditional `PROVED GIVEN` = `29` mapped declarations, `0` custom axioms) |
| `comparator/` | Sandboxed `lake comparator` challenge file (`Challenge.lean`), configuration (`comparator.json`), and verification guide (`nanoda 0.4.32`) |
| `SHA256SUMS` | SHA-256 checksums for the manuscript, source, repository metadata, and frozen statement digest |

## Lean 4 Verification Scope

- **Scope (`22` unconditional `PROVED` + `7` conditional `PROVED GIVEN` = `29` mapped declarations, `0` custom axioms; Theorems 1 and 2 and Proposition 5.1 kept in paper):** Selected steps of the proofs are verified in Lean 4 (`v4.35.0`, Mathlib `v4.35.0`) and checked with `lake comparator` and `nanoda 0.4.32`, including the numerical steps closing (18) in Section 7 and the cut in Section 8.1, the algebra of (13) from its local data, the choice of prime in Section 6.3, and the degree bookkeeping of Section 8.2. See [`lean/README.md`](lean/README.md), [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv), [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md), and [`comparator/README.md`](comparator/README.md) for verification instructions and theorem-by-theorem mappings.

## How to Verify

From the repository root:

```bash
sha256sum -c lean/FROZEN_STATEMENTS_SHA256SUMS
(cd lean && lake build EffectiveBogomolov && lake env lean PrintAxioms.lean)
```

For the sandboxed comparator check, see [`comparator/README.md`](comparator/README.md).

## License

- Manuscript (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- Lean 4 formalization companion, comparator configuration, and repository documentation (`lean/`, `comparator/`, and root documentation): Copyright (C) Dave Goel 2026–now. Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE) and [`LICENSE-APACHE`](LICENSE-APACHE).
