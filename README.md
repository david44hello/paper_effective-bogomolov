# Effective Bogomolov Conjecture Proved for Every Abelian Variety, up to Logarithms

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** v2  
**Permanent record:** https://mathpreprints.org/WRASH.MEEMV  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25573739  
**Hexagon Math:** https://hexagonmath.org/2612.03327  
**Preprint (Zenodo, all versions):** https://doi.org/10.5281/zenodo.25319068  
**Cryptographic Timestamps:** https://github.com/david44hello/paper_effective-bogomolov/tree/main/timestamps

This repository contains the frozen manuscript (`v2`), public LaTeX source, and Lean 4 formalization companion (`lean/` and `comparator/`) for *Effective Bogomolov Conjecture Proved for Every Abelian Variety, up to Logarithms*.

## Summary

For every abelian variety `A` over a number field and every proper transverse irreducible subvariety `V` of `A` — without any ordinary-reduction density hypothesis — we prove an effective lower bound on the essential minimum of the Néron–Tate height of the form `c / (δ (log(3 + δ))^C)`, where `δ` is the geometric obstruction index of `V`, giving the conjectured exponent `1 / codim(V)` in the degree up to logarithms. More generally, in `A × 𝔾_m^b`, we obtain a uniform height lower bound inside the smallest translate `H` of a connected algebraic subgroup containing `V`, with `deg(H)` entering the numerator, and bound the weighted degree of the closure of all sufficiently small points on sets cut out by forms of bounded degree.

## Repository Contents

| Path | Description |
| --- | --- |
| `paper/effective_bogomolov_v2.pdf` | Frozen `v2` manuscript PDF (17 pages) |
| `paper/effective_bogomolov_v2.tex` | Public LaTeX source for `v2` |
| `lean/` | Pure-Mathlib Lean 4 (`v4.35.0`) formalization (`EffectiveBogomolov`, 29 checked declarations in `CLAIM_MAP.tsv`; see Lean 4 Verification below) |
| `comparator/` | Sandboxed `lake comparator` challenge file (`Challenge.lean`), configuration (`comparator.json`), and verification guide (`nanoda 0.4.32`) |
| `SHA256SUMS` | SHA-256 checksums for the manuscript, source, repository metadata, and frozen statement digest |

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_effective-bogomolov/tree/v2/lean (checked with `lake comparator` using `nanoda` 0.4.32). All 29 checked statements (29 arithmetic, algebraic, and bookkeeping steps from Sections 1.1, 1.2, 2.1, 2.2, 3.2, 3.3, 4.3, 5.2, 6.2, 6.3, 7.1, 7.2, 8.1, and 8.2, comprising obstruction-index bounds and the implication from display 2 to display 3, logarithm comparison, torsion-freeness of level-3 integral matrices, binomial constants in display 4, the rank bound from display 9, counts behind display 10, commutative-algebra and local-data injectivity steps for display 13, distinct weights mod pM, repeated-dimension pigeonhole, usable prime existence, exponent and large-B contradiction implications for display 18 and the Section 8.1 cut, and Section 8.2 degree bookkeeping, where statements with explicit local or numerical premises prove implications and do not establish those premises) are proved unconditionally using only Lean's three standard axioms. Theorems 1 and 2, Proposition 5.1, Lemma 7.1, and all geometric inputs (abelian varieties over number fields, Neron–Tate heights, projective degrees and Hilbert functions, abelian schemes over discrete valuation rings, and relative Frobenius and Verschiebung) are not formalized as stated.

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

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](timestamps/v2/SHA256SUMS.txt) (2 files: PDF, source archive) | RFC 3161 (DigiCert): `2026-12-23 17:02:29 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981332** (`2026-12-23 18:01:27 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
