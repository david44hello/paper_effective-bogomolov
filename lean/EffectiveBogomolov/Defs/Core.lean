-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Definitions for "The effective Bogomolov conjecture up to logarithms for all abelian varieties
and their products with tori"

Every definition used by the statements in `Paper/Statements.lean`.

* `obstructionTerm D u degZ dimZ` is the quantity `(deg Z / D)^(1/(u - dim Z))` minimized in the
  obstruction index (1) of §1.1, written for a candidate set `Z` of degree `degZ` and dimension
  `dimZ` inside a translate `H` of dimension `u` and degree `D`.
* `exponentA g N i` is the exponent `a_i = (200(g+1))^(i+1) (N+5)` of (17) in §6.1, and
  `sigma17 g N i` is `σ = a_+/(40(g+1))` of §6.3 for the consecutive pair `a_- = a_i`,
  `a_+ = a_(i+1)` chosen in §6.2.
* `beta8`, `d8`, `c8` are the integers `β = N+4`, `d = 10(g+1)β`, `c = d+5β+3` of §8.1;
  `A8 g N r = (g-r)(c+3)` and `E8 g N r` (with `E_0 = 0`, `E_r - E_(r-1) = A_r + c + 1`) are the
  exponents of the degree bookkeeping in §8.2.
-/

@[expose] public section

namespace EffectiveBogomolov

/-- The quantity `(deg Z / D)^(1/(u - dim Z))` of the obstruction index (1), §1.1. -/
noncomputable def obstructionTerm (D u degZ dimZ : ℕ) : ℝ :=
  ((degZ : ℝ) / D) ^ ((1 : ℝ) / ((u - dimZ : ℕ) : ℝ))

/-- The exponents of (17), §6.1: `a_i = (200(g+1))^(i+1) (N+5)`. -/
def exponentA (g N i : ℕ) : ℕ := (200 * (g + 1)) ^ (i + 1) * (N + 5)

/-- `σ = a_+ / (40(g+1))` of §6.3, for the consecutive pair `a_- = a_i`, `a_+ = a_(i+1)`. -/
noncomputable def sigma17 (g N i : ℕ) : ℝ := (exponentA g N (i + 1) : ℝ) / (40 * ((g : ℝ) + 1))

/-- `β = N + 4` of §8.1. -/
def beta8 (N : ℕ) : ℕ := N + 4

/-- `d = 10(g+1)β` of §8.1. -/
def d8 (g N : ℕ) : ℕ := 10 * (g + 1) * beta8 N

/-- `c = d + 5β + 3` of §8.1. -/
def c8 (g N : ℕ) : ℕ := d8 g N + 5 * beta8 N + 3

/-- `A_r = (g - r)(c + 3)` of §8.2. -/
def A8 (g N r : ℕ) : ℕ := (g - r) * (c8 g N + 3)

/-- `E_r` of §8.2: `E_0 = 0` and `E_r - E_(r-1) = A_r + c + 1`. -/
def E8 (g N : ℕ) : ℕ → ℕ
  | 0 => 0
  | r + 1 => E8 g N r + (A8 g N (r + 1) + c8 g N + 1)

end EffectiveBogomolov
