-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Module.Basic
import Mathlib.Data.Int.ModEq

/-! # Distinct character weights after reduction -/

public section

namespace EffectiveBogomolov.Proofs

theorem sec5_2_distinct_weights {M : Type*} [AddCommGroup M] (p s : ℕ) (χ : Fin s → M)
    (hind : ∀ c : Fin s → ℤ, (∃ y : M, ∑ j, c j • χ j = (p : ℤ) • y) → ∀ j, (p : ℤ) ∣ c j)
    (e e' : Fin s → Fin p)
    (h : ∃ y : M, ∑ j, ((e j : ℕ) : ℤ) • χ j - ∑ j, ((e' j : ℕ) : ℤ) • χ j = (p : ℤ) • y) :
    e = e' := by
  have hdvd := hind (fun j => ((e j : ℕ) : ℤ) - ((e' j : ℕ) : ℤ)) (by
    simpa only [sub_smul, Finset.sum_sub_distrib] using h)
  funext j
  apply Fin.ext
  have heq := Int.modEq_of_dvd (hdvd j)
  have hlt : ((e j : ℕ) : ℤ) < p := by exact_mod_cast (e j).isLt
  have hlt' : ((e' j : ℕ) : ℤ) < p := by exact_mod_cast (e' j).isLt
  unfold Int.ModEq at heq
  rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) hlt',
    Int.emod_eq_of_lt (Int.natCast_nonneg _) hlt] at heq
  exact_mod_cast heq.symm

end EffectiveBogomolov.Proofs
