-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import EffectiveBogomolov.Defs.Core
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Relative degree and repeated dimensions -/

public section

namespace EffectiveBogomolov.Proofs

/-- The obstruction index can be less than one. This estimate controls both
branches of the maximum inside the logarithm, for any relative exponent in [0,1]. -/
theorem obstruction_log_argument {D d δ q : ℝ} (hD : 0 < D) (hd : 0 < d)
    (hq : 0 ≤ q) (hq' : q ≤ 1) (hδ : δ ≤ (d / D) ^ q) :
    D * max 1 δ ≤ D + d := by
  have hratio : δ ≤ 1 + d / D := calc
    δ ≤ (d / D) ^ q := hδ
    _ ≤ (1 + d / D) ^ q := Real.rpow_le_rpow (by positivity) (by linarith) hq
    _ ≤ (1 + d / D) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le
      (le_add_of_nonneg_right (by positivity)) hq'
    _ = 1 + d / D := Real.rpow_one _
  calc
    D * max 1 δ ≤ D * (1 + d / D) :=
      mul_le_mul_of_nonneg_left (max_le (le_add_of_nonneg_right (by positivity)) hratio) hD.le
    _ = D + d := by field_simp

/-- The degree consequence (3) of (2), using the variety itself in (1). -/
theorem degree_bound {D d δ μ c C : ℝ} {e : ℕ}
    (hD : 0 < D) (hd : 0 < d) (hδ : 0 < δ) (he : 1 ≤ e)
    (hc : 0 ≤ c) (hC : 0 ≤ C) (hmin : δ ≤ (d / D) ^ (1 / (e : ℝ)))
    (hμ : c / (δ * Real.log (3 + D * max 1 δ) ^ C) ≤ μ) :
    c * (D / d) ^ (1 / (e : ℝ)) * Real.log (3 + D + d) ^ (-C) ≤ μ := by
  have he' : (1 : ℝ) ≤ e := by exact_mod_cast he
  have harg := obstruction_log_argument hD hd (by positivity)
    (div_le_one_of_le₀ he' (by positivity)) hmin
  have hlog : 0 < Real.log (3 + D * max 1 δ) :=
    Real.log_pos (by have : 0 < D * max 1 δ := by positivity
                     linarith)
  have hlog' : 0 < Real.log (3 + D + d) := Real.log_pos (by linarith)
  have hmono : Real.log (3 + D * max 1 δ) ≤ Real.log (3 + D + d) :=
    Real.log_le_log (by positivity) (by linarith)
  calc
    _ = c / ((d / D) ^ (1 / (e : ℝ)) * Real.log (3 + D + d) ^ C) := by
      rw [Real.rpow_neg hlog'.le, ← inv_div, Real.inv_rpow (by positivity)]
      simp only [div_eq_mul_inv, mul_inv_rev, mul_assoc, mul_comm]
    _ ≤ c / (δ * Real.log (3 + D * max 1 δ) ^ C) :=
      div_le_div_of_nonneg_left hc (by positivity)
        (mul_le_mul hmin (Real.rpow_le_rpow hlog.le hmono hC) (by positivity) (by positivity))
    _ ≤ μ := hμ

theorem sec1_1_eq3_of_eq2 (c C μ δ : ℝ) (D u degV dimV : ℕ) (hc : 0 < c) (hC : 0 < C)
    (hD : 1 ≤ D) (hdegV : 1 ≤ degV) (hdim : dimV < u) (hδpos : 0 < δ)
    (hδ : δ ≤ obstructionTerm D u degV dimV)
    (h2 : c / (δ * Real.log (3 + (D : ℝ) * max 1 δ) ^ C) ≤ μ) :
    c * ((D : ℝ) / degV) ^ ((1 : ℝ) / ((u - dimV : ℕ) : ℝ)) *
      Real.log (3 + (D : ℝ) + degV) ^ (-C) ≤ μ := by
  exact degree_bound (by exact_mod_cast (show 0 < D by omega) : 0 < (D : ℝ))
    (by exact_mod_cast (show 0 < degV by omega) : 0 < (degV : ℝ))
    hδpos (Nat.sub_pos_of_lt hdim) hc.le hC.le hδ h2

theorem sec6_2_consecutive_repeat (n lo hi : ℕ) (f : ℕ → ℕ)
    (hanti : ∀ i, i < n → f (i + 1) ≤ f i) (hrange : ∀ i, i ≤ n → lo ≤ f i ∧ f i ≤ hi)
    (hsize : hi - lo < n) :
    ∃ i, i < n ∧ f (i + 1) = f i := by
  by_contra! hne
  have hchain : ∀ i ≤ n, f i + i ≤ hi := by
    intro i hi'
    induction i with
    | zero => simpa using (hrange 0 (Nat.zero_le n)).2
    | succ i ih =>
      have hlt := lt_of_le_of_ne (hanti i hi') (hne i hi')
      have := ih (by omega)
      omega
  have := hchain n le_rfl
  have := (hrange n le_rfl).1
  omega

end EffectiveBogomolov.Proofs
