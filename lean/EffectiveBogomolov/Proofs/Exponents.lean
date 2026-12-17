-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import EffectiveBogomolov.Defs.Core
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Exponent gaps in the rank contradictions -/

public section

namespace EffectiveBogomolov.Proofs

/-- Consecutive exponents in (17), and the exact simplification of σ. -/
private theorem parameters (g N i : ℕ) :
    (N : ℝ) + 5 ≤ exponentA g N i ∧
    (exponentA g N (i + 1) : ℝ) = 200 * ((g : ℝ) + 1) * exponentA g N i ∧
    sigma17 g N i = 5 * exponentA g N i := by
  have hn : N + 5 ≤ exponentA g N i := by
    exact Nat.le_mul_of_pos_left _ (by positivity)
  have ha : (exponentA g N (i + 1) : ℝ) = 200 * ((g : ℝ) + 1) * exponentA g N i := by
    unfold exponentA
    rw [pow_succ' _ (i + 1)]
    push_cast
    ring
  refine ⟨by exact_mod_cast hn, ha, ?_⟩
  unfold sigma17
  rw [ha]
  field_simp
  ring

theorem sec7_exponents (g N i : ℕ) :
    ((N : ℝ) + 1 < sigma17 g N i) ∧
    ((exponentA g N (i + 1) : ℝ) / 2 + 4 * sigma17 g N i < exponentA g N (i + 1)) ∧
    (∀ c : ℕ, 1 ≤ c → c ≤ g →
      (N : ℝ) + 1 + 2 * g * sigma17 g N i +
        c * ((exponentA g N i : ℝ) - (exponentA g N (i + 1) : ℝ) / 3) < 0) ∧
    ((N : ℝ) + 1 < (exponentA g N (i + 1) : ℝ) / 200) ∧
    (∀ c : ℕ, c ≤ g → (c : ℝ) * exponentA g N i < (exponentA g N (i + 1) : ℝ) / 200) ∧
    (6 * (g : ℝ) * sigma17 g N i < 3 * (exponentA g N (i + 1) : ℝ) / 20) := by
  obtain ⟨hN, hplus, hσ⟩ := parameters g N i
  have ha : 0 < (exponentA g N i : ℝ) := by linarith
  have hg : 0 ≤ (g : ℝ) * exponentA g N i := by positivity
  simp only [hplus, hσ]
  refine ⟨by linarith, by linarith, ?_, by linarith, ?_, by linarith⟩
  · intro c hc _
    have hc' : 1 ≤ (c : ℝ) := by exact_mod_cast hc
    have hneg : (exponentA g N i : ℝ) - 200 * (g + (1 : ℝ)) * exponentA g N i / 3 ≤ 0 :=
      by linarith
    have hmul := mul_le_mul_of_nonpos_right hc' hneg
    linarith
  · intro c hc
    have hc' : (c : ℝ) ≤ g := by exact_mod_cast hc
    linarith [mul_le_mul_of_nonneg_right hc' ha.le]

theorem sec7_2_equal_dim_contradiction (N : ℕ) (σ K : ℝ) (hσ : (N : ℝ) + 1 < σ) :
    ∃ B₀ : ℝ, ∀ B : ℝ, B₀ ≤ B → ∀ p : ℝ, B ^ σ ≤ p → ∀ e : ℕ, 1 ≤ e →
      K * B ^ ((N : ℝ) + 1) < p ^ e := by
  let δ := σ - ((N : ℝ) + 1)
  have hδ : 0 < δ := sub_pos.mpr hσ
  let D := max 0 K + 1
  have hd : 0 < D := add_pos_of_nonneg_of_pos (le_max_left _ _) zero_lt_one
  have hK : K < D := lt_add_of_le_of_pos (le_max_right _ _) zero_lt_one
  refine ⟨max 1 (D ^ δ⁻¹), ?_⟩
  intro B hB p hp e he
  have hb := le_of_max_le_left hB
  have hb' := zero_lt_one.trans_le hb
  have hgap : K < B ^ δ := calc
    K < D := hK
    _ = (D ^ δ⁻¹) ^ δ := (Real.rpow_inv_rpow hd.le hδ.ne').symm
    _ ≤ _ := Real.rpow_le_rpow (by positivity) (le_of_max_le_right hB) hδ.le
  have hp' : 1 ≤ p := (Real.one_le_rpow hb (by linarith : 0 ≤ σ)).trans hp
  calc
    _ < B ^ δ * B ^ ((N : ℝ) + 1) :=
      mul_lt_mul_of_pos_right hgap (Real.rpow_pos_of_pos hb' _)
    _ = B ^ σ := by rw [← Real.rpow_add hb', sub_add_cancel]
    _ ≤ p := hp
    _ ≤ _ := le_self_pow₀ hp' (by omega)

theorem sec7_2_larger_dim_contradiction (g N : ℕ) (K : ℝ) :
    ∃ B₀ : ℝ, ∀ B : ℝ, B₀ ≤ B → ∀ i c x e : ℕ, c ≤ g → x ≤ 3 * g → 1 ≤ e →
      K * B ^ ((N : ℝ) + 1 + c * (exponentA g N i : ℝ) + 2 * sigma17 g N i * x) <
        B ^ ((e : ℝ) * (exponentA g N (i + 1) : ℝ) / 3) := by
  refine ⟨max 1 (K + 1), ?_⟩
  intro B hB i c x e hc hx he
  have hb := le_of_max_le_left hB
  have hb' := zero_lt_one.trans_le hb
  have hK : K < B := by linarith [le_of_max_le_right hB]
  obtain ⟨hN, hplus, hσ⟩ := parameters g N i
  have ha : 0 < (exponentA g N i : ℝ) := by linarith
  have hg : 0 ≤ (g : ℝ) * exponentA g N i := by positivity
  have hc' := mul_le_mul_of_nonneg_right (show (c : ℝ) ≤ g by exact_mod_cast hc) ha.le
  have hx' := mul_le_mul_of_nonneg_left (show (x : ℝ) ≤ 3 * g by exact_mod_cast hx) ha.le
  have he' := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ e by exact_mod_cast he)
    (show 0 ≤ (exponentA g N (i + 1) : ℝ) by positivity)
  refine lt_of_lt_of_le (mul_lt_mul_of_pos_right hK (Real.rpow_pos_of_pos hb' _)) ?_
  rw [mul_comm B, ← Real.rpow_add_one hb'.ne']
  apply Real.rpow_le_rpow_of_exponent_le hb
  rw [hσ]
  linarith

theorem sec8_1_exponents (g N : ℕ) : N + 1 < beta8 N ∧ N + 1 + 6 * g * beta8 N < d8 g N := by
  unfold d8 beta8
  constructor
  · omega
  · nlinarith

theorem sec8_1_larger_dim_contradiction (g N : ℕ) (K : ℝ) :
    ∃ B₀ : ℝ, ∀ B : ℝ, B₀ ≤ B → ∀ e : ℕ, 1 ≤ e →
      K * B ^ (N + 1 + 6 * g * beta8 N) < B ^ (d8 g N * e) := by
  refine ⟨max 1 (K + 1), ?_⟩
  intro B hB e he
  have hb := le_of_max_le_left hB
  have hb' := zero_lt_one.trans_le hb
  have hK : K < B := by linarith [le_of_max_le_right hB]
  have hdim := Nat.le_mul_of_pos_right (d8 g N) he
  have hlt := (sec8_1_exponents g N).2
  refine lt_of_lt_of_le (mul_lt_mul_of_pos_right hK (pow_pos hb' _)) ?_
  rw [← pow_succ']
  exact pow_le_pow_right₀ hb (by omega)

end EffectiveBogomolov.Proofs
