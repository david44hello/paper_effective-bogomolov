-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import EffectiveBogomolov.Defs.Core
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Degree bookkeeping for the covering argument -/

public section

namespace EffectiveBogomolov.Proofs

/-- A proper cut of degree at most `m * B ^ a`, with `a = A r + c`
in the nontranslate case. The sum of the child degrees is `out`. -/
theorem cut_cost {m B deg out : ℝ} {r a e e' : ℕ}
    (hm : 0 ≤ m) (hB : 1 ≤ B) (hd : 0 ≤ deg)
    (hcut : out ≤ deg * (m * B ^ a)) (hstep : e + a + 1 ≤ e') :
    B * (out * m ^ r * B ^ e) ≤ deg * m ^ (r + 1) * B ^ e' := by
  have hb := zero_le_one.trans hB
  calc
    _ ≤ B * (deg * (m * B ^ a) * m ^ r * B ^ e) := by gcongr
    _ = deg * m ^ (r + 1) * B ^ (e + a + 1) := by rw [pow_succ, pow_succ, pow_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB hstep) (by positivity)

/-- A replacement by a component of higher dimension gains two powers
of the logarithm per dimension, even though the dimension weight rises. -/
theorem enlargement_cost {m B deg out : ℝ} {r j a e e' : ℕ}
    (hm : 0 ≤ m) (hB : 1 ≤ B) (hout : 0 ≤ out)
    (henlarge : out * (m * B ^ a) ^ j ≤ deg) (hstep : e' + 2 * j ≤ e + a * j) :
    B ^ (2 * j) * (out * m ^ (r + j) * B ^ e') ≤ deg * m ^ r * B ^ e := by
  have hb := zero_le_one.trans hB
  calc
    _ = out * m ^ (r + j) * B ^ (e' + 2 * j) := by rw [pow_add B]; ring
    _ ≤ out * m ^ (r + j) * B ^ (e + a * j) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB hstep) (by positivity)
    _ = out * (m * B ^ a) ^ j * m ^ r * B ^ e := by
      rw [pow_add m, pow_add B, pow_mul B, mul_pow]; ring
    _ ≤ _ := by gcongr

/-- The exponent increments of Section 8.2 force the required gap for
every enlargement, including a jump of several dimensions. -/
theorem enlargement_exponents {g c r q : ℕ} {E : ℕ → ℕ}
    (hstep : ∀ i < g, E (i + 1) = E i + (g - (i + 1)) * (c + 3) + c + 1)
    (hrq : r ≤ q) (hq : q ≤ g) :
    E q + 2 * (q - r) ≤ E r + ((g - r) * (c + 3)) * (q - r) := by
  induction q, hrq using Nat.le_induction with
  | base => simp
  | succ q hrq ih =>
    have hdiff : g - (q + 1) + 1 ≤ g - r := by omega
    have hinc := Nat.mul_le_mul_right (c + 3) hdiff
    rw [Nat.add_mul, one_mul] at hinc
    have hsub : q + 1 - r = q - r + 1 := by omega
    rw [hstep q hq, hsub, Nat.mul_succ ((g - r) * (c + 3)) (q - r)]
    have := ih (by omega)
    omega

/-- Total and terminal costs at depth `n` are `T n` and `F n`.
The unspent cost contracts while the terminal costs telescope. -/
theorem weighted_budget {T F : ℕ → ℝ} {B : ℝ}
    (hB : 1 ≤ B) (hT : ∀ n, 0 ≤ T n) (hF : ∀ n, 0 ≤ F n)
    (hstep : ∀ n, B * T (n + 1) + F n ≤ T n) (n : ℕ) :
    T n * B ^ n ≤ T 0 ∧ T n + ∑ i ∈ Finset.range n, F i ≤ T 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hb := zero_le_one.trans hB
    constructor
    · calc
        _ = B * T (n + 1) * B ^ n := by rw [pow_succ]; ring
        _ ≤ T n * B ^ n := mul_le_mul_of_nonneg_right
          ((le_add_of_nonneg_right (hF n)).trans (hstep n)) (by positivity)
        _ ≤ _ := ih.1
    · rw [Finset.sum_range_succ]
      have hnext := mul_le_mul_of_nonneg_right hB (hT (n + 1))
      linarith only [ih.2, hstep n, hnext]

theorem sec8_2_increment (g N r r' : ℕ) (hr : r < r') (hr' : r' ≤ g) :
    E8 g N r' - E8 g N (r' - 1) + 2 ≤ A8 g N r := by
  cases r' with
  | zero => omega
  | succ s =>
    have hdiff : g - (s + 1) + 1 ≤ g - r := by omega
    have hmul := Nat.mul_le_mul_right (c8 g N + 3) hdiff
    rw [Nat.add_mul, one_mul] at hmul
    rw [E8, Nat.add_sub_cancel, Nat.add_sub_cancel_left]
    unfold A8
    omega

theorem sec8_2_enlarge_ratio (g N r q : ℕ) (hrq : r < q) (hq : q ≤ g) (m B degW degU : ℝ)
    (hm : 1 ≤ m) (hB : 1 ≤ B) (hU : 0 ≤ degU)
    (hdeg : degU * (m * B ^ A8 g N r) ^ (q - r) ≤ degW) :
    B ^ (2 * (q - r)) * (degU * m ^ q * B ^ E8 g N q) ≤ degW * m ^ r * B ^ E8 g N r := by
  have hstep : ∀ i < g, E8 g N (i + 1) =
      E8 g N i + (g - (i + 1)) * (c8 g N + 3) + c8 g N + 1 := by
    intro i _
    rw [E8, A8]
    omega
  have hgap := enlargement_exponents hstep hrq.le hq
  have h := enlargement_cost (r := r) (zero_le_one.trans hm) hB hU hdeg hgap
  rwa [Nat.add_sub_of_le hrq.le] at h

theorem sec8_2_cut_ratio (g N r : ℕ) (hr : 1 ≤ r) (m B degW S δcut : ℝ) (hm : 1 ≤ m)
    (hB : 1 ≤ B) (hW : 0 ≤ degW) (_hS0 : 0 ≤ S)
    (hδ : δcut ≤ max m (m * B ^ A8 g N r * B ^ c8 g N)) (hS : S ≤ degW * δcut) :
    B * (S * m ^ (r - 1) * B ^ E8 g N (r - 1)) ≤ degW * m ^ r * B ^ E8 g N r := by
  have hm' := zero_le_one.trans hm
  have hfactor : m ≤ m * B ^ A8 g N r * B ^ c8 g N :=
    (le_mul_of_one_le_right hm' (one_le_pow₀ hB)).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hB))
  rw [max_eq_right hfactor, mul_assoc, ← pow_add] at hδ
  have hcut := hS.trans (mul_le_mul_of_nonneg_left hδ hW)
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show r ≠ 0 by omega)
  rw [Nat.succ_sub_one]
  apply cut_cost hm' hB hW hcut
  simp [E8, Nat.add_assoc]

theorem sec8_2_cost_recursion (B : ℝ) (hB : 1 ≤ B) (T F : ℕ → ℝ) (hF0 : ∀ j, 0 ≤ F j)
    (hFT : ∀ j, F j ≤ T j) (hrec : ∀ j, B * T (j + 1) ≤ T j - F j) :
    (∀ j, T j * B ^ j ≤ T 0) ∧
      (∀ j, T (j + 1) + ∑ i ∈ Finset.range (j + 1), F i ≤ T j + ∑ i ∈ Finset.range j, F i) := by
  have ht : ∀ j, 0 ≤ T j := fun j => (hF0 j).trans (hFT j)
  have hstep : ∀ j, B * T (j + 1) + F j ≤ T j := fun j => le_sub_iff_add_le.mp (hrec j)
  refine ⟨fun j => (weighted_budget hB ht hF0 hstep j).1, ?_⟩
  intro j
  rw [Finset.sum_range_succ]
  have hnext := mul_le_mul_of_nonneg_right hB (ht (j + 1))
  linarith only [hstep j, hnext]

theorem sec8_2_constants (g N C₄ : ℕ) (hC : max (E8 g N g) (A8 g N 0 + c8 g N) ≤ C₄) :
    ∀ r, r ≤ g → E8 g N r ≤ C₄ ∧ A8 g N r + c8 g N ≤ C₄ := by
  intro r hr
  have hmono : Monotone (E8 g N) := by
    apply monotone_nat_of_le_succ
    intro n
    rw [E8]
    exact Nat.le_add_right _ _
  have ha : A8 g N r ≤ A8 g N 0 := by
    unfold A8
    exact Nat.mul_le_mul_right _ (by omega)
  exact ⟨(hmono hr).trans (le_of_max_le_left hC),
    (Nat.add_le_add_right ha _).trans (le_of_max_le_right hC)⟩

end EffectiveBogomolov.Proofs
