-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import EffectiveBogomolov.Defs.Core
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Set.Finite.Lemmas

/-!
# Proofs of the elementary statements of §1.1, §1.2, §2.2, §3.2, §3.3

Proofs of `sec1_1_obstruction_min_exists`, `sec1_1_obstruction_ge_inv`,
`sec1_2_log_comparison`, `sec2_2_hilbert_lower_constants`, `sec3_2_rank_bound` and
`sec3_3_eq10_counts` from `Paper/Statements.lean`, with identical statements.
-/

public section

namespace EffectiveBogomolov.Proofs

open EffectiveBogomolov

/-! ### §1.1 -/

/-- For a fixed dimension, `obstructionTerm` is monotone in the degree. -/
theorem obstructionTerm_mono (D u d : ℕ) {a b : ℕ} (hab : a ≤ b) :
    obstructionTerm D u a d ≤ obstructionTerm D u b d := by
  unfold obstructionTerm
  apply Real.rpow_le_rpow (by positivity) _ (by positivity)
  gcongr

/-- Every element of `S` is dominated, in its own dimension, by an element of least degree. -/
private theorem exists_least_degree (S : Set (ℕ × ℕ)) (w : ℕ × ℕ) (hw : w ∈ S) :
    ∃ t ∈ S, (∀ w' ∈ S, w'.2 = t.2 → t.1 ≤ w'.1) ∧ t.2 = w.2 ∧ t.1 ≤ w.1 := by
  classical
  have hex : ∃ a, (a, w.2) ∈ S := ⟨w.1, hw⟩
  refine ⟨(Nat.find hex, w.2), Nat.find_spec hex, ?_, rfl, Nat.find_min' hex hw⟩
  intro w' hw' hdim
  apply Nat.find_min' hex
  have : w' = (w'.1, w.2) := Prod.ext rfl hdim
  rw [← this]
  exact hw'

theorem sec1_1_obstruction_min_exists (D u : ℕ) (S : Set (ℕ × ℕ)) (hS : S.Nonempty)
    (hdim : ∀ z ∈ S, z.2 < u) :
    ∃ z ∈ S, ∀ w ∈ S, obstructionTerm D u z.1 z.2 ≤ obstructionTerm D u w.1 w.2 := by
  set T : Set (ℕ × ℕ) := {z | z ∈ S ∧ ∀ w ∈ S, w.2 = z.2 → z.1 ≤ w.1} with hT
  have hTinj : Set.InjOn Prod.snd T := by
    intro z hz z' hz' hzz'
    exact Prod.ext (le_antisymm (hz.2 z' hz'.1 hzz'.symm) (hz'.2 z hz.1 hzz')) hzz'
  have hTfin : T.Finite := by
    refine Set.Finite.of_finite_image ((Set.finite_Iio u).subset ?_) hTinj
    rintro _ ⟨z, hz, rfl⟩
    exact hdim z hz.1
  obtain ⟨w₀, hw₀⟩ := hS
  obtain ⟨t₀, ht₀S, ht₀min, -, -⟩ := exists_least_degree S w₀ hw₀
  obtain ⟨z, hzT, hzmin⟩ := Set.exists_min_image T (fun z => obstructionTerm D u z.1 z.2) hTfin
    ⟨t₀, ht₀S, ht₀min⟩
  refine ⟨z, hzT.1, fun w hw => ?_⟩
  obtain ⟨t, htS, htmin, htdim, htdeg⟩ := exists_least_degree S w hw
  calc obstructionTerm D u z.1 z.2 ≤ obstructionTerm D u t.1 t.2 := hzmin t ⟨htS, htmin⟩
    _ = obstructionTerm D u t.1 w.2 := by rw [htdim]
    _ ≤ obstructionTerm D u w.1 w.2 := obstructionTerm_mono D u w.2 htdeg

theorem sec1_1_obstruction_ge_inv (D u degZ dimZ : ℕ) (hD : 1 ≤ D) (hdeg : 1 ≤ degZ)
    (hdim : dimZ < u) :
    ((D : ℝ))⁻¹ ≤ obstructionTerm D u degZ dimZ := by
  unfold obstructionTerm
  have hDpos : (0 : ℝ) < D := by exact_mod_cast hD
  have hdegR : (1 : ℝ) ≤ degZ := by exact_mod_cast hdeg
  have hx : (D : ℝ)⁻¹ ≤ (degZ : ℝ) / D := by
    rw [inv_eq_one_div]
    exact div_le_div_of_nonneg_right hdegR hDpos.le
  have he : (1 : ℝ) ≤ ((u - dimZ : ℕ) : ℝ) := by
    have : 1 ≤ u - dimZ := by omega
    exact_mod_cast this
  have hexp0 : (0 : ℝ) ≤ 1 / ((u - dimZ : ℕ) : ℝ) := by positivity
  have hexp1 : 1 / ((u - dimZ : ℕ) : ℝ) ≤ 1 := by
    rw [div_le_one (by linarith)]
    exact he
  rcases le_total ((degZ : ℝ) / D) 1 with hle | hge
  · have hxpos : (0 : ℝ) < (degZ : ℝ) / D := by positivity
    calc ((D : ℝ))⁻¹ ≤ (degZ : ℝ) / D := hx
      _ = ((degZ : ℝ) / D) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ ((degZ : ℝ) / D) ^ (1 / ((u - dimZ : ℕ) : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_ge hxpos hle hexp1
  · calc ((D : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hD)
      _ ≤ ((degZ : ℝ) / D) ^ (1 / ((u - dimZ : ℕ) : ℝ)) := Real.one_le_rpow hge hexp0

/-! ### §1.2 -/

theorem sec1_2_log_comparison (D δ : ℝ) (hD : 1 ≤ D) (hδ : D⁻¹ ≤ δ) :
    D * max 1 δ ≤ D ^ 2 * δ ∧ D ^ 2 * δ ≤ (D * max 1 δ) ^ 2 := by
  have hDpos : 0 < D := by linarith
  have hDδ : 1 ≤ D * δ := by
    have := mul_le_mul_of_nonneg_left hδ hDpos.le
    rwa [mul_inv_cancel₀ hDpos.ne'] at this
  have hδpos : 0 < δ := lt_of_lt_of_le (inv_pos.mpr hDpos) hδ
  rcases le_total δ 1 with h | h
  · rw [max_eq_left h]
    constructor <;> nlinarith
  · rw [max_eq_right h]
    constructor <;> nlinarith

/-! ### §2.2 -/

theorem sec2_2_hilbert_lower_constants (N r q v k : ℕ) (hrq : r + q = N) (hv : 1 ≤ v)
    (hk : 2 * (N + 1) * v ≤ k) :
    ((2 : ℝ) ^ N * N.factorial)⁻¹ * (k : ℝ) ^ r ≤ ((k + N - q * v).choose r : ℝ) := by
  set y := k + N - q * v + 1 - r with hy
  have hqv : q * v ≤ N * v := Nat.mul_le_mul_right v (by omega)
  have hk' : 2 * (N * v) + 2 * v ≤ k := by nlinarith
  have hky : k ≤ 2 * y := by
    rw [hy]
    generalize q * v = a at *
    generalize N * v = b at *
    omega
  have hc : ((y : ℝ) ^ r) / (r.factorial : ℝ) ≤ ((k + N - q * v).choose r : ℝ) :=
    Nat.pow_le_choose r (k + N - q * v)
  have hkpow : (k : ℝ) ^ r ≤ 2 ^ r * (y : ℝ) ^ r := by
    rw [← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    exact_mod_cast hky
  have hrN : r ≤ N := by omega
  have h2 : (2 : ℝ) ^ r * (r.factorial : ℝ) ≤ 2 ^ N * (N.factorial : ℝ) := by
    apply mul_le_mul (pow_le_pow_right₀ (by norm_num) hrN) _ (by positivity) (by positivity)
    exact_mod_cast Nat.factorial_le hrN
  have hpos : (0 : ℝ) < 2 ^ r * (r.factorial : ℝ) := by positivity
  calc ((2 : ℝ) ^ N * N.factorial)⁻¹ * (k : ℝ) ^ r
      ≤ ((2 : ℝ) ^ r * r.factorial)⁻¹ * (k : ℝ) ^ r :=
        mul_le_mul_of_nonneg_right (inv_anti₀ hpos h2) (by positivity)
    _ ≤ ((2 : ℝ) ^ r * r.factorial)⁻¹ * (2 ^ r * (y : ℝ) ^ r) :=
        mul_le_mul_of_nonneg_left hkpow (by positivity)
    _ = ((y : ℝ) ^ r) / (r.factorial : ℝ) := by
        field_simp
    _ ≤ ((k + N - q * v).choose r : ℝ) := hc

/-! ### §3.2 -/

theorem sec3_2_rank_bound (κ C₀ : ℝ) (hκ : 1 ≤ κ) (hC₀ : 0 ≤ C₀) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ (k : ℕ) (h₀ : ℝ) (p : ℕ) (dv : ℝ) (m R : ℕ),
      1 ≤ k → (k : ℝ) * h₀ ≤ 1 → p.Prime → 1 ≤ dv →
      dv / κ * (⌈C₁ * Real.log (2 * k)⌉₊ : ℝ) * Real.log p * max ((m : ℝ) - R) 0 ≤
        m * (C₀ * Real.log (2 * k) + k * h₀) →
      m ≤ 2 * R := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hκpos : 0 < κ := by linarith
  have hApos : 0 < C₀ + 1 / Real.log 2 := by positivity
  refine ⟨2 * κ * (C₀ + 1 / Real.log 2) / Real.log 2, by positivity, ?_⟩
  intro k h₀ p dv m R hk hkh hp hdv hmain
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hL2 : Real.log 2 ≤ Real.log (2 * k) := Real.log_le_log (by norm_num) (by linarith)
  have hLpos : 0 < Real.log (2 * k) := lt_of_lt_of_le hl2 hL2
  have hp2 : Real.log 2 ≤ Real.log p :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hp.two_le)
  have hM0 : (0 : ℝ) ≤ max ((m : ℝ) - R) 0 := le_max_right _ _
  have hceil : 2 * κ * (C₀ + 1 / Real.log 2) / Real.log 2 * Real.log (2 * k) ≤
      (⌈2 * κ * (C₀ + 1 / Real.log 2) / Real.log 2 * Real.log (2 * k)⌉₊ : ℝ) :=
    Nat.le_ceil _
  have hRHS : (m : ℝ) * (C₀ * Real.log (2 * k) + k * h₀) ≤
      m * ((C₀ + 1 / Real.log 2) * Real.log (2 * k)) := by
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg m)
    have h1 : 1 ≤ Real.log (2 * k) / Real.log 2 := by
      rw [le_div_iff₀ hl2]
      linarith
    have h2 : (C₀ + 1 / Real.log 2) * Real.log (2 * k) =
        C₀ * Real.log (2 * k) + Real.log (2 * k) / Real.log 2 := by
      ring
    linarith
  have hLHS : 2 * (C₀ + 1 / Real.log 2) * Real.log (2 * k) * max ((m : ℝ) - R) 0 ≤
      dv / κ * (⌈2 * κ * (C₀ + 1 / Real.log 2) / Real.log 2 * Real.log (2 * k)⌉₊ : ℝ) *
        Real.log p * max ((m : ℝ) - R) 0 := by
    have heq : 2 * (C₀ + 1 / Real.log 2) * Real.log (2 * k) =
        1 / κ * (2 * κ * (C₀ + 1 / Real.log 2) / Real.log 2 * Real.log (2 * k)) *
          Real.log 2 := by
      field_simp
    rw [heq]
    apply mul_le_mul_of_nonneg_right _ hM0
    apply mul_le_mul _ hp2 hl2.le (by positivity)
    apply mul_le_mul _ hceil (by positivity) (by positivity)
    exact div_le_div_of_nonneg_right hdv hκpos.le
  have hAL : 0 < (C₀ + 1 / Real.log 2) * Real.log (2 * k) := by positivity
  have h2M : 2 * max ((m : ℝ) - R) 0 ≤ m := by
    have h3 : (2 * max ((m : ℝ) - R) 0) * ((C₀ + 1 / Real.log 2) * Real.log (2 * k)) ≤
        (m : ℝ) * ((C₀ + 1 / Real.log 2) * Real.log (2 * k)) := by
      have := hLHS.trans (hmain.trans hRHS)
      linarith
    exact le_of_mul_le_mul_right h3 hAL
  have hmR : (m : ℝ) - R ≤ max ((m : ℝ) - R) 0 := le_max_left _ _
  have hfin : (m : ℝ) ≤ 2 * R := by linarith
  exact_mod_cast hfin

/-! ### §3.3 -/

/-- The integers `j` with `k/T - (N+1) < j ≤ k/T` lie in `[k/T - N, k/T]` (natural division). -/
private theorem eq10_interval_subset (N T k : ℕ) (hT : 1 ≤ T) :
    (Finset.range (k + 1)).filter
        (fun j : ℕ => (k : ℝ) / T - (N + 1) < j ∧ (j : ℝ) ≤ (k : ℝ) / T) ⊆
      Finset.Icc (k / T - N) (k / T) := by
  intro j hj
  rw [Finset.mem_filter] at hj
  obtain ⟨-, hlo, hhi⟩ := hj
  have hTpos : (0 : ℝ) < T := by exact_mod_cast hT
  have hT0 : 0 < T := hT
  have hjT : j * T ≤ k := by
    rw [le_div_iff₀ hTpos] at hhi
    exact_mod_cast hhi
  have hkT : k < (j + N + 1) * T := by
    have : (k : ℝ) / T < j + N + 1 := by linarith
    rw [div_lt_iff₀ hTpos] at this
    exact_mod_cast this
  have h1 : j ≤ k / T := (Nat.le_div_iff_mul_le hT0).mpr hjT
  have h2 : k / T < j + N + 1 := (Nat.div_lt_iff_lt_mul hT0).mpr hkT
  rw [Finset.mem_Icc]
  omega

/-- A vector in `Fin (N+1) → Fin T` with prescribed coordinate sum is determined by its first
`N` coordinates. -/
private theorem eq10_injOn (N T R : ℕ) :
    Set.InjOn (fun ρ : Fin (N + 1) → Fin T => fun i : Fin N => ρ i.castSucc)
      ↑((Finset.univ : Finset (Fin (N + 1) → Fin T)).filter
        (fun ρ => ∑ i, (ρ i : ℕ) = R)) := by
  intro ρ hρ ρ' hρ' heq
  simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hρ hρ'
  have hcs : ∀ i : Fin N, ρ i.castSucc = ρ' i.castSucc := fun i => congrFun heq i
  have hsum : ∑ i : Fin N, (ρ i.castSucc : ℕ) = ∑ i : Fin N, (ρ' i.castSucc : ℕ) := by
    simp only [hcs]
  rw [Fin.sum_univ_castSucc] at hρ hρ'
  have hlast : ρ (Fin.last N) = ρ' (Fin.last N) := Fin.ext (by omega)
  funext i
  induction i using Fin.lastCases with
  | last => exact hlast
  | cast i => exact hcs i

theorem sec3_3_eq10_counts (N T k R : ℕ) (hT : 1 ≤ T) :
    ((Finset.range (k + 1)).filter
        (fun j : ℕ => (k : ℝ) / T - (N + 1) < j ∧ (j : ℝ) ≤ (k : ℝ) / T)).card ≤ N + 1 ∧
      ((Finset.univ : Finset (Fin (N + 1) → Fin T)).filter
        (fun ρ => ∑ i, (ρ i : ℕ) = R)).card ≤ T ^ N := by
  constructor
  · calc _ ≤ (Finset.Icc (k / T - N) (k / T)).card :=
          Finset.card_le_card (eq10_interval_subset N T k hT)
      _ ≤ N + 1 := by
          rw [Nat.card_Icc]
          omega
  · calc _ ≤ (Finset.univ : Finset (Fin N → Fin T)).card :=
          Finset.card_le_card_of_injOn _ (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _))
            (eq10_injOn N T R)
      _ = T ^ N := by simp

end EffectiveBogomolov.Proofs
