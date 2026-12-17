-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import EffectiveBogomolov.Defs.Core
public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Prime selection with a uniform effective threshold -/

public section

namespace EffectiveBogomolov.Proofs

open Real Chebyshev

private theorem theta_gap {x : ℝ} (hx : 256 ≤ x) :
    theta x + x ^ 2 / 8 < theta (x ^ 2) := by
  have hx' : 0 < x := by linarith
  have hsq : 2 ≤ x ^ 2 := by nlinarith
  have hlo : 1 / 2 ≤ log 2 := by
    have h := log_le_sub_one_of_pos (by norm_num : 0 < (2 : ℝ)⁻¹)
    rw [log_inv] at h
    linarith
  have hup : log 2 ≤ 1 := by
    linarith only [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hlog : log x ≤ x / 32 + 4 := by
    have h := log_le_sub_one_of_pos (by positivity : 0 < x / 2 ^ 5)
    rw [log_div hx'.ne' (by norm_num), log_pow] at h
    norm_num at h
    linarith only [hup, h]
  have hadd : log (x ^ 2 + 2) ≤ log 2 + 2 * log x := by
    have h := log_le_log (by positivity : 0 < x ^ 2 + 2)
      (by linarith only [hsq] : x ^ 2 + 2 ≤ 2 * x ^ 2)
    rw [log_mul (by norm_num) (by positivity), log_pow] at h
    simpa using h
  have hθ := theta_ge' (show 1 ≤ x ^ 2 by linarith)
  rw [sqrt_sq hx'.le, log_pow, Nat.cast_ofNat] at hθ
  have hθx := theta_le_log4_mul_x hx'.le
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow, Nat.cast_ofNat] at hθx
  have hmain := mul_le_mul_of_nonneg_left hlo (show 0 ≤ x ^ 2 - 1 by linarith)
  linarith only [hθ, hθx, hmain, hadd, hlog, hup, mul_le_mul_of_nonneg_left hup hx'.le,
    mul_le_mul_of_nonneg_left hlog hx'.le, mul_le_mul_of_nonneg_left hx hx'.le, hx]

/-- Unless a prime in the indicated interval survives, the large
primorial divides the small primorial times the excluded integer. -/
theorem prime_of_theta_gap {x y : ℝ} {M : ℕ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hM : 0 < M)
    (hgap : theta x + log M < theta y) :
    ∃ p : ℕ, p.Prime ∧ x < p ∧ (p : ℝ) ≤ y ∧ ¬ p ∣ M := by
  by_contra hnone
  have hdvd : primorial ⌊y⌋₊ ∣ primorial ⌊x⌋₊ * M := by
    rw [primorial_eq_prod_primesLE]
    refine Finset.prod_primes_dvd _ (fun p hp => (Nat.prime_of_mem_primesLE hp).prime) ?_
    intro p hp
    have hprime := Nat.prime_of_mem_primesLE hp
    by_cases hpx : (p : ℝ) ≤ x
    · exact dvd_mul_of_dvd_left (hprime.dvd_primorial_iff.mpr ((Nat.le_floor_iff hx).mpr hpx)) _
    · have hpy := (Nat.le_floor_iff hy).mp (Nat.mem_primesLE.mp hp).1
      have hdiv : p ∣ M := by
        by_contra h
        exact hnone ⟨p, hprime, lt_of_not_ge hpx, hpy, h⟩
      exact dvd_mul_of_dvd_right hdiv _
  have hle := Nat.le_of_dvd (Nat.mul_pos (primorial_pos _) hM) hdvd
  have hprim : 0 < (primorial ⌊y⌋₊ : ℝ) := by exact_mod_cast primorial_pos _
  have hprim' : 0 < (primorial ⌊x⌋₊ : ℝ) := by exact_mod_cast primorial_pos _
  rw [theta_eq_log_primorial, theta_eq_log_primorial,
    ← log_mul hprim'.ne' (by positivity)] at hgap
  exact hgap.not_ge (log_le_log hprim (by exact_mod_cast hle))

/-- The prime of Section 6.3. The threshold works simultaneously for
all real exponents at least one, hence also for the choice of Section 8.1. -/
theorem usable_prime {B C σ : ℝ} {M : ℕ}
    (hB : 256 ≤ B) (hC : 8 * C ≤ B) (hσ : 1 ≤ σ) (hM : 0 < M)
    (hlog : log M ≤ C * B) :
    ∃ p : ℕ, p.Prime ∧ B ^ σ ≤ p ∧ (p : ℝ) ≤ B ^ (2 * σ) ∧ ¬ p ∣ M := by
  have hb : 1 ≤ B := by linarith
  have hb' : 0 < B := zero_lt_one.trans_le hb
  have hx : B ≤ B ^ σ := by simpa using rpow_le_rpow_of_exponent_le hb hσ
  have hcost : log M ≤ (B ^ σ) ^ 2 / 8 := calc
    _ ≤ C * B := hlog
    _ ≤ B ^ 2 / 8 := by linarith only [mul_le_mul_of_nonneg_right hC hb'.le]
    _ ≤ _ := by gcongr
  have hgap := (add_le_add_right hcost (theta (B ^ σ))).trans_lt (theta_gap (hB.trans hx))
  obtain ⟨p, hp, hlo, hhi, hdiv⟩ := prime_of_theta_gap (by positivity) (by positivity) hM hgap
  refine ⟨p, hp, hlo.le, ?_, hdiv⟩
  rwa [mul_comm (2 : ℝ), rpow_mul hb'.le, rpow_two]

theorem sec6_3_primeCounting_lower (m : ℕ) (_hm : 1 ≤ m) :
    ((m : ℝ) * Real.log 4 - Real.log (2 * m + 1)) / Real.log (2 * m) ≤
      (Nat.primeCounting (2 * m) : ℝ) := by
  have h := Chebyshev.pi_ge (2 * m)
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
  push_cast at h ⊢
  convert h using 1
  ring

theorem sec6_3_usable_prime (Cstar σ : ℝ) (hσ : 1 < σ) :
    ∃ B₀ : ℝ, ∀ B : ℝ, B₀ ≤ B → ∀ M : ℕ, 1 ≤ M → Real.log M ≤ Cstar * B →
      ∃ p : ℕ, p.Prime ∧ B ^ σ ≤ (p : ℝ) ∧ (p : ℝ) ≤ B ^ (2 * σ) ∧ ¬ p ∣ M := by
  refine ⟨max 256 (8 * Cstar), ?_⟩
  intro B hB M hM hlog
  exact usable_prime (le_of_max_le_left hB) (le_of_max_le_right hB) hσ.le hM hlog

end EffectiveBogomolov.Proofs
