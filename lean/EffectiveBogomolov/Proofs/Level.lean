-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.Prime.Lemmas
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum

/-! # The principal congruence subgroup of level three

We lift divisibility of the entries of the difference from the identity
one power of three at a time. A prime-to-three exponent uses the linear
term, and cubing contributes one additional factor of three. -/

public section

namespace EffectiveBogomolov.Proofs

private theorem power_remainder {R : Type*} [Ring R] (X : R) (k : ℕ) :
    ∃ Z : R, (1 + X) ^ k = 1 + (k : R) * X + Z * (X * X) := by
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    obtain ⟨Z, hZ⟩ := ih
    refine ⟨(k : R) + Z + Z * X, ?_⟩
    rw [pow_succ, hZ, Nat.cast_succ]
    noncomm_ring

variable {n : ℕ}

private abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℤ

private def DivThree (a : ℕ) (X : Mat n) : Prop := ∀ i j, (3 : ℤ) ^ a ∣ X i j

private theorem divThree_mul {a b : ℕ} {X Y : Mat n}
    (hx : DivThree a X) (hy : DivThree b Y) : DivThree (a + b) (X * Y) := by
  intro i j
  rw [Matrix.mul_apply, pow_add]
  exact Finset.dvd_sum fun l _ => mul_dvd_mul (hx i l) (hy l j)

private theorem divThree_all {X : Mat n} (h : DivThree 1 X)
    (hlift : ∀ a : ℕ, 1 ≤ a → DivThree a X → DivThree (a + 1) X) : X = 0 := by
  have hall : ∀ a : ℕ, DivThree (a + 1) X := by
    intro a
    induction a with
    | zero => exact h
    | succ a ih => exact hlift (a + 1) (by omega) ih
  ext i j
  let m := (X i j).natAbs
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (hall m i j)
  rw [Int.natAbs_pow]
  change m < (3 : ℕ) ^ (m + 1)
  exact (Nat.lt_two_pow_self (n := m)).trans_le
    ((Nat.pow_le_pow_left (by decide : 2 ≤ 3) m).trans
      (Nat.pow_le_pow_right (by decide : 0 < 3) (by omega)))

private theorem prime_to_three {X : Mat n} (hx : DivThree 1 X) {k : ℕ}
    (hk : ¬ 3 ∣ k) (hpow : (1 + X) ^ k = 1) : X = 0 := by
  obtain ⟨Z, hz⟩ := power_remainder X k
  have hzero : (k : Mat n) * X + Z * (X * X) = 0 := by
    rw [hpow, add_assoc] at hz
    exact add_left_cancel (hz.symm.trans (add_zero _).symm)
  apply divThree_all hx
  intro a ha hx' i j
  have hz' : DivThree 0 Z := by intro u v; simp
  have hprod := divThree_mul hz' (divThree_mul hx' hx') i j
  have hdvd := (pow_dvd_pow (3 : ℤ) (show a + 1 ≤ 0 + (a + a) by omega)).trans hprod
  rw [← neg_eq_of_add_eq_zero_right hzero, Matrix.neg_apply, dvd_neg, ← nsmul_eq_mul, Matrix.smul_apply,
    nsmul_eq_mul] at hdvd
  have hp : Prime (3 : ℤ) := by norm_num; exact Nat.prime_three
  have hnd : ¬ (3 : ℤ) ∣ (k : ℤ) := by exact_mod_cast hk
  exact hp.pow_dvd_of_dvd_mul_left _ hnd hdvd

private theorem cube_of_level_three {X : Mat n} (hx : DivThree 1 X)
    (hpow : (1 + X) ^ 3 = 1) : X = 0 := by
  have hzero : ((3 : ℕ) : Mat n) * X + (3 + X) * (X * X) = 0 := calc
    _ = (1 + X) ^ 3 - 1 := by norm_num; noncomm_ring
    _ = 0 := by rw [hpow, sub_self]
  have hz : DivThree 1 (3 + X) := by
    intro i j
    rw [Matrix.add_apply]
    refine dvd_add ?_ (hx i j)
    rw [show (3 : Mat n) = ((3 : ℕ) : Mat n) by norm_num, Matrix.natCast_apply]
    split <;> norm_num
  apply divThree_all hx
  intro a ha hx' i j
  have hprod := divThree_mul hz (divThree_mul hx' hx') i j
  have hdvd := (pow_dvd_pow (3 : ℤ) (show a + 1 + 1 ≤ 1 + (a + a) by omega)).trans hprod
  rw [← neg_eq_of_add_eq_zero_right hzero, Matrix.neg_apply, dvd_neg, ← nsmul_eq_mul, Matrix.smul_apply,
    nsmul_eq_mul, pow_succ' _ (a + 1), Nat.cast_ofNat] at hdvd
  exact Int.dvd_of_mul_dvd_mul_left (by decide : (3 : ℤ) ≠ 0) hdvd

theorem sec2_1_level_three_torsion_free (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ)
    (h3 : ∀ i j, (3 : ℤ) ∣ (A - 1) i j) (k : ℕ) (hk : 1 ≤ k) (hA : A ^ k = 1) : A = 1 := by
  induction k using Nat.strong_induction_on generalizing A with
  | h k ih =>
    have hx : DivThree 1 (A - 1) := by intro i j; simpa using h3 i j
    have ha : 1 + (A - 1) = A := by rw [add_comm, sub_add_cancel]
    apply sub_eq_zero.mp
    by_cases hd : 3 ∣ k
    · obtain ⟨m, hm⟩ := hd
      have hlevel : DivThree 1 (A ^ 3 - 1) := by
        rw [← geom_sum_mul]
        exact divThree_mul (a := 0) (by intro i j; simp) hx
      have hpow : (A ^ 3) ^ m = 1 := by rwa [← pow_mul, ← hm]
      have hc := ih m (by omega) (A ^ 3) (fun i j => by simpa using hlevel i j)
        (by omega) hpow
      exact cube_of_level_three hx (by rwa [ha])
    · exact prime_to_three hx hd (by rwa [ha])

end EffectiveBogomolov.Proofs
