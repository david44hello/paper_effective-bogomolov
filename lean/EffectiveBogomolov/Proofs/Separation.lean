-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.RingTheory.Ideal.AssociatedPrime.Basic
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Adjoin.Basic
public import Mathlib.Algebra.Algebra.Operations
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # Separating sections and detection at associated primes -/

public section

namespace EffectiveBogomolov.Proofs

variable {k A : Type*} [Field k] [CommRing A] [Algebra k A]

/-- A stage stable under multiplication by the generators is stable
under the whole algebra. Since it contains the unit, it is full. -/
private theorem stable_stage {S : Set A} {V : Submodule k A} (hS : Algebra.adjoin k S = ⊤)
    (h1 : (1 : A) ∈ V) (hs : ∀ a ∈ S, a ∈ V)
    {n : ℕ} (he : V ^ (n + 1) ≤ V ^ n) : V ^ n = ⊤ := by
  apply top_unique
  intro a htop
  clear htop
  have ha : a ∈ Algebra.adjoin k S := by rw [hS]; trivial
  have hmul : ∀ b ∈ V ^ n, b * a ∈ V ^ n := by
    induction ha using Algebra.adjoin_induction with
    | mem x hx =>
      intro b hb
      apply he
      rw [pow_succ]
      exact Submodule.mul_mem_mul hb (hs x hx)
    | algebraMap r =>
      intro b hb
      rw [mul_comm, ← Algebra.smul_def]
      exact (V ^ n).smul_mem r hb
    | add x y _ _ hx hy =>
      intro b hb
      rw [mul_add]
      exact (V ^ n).add_mem (hx b hb) (hy b hb)
    | mul x y _ _ hx hy =>
      intro b hb
      rw [← mul_assoc]
      exact hy _ (hx b hb)
  have hone : (1 : A) ∈ V ^ n := by simpa using V.pow_mem_pow h1 n
  simpa using hmul 1 hone

theorem sec4_3_filtration_full {k A : Type*} [Field k] [CommRing A] [Algebra k A]
    [FiniteDimensional k A] (S : Set A) (hS : Algebra.adjoin k S = ⊤) :
    (Submodule.span k (insert (1 : A) S)) ^ (Module.finrank k A - 1) = ⊤ := by
  let V := Submodule.span k (insert (1 : A) S)
  have h1 : (1 : A) ∈ V := Submodule.subset_span (Set.mem_insert _ _)
  have hs : ∀ x ∈ S, x ∈ V := fun x hx => Submodule.subset_span (Set.mem_insert_of_mem _ hx)
  have hmono : ∀ n : ℕ, V ^ n ≤ V ^ (n + 1) := by
    intro n x hx
    rw [pow_succ]
    simpa only [mul_one] using Submodule.mul_mem_mul hx h1
  have hrank : ∀ n : ℕ, V ^ n ≠ ⊤ → n + 1 ≤ Module.finrank k (V ^ n : Submodule k A) := by
    intro n
    induction n with
    | zero =>
      intro h
      have hne : V ^ 0 ≠ ⊥ := by
        intro hbot
        have hone : (1 : A) ∈ V ^ 0 := by simpa using V.pow_mem_pow h1 0
        rw [hbot, Submodule.mem_bot] at hone
        apply h
        apply top_unique
        intro x _
        rw [hbot, Submodule.mem_bot]
        exact (mul_one x).symm.trans (by rw [hone, mul_zero])
      have hlt := Submodule.finrank_lt_finrank_of_lt (bot_lt_iff_ne_bot.mpr hne)
      rw [finrank_bot] at hlt
      exact hlt
    | succ n ih =>
      intro h
      have hn : V ^ n ≠ ⊤ := fun he => h (top_unique (he ▸ hmono n))
      have hlt : V ^ n < V ^ (n + 1) :=
        lt_of_le_not_ge (hmono n) fun he => hn (stable_stage hS h1 hs he)
      exact Nat.succ_le_of_lt ((ih hn).trans_lt (Submodule.finrank_lt_finrank_of_lt hlt))
  change V ^ (Module.finrank k A - 1) = ⊤
  by_contra h
  have hlt := (hrank _ h).trans_lt (Submodule.finrank_lt h)
  omega

theorem sec4_3_eq_zero_of_associated {R : Type*} [CommRing R] [IsNoetherianRing R] (x : R)
    (hx : ∀ (P : Ideal R) [P.IsPrime], P ∈ associatedPrimes R R →
      algebraMap R (Localization.AtPrime P) x = 0) :
    x = 0 := by
  by_contra h
  obtain ⟨P, hassoc, hle⟩ := exists_le_isAssociatedPrime_of_isNoetherianRing R x h
  let : P.IsPrime := hassoc.isPrime
  obtain ⟨s, hs⟩ := (IsLocalization.map_eq_zero_iff P.primeCompl
    (Localization.AtPrime P) x).mp (hx P hassoc)
  apply s.property
  apply hle
  rwa [Submodule.mem_colon_singleton, Submodule.mem_bot, smul_eq_mul]

end EffectiveBogomolov.Proofs
