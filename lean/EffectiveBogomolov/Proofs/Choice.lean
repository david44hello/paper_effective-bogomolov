-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Simultaneous choice of separating sections over an infinite field

Each point can have a different residue field. One scalar projection
per point reduces the choice to avoiding one nonzero polynomial over
the common ground field. -/

public section

namespace EffectiveBogomolov.Proofs

open MvPolynomial

variable {k σ : Type*} [Field k]

/-- Extract one nonzero scalar component of an extension-valued polynomial.
The linear functional need not respect multiplication, since all variable
values in the evaluation lie in the ground field. -/
private theorem scalar_component {K : Type*} [Field K] [Algebra k K]
    {f : MvPolynomial σ K} (hf : f ≠ 0) :
    ∃ g : MvPolynomial σ k, g ≠ 0 ∧
      ∀ x : σ → k, eval x g ≠ 0 → eval (algebraMap k K ∘ x) f ≠ 0 := by
  classical
  have hcoeff : ∃ d, f.coeff d ≠ 0 := by
    by_contra! h
    exact hf (MvPolynomial.ext _ _ fun d => by simp [h d])
  obtain ⟨d, hd⟩ := hcoeff
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_ne_zero k hd
  let g : MvPolynomial σ k := ∑ e ∈ f.support, monomial e (φ (f.coeff e))
  refine ⟨g, ?_, ?_⟩
  · have hg : g.coeff d = φ (f.coeff d) := by
      simp [g, coeff_monomial, mem_support_iff.mpr hd]
    intro hzero
    apply hφ
    rw [← hg, hzero]
    simp
  · intro x hx hz
    apply hx
    have hmap : eval x g = φ (eval (algebraMap k K ∘ x) f) := by
      unfold g
      rw [map_sum, eval_eq (algebraMap k K ∘ x), map_sum]
      refine Finset.sum_congr rfl (fun e _ => ?_)
      rw [eval_monomial]
      unfold Finsupp.prod
      simp only [Function.comp_apply, ← map_pow, ← map_prod]
      rw [mul_comm (f.coeff e), ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
    rwa [hz, map_zero] at hmap

/-- Avoid finitely many nonzero polynomials over possibly different
extension fields by one assignment of coefficients in the base field. -/
theorem simultaneous_nonvanishing (k : Type*) [Field k] [Infinite k]
    {P : Type*} [Finite P] (K : P → Type*) [∀ p, Field (K p)] [∀ p, Algebra k (K p)]
    (f : ∀ p, MvPolynomial σ (K p)) (hf : ∀ p, f p ≠ 0) :
    ∃ x : σ → k, ∀ p, eval (algebraMap k (K p) ∘ x) (f p) ≠ 0 := by
  classical
  let := Fintype.ofFinite P
  choose g hg hgood using fun p => scalar_component (k := k) (hf p)
  have hprod : ∏ p, g p ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p _ => hg p
  have hex : ∃ x : σ → k, eval x (∏ p, g p) ≠ 0 := by
    by_contra! h
    exact hprod (MvPolynomial.funext fun x => by rw [h x, map_zero])
  obtain ⟨x, hx⟩ := hex
  rw [map_prod] at hx
  exact ⟨x, fun p => hgood p x (Finset.prod_ne_zero_iff.mp hx p (Finset.mem_univ p))⟩

variable {ι J : Type*} [Fintype ι] [DecidableEq ι] [Fintype J]

private noncomputable def determinantPolynomial {K : Type*} [Field K]
    (A : Matrix ι J K) : MvPolynomial (J × ι) K :=
  (A.map C * Matrix.of (fun j i => X (j, i))).det

private theorem eval_determinantPolynomial {K : Type*} [Field K]
    (A : Matrix ι J K) (x : J × ι → K) :
    eval x (determinantPolynomial A) = (A * Matrix.of (fun j i => x (j, i))).det := by
  unfold determinantPolynomial
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp [Matrix.mul_apply, map_sum]

/-- If the available sections span the orbit algebra at each point,
a single matrix of ground-field coefficients combines them into a basis
simultaneously at every point. The columns are the chosen sections. -/
theorem simultaneous_bases (k : Type*) [Field k] [Infinite k]
    {P : Type*} [Finite P] (K : P → Type*) [∀ p, Field (K p)] [∀ p, Algebra k (K p)]
    (A : ∀ p, Matrix ι J (K p))
    (hspan : ∀ p, ∃ L : Matrix J ι (K p), A p * L = 1) :
    ∃ X : Matrix J ι k, ∀ p, (A p * X.map (algebraMap k (K p))).det ≠ 0 := by
  have hpoly : ∀ p, determinantPolynomial (A p) ≠ 0 := by
    intro p hp
    obtain ⟨L, hL⟩ := hspan p
    have he := eval_determinantPolynomial (A p) (fun ji => L ji.1 ji.2)
    change eval _ _ = (A p * L).det at he
    rw [hp, map_zero, hL, Matrix.det_one] at he
    exact zero_ne_one he
  obtain ⟨x, hx⟩ := simultaneous_nonvanishing k K _ hpoly
  refine ⟨Matrix.of (fun j i => x (j, i)), fun p => ?_⟩
  specialize hx p
  rw [eval_determinantPolynomial] at hx
  exact hx

end EffectiveBogomolov.Proofs
