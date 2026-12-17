-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import EffectiveBogomolov.Proofs.Choice
public import EffectiveBogomolov.Proofs.Separation
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! # Independent multiples over a possibly nonreduced base

After trivializing on a finite affine cover, section values in the
associated local rings detect equality. A local square matrix that
is invertible after reduction already has unit determinant. -/

public section

namespace EffectiveBogomolov.Proofs

open Matrix IsLocalRing

variable {ι J P : Type*} [Fintype ι] [DecidableEq ι] [Fintype J]

/-- Algebraic form of (13). The index type `ι` measures the length of
an orbit scheme. The columns of `A` are the restrictions of the available
sections in residue coordinates. The coefficients in the common ground
field are chosen simultaneously at every point.

The hypotheses express separation by local values, surjectivity on
each residue fibre, reduction of the lifted orbit sections, and the
pullback identity for a product with an invariant section. -/
theorem independent_multiples (k : Type*) [Field k] [Infinite k] [Finite P]
    (R : P → Type*) [∀ p, CommRing (R p)] [∀ p, IsLocalRing (R p)]
    [∀ p, Algebra k (ResidueField (R p))]
    {V W : Type*} [AddCommGroup W]
    (value : ∀ p, V → R p)
    (hsep : ∀ v w, (∀ p, value p v = value p w) → v = w)
    (A : ∀ p, Matrix ι J (ResidueField (R p)))
    (hspan : ∀ p, ∃ L : Matrix J ι (ResidueField (R p)), A p * L = 1)
    (u : ∀ p, (J → k) → ι → R p)
    (hres : ∀ p y t, residue (R p) (u p y t) =
      ∑ j, A p t j * algebraMap k (ResidueField (R p)) (y j))
    (mult : (J → k) → V → W) (pull : ∀ p, W →+ (ι → R p))
    (hprod : ∀ p y v t, pull p (mult y v) t = u p y t * value p v) :
    ∃ X : Matrix J ι k, Function.Injective
      (fun v : ι → V => ∑ i, mult (fun j => X j i) (v i)) := by
  obtain ⟨X, hX⟩ := simultaneous_bases k _ A hspan
  let T : ∀ p, Matrix ι ι (R p) := fun p => Matrix.of fun t i => u p (fun j => X j i) t
  have hunit (p : P) : IsUnit (T p) := by
    rw [Matrix.isUnit_iff_isUnit_det, ← residue_ne_zero_iff_isUnit, RingHom.map_det]
    have hred : (residue (R p)).mapMatrix (T p) =
        A p * X.map (algebraMap k (ResidueField (R p))) := by
      ext t i
      exact hres p (fun j => X j i) t
    rw [hred]
    exact hX p
  have heval (p : P) (v : ι → V) :
      pull p (∑ i, mult (fun j => X j i) (v i)) = T p *ᵥ (fun i => value p (v i)) := by
    rw [map_sum]
    funext t
    rw [Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ => hprod p (fun j => X j i) (v i) t
  refine ⟨X, ?_⟩
  intro v w heq
  funext i
  apply hsep
  intro p
  have hlocal := ((heval p v).symm.trans (congrArg (pull p) heq)).trans (heval p w)
  exact congrFun (Matrix.mulVec_injective_of_isUnit (hunit p) hlocal) i

/-- Localizing the coordinates on a finite affine cover at all associated
primes gives a finite separating family. The chart rings may have
embedded primes. -/
theorem associated_chart_values {C V : Type*} [Finite C]
    (R : C → Type*) [∀ c, CommRing (R c)] [∀ c, IsNoetherianRing (R c)]
    (coord : ∀ c, V → R c)
    (hcoord : ∀ v w, (∀ c, coord c v = coord c w) → v = w) :
    Finite (Σ c, associatedPrimes (R c) (R c)) ∧
    ∀ v w, (∀ c, ∀ P : associatedPrimes (R c) (R c),
      algebraMap (R c) (Localization.AtPrime P.1) (coord c v) =
      algebraMap (R c) (Localization.AtPrime P.1) (coord c w)) → v = w := by
  constructor
  · let inst : ∀ c, Finite (associatedPrimes (R c) (R c)) :=
      fun c => (associatedPrimes.finite (R c) (R c)).to_subtype
    infer_instance
  intro v w heq
  apply hcoord
  intro c
  apply sub_eq_zero.mp
  apply sec4_3_eq_zero_of_associated
  intro P _ hp
  rw [map_sub]
  exact sub_eq_zero.mpr (heq c ⟨P, hp⟩)

end EffectiveBogomolov.Proofs
