-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import EffectiveBogomolov.Defs.Core
import EffectiveBogomolov.Proofs.Degree
import EffectiveBogomolov.Proofs.Separation
import EffectiveBogomolov.Proofs.Exponents
import EffectiveBogomolov.Proofs.Prime
import EffectiveBogomolov.Proofs.Budget
import EffectiveBogomolov.Proofs.Basics
import EffectiveBogomolov.Proofs.Characters
import EffectiveBogomolov.Proofs.Level
import EffectiveBogomolov.Proofs.TwoCases
import EffectiveBogomolov.Proofs.Choice
import EffectiveBogomolov.Proofs.Multiples
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Basic
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Adjoin.Basic
public import Mathlib.Algebra.Algebra.Operations
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Paper statements for "The effective Bogomolov conjecture up to logarithms for all abelian
varieties and their products with tori"

One declaration per formalized claim, named by the paper's section and numbering.

Theorem 1 (the lower bound (2) for the essential minimum) and Theorem 2 (the covering theorem
(25)) concern abelian varieties over number fields, the Néron–Tate height, degrees and Hilbert
functions of projective varieties, abelian schemes over discrete valuation rings, and the
Frobenius and Verschiebung isogenies. The library lacks the combination of height, degree and
reduction results needed here in arbitrary dimension, so the two theorems themselves are not
formalized. The declarations below cover selected arithmetic and algebraic steps of the paper,
each stated as printed, in full generality where the paper's argument allows:

* §1.1: existence of the minimum in (1), `δ ≥ D⁻¹`, and the deduction of (3) from (2);
* §1.2: the comparison of logarithms `D max(1,δ) ≤ D²δ ≤ (D max(1,δ))²`;
* §2.1: the integral matrices congruent to one modulo three form a torsion-free group;
* §2.2: the explicit constants `C_N = 2(N+1)`, `c_N = 2^(-N)/N!` in the lower estimate (4);
* §3.2: the rank consequence `m ≤ 2R_*` of (9);
* §3.3: the two counts behind (10);
* §4.3: the degree filtration of a finite algebra is full in degree `m - 1`; an element of a
  Noetherian ring that vanishes at every associated prime is zero; associated primes on a finite
  Noetherian cover are finitely many and detect sections; the simultaneous choice of the forms over
  an infinite field; and the injectivity of (13) from its local data;
* §5.2: the `p^s` exponent vectors give distinct weights modulo `pM`;
* §6.2: a nonincreasing dimension sequence repeats consecutively;
* §6.3: the prime-counting lower bound and the usable prime;
* §7.1–§7.2: the exponent inequalities for (17) and both contradictions of §7.2;
* §8.1–§8.2: the exponents `β, d, c`, the contradiction of §8.1, and the degree bookkeeping.
-/

public section

namespace EffectiveBogomolov

/-! ### §1.1: the obstruction index (1) and the corollary (3) -/

/-- **§1.1, after (1)**: "The minimum exists by integrality of the degrees and finiteness of the
set of dimensions." For any nonempty set `S` of pairs `(deg Z, dim Z)` of natural numbers with
`dim Z < u`, the quantity `(deg Z / D)^(1/(u - dim Z))` attains its minimum on `S`. -/
theorem sec1_1_obstruction_min_exists (D u : ℕ) (S : Set (ℕ × ℕ)) (hS : S.Nonempty)
    (hdim : ∀ z ∈ S, z.2 < u) :
    ∃ z ∈ S, ∀ w ∈ S, obstructionTerm D u z.1 z.2 ≤ obstructionTerm D u w.1 w.2 := by
  exact Proofs.sec1_1_obstruction_min_exists D u S hS hdim

/-- **§1.1, after (1)**: "In particular `δ ≥ D⁻¹`." Every candidate in (1), of positive degree
and dimension below `u`, gives a value at least `D⁻¹`. -/
theorem sec1_1_obstruction_ge_inv (D u degZ dimZ : ℕ) (hD : 1 ≤ D) (hdeg : 1 ≤ degZ)
    (hdim : dimZ < u) :
    ((D : ℝ))⁻¹ ≤ obstructionTerm D u degZ dimZ := by
  exact Proofs.sec1_1_obstruction_ge_inv D u degZ dimZ hD hdeg hdim

/-- **§1.1, (2) ⇒ (3)**: "For `e = u - dim V` it follows that
`μ(V) ≥ c (D / deg V)^(1/e) (log(3 + D + deg V))^(-C)`. Indeed `δ ≤ (deg V / D)^(1/e)` and
`D max(1, δ) ≤ D + deg V`." Here `δ ≤ obstructionTerm D u degV dimV` records that `V` itself is a
candidate in (1). -/
theorem sec1_1_eq3_of_eq2 (c C μ δ : ℝ) (D u degV dimV : ℕ) (hc : 0 < c) (hC : 0 < C)
    (hD : 1 ≤ D) (hdegV : 1 ≤ degV) (hdim : dimV < u) (hδpos : 0 < δ)
    (hδ : δ ≤ obstructionTerm D u degV dimV)
    (h2 : c / (δ * Real.log (3 + (D : ℝ) * max 1 δ) ^ C) ≤ μ) :
    c * ((D : ℝ) / degV) ^ ((1 : ℝ) / ((u - dimV : ℕ) : ℝ)) *
      Real.log (3 + (D : ℝ) + degV) ^ (-C) ≤ μ := by
  exact Proofs.sec1_1_eq3_of_eq2 c C μ δ D u degV dimV hc hC hD hdegV hdim hδpos hδ h2

/-! ### §1.2: comparison of logarithms -/

/-- **§1.2**: "`D max(1, δ) ≤ D²δ ≤ (D max(1, δ))²` by `δ ≥ D⁻¹`." -/
theorem sec1_2_log_comparison (D δ : ℝ) (hD : 1 ≤ D) (hδ : D⁻¹ ≤ δ) :
    D * max 1 δ ≤ D ^ 2 * δ ∧ D ^ 2 * δ ≤ (D * max 1 δ) ^ 2 := by
  exact Proofs.sec1_2_log_comparison D δ hD hδ

/-! ### §2.1: the congruence subgroup of level three -/

/-- **§2.1**: "The subgroup of integral invertible matrices congruent to one modulo three is
torsion-free." -/
theorem sec2_1_level_three_torsion_free (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ)
    (h3 : ∀ i j, (3 : ℤ) ∣ (A - 1) i j) (k : ℕ) (hk : 1 ≤ k) (hA : A ^ k = 1) : A = 1 := by
  exact Proofs.sec2_1_level_three_torsion_free n A h3 k hk hA

/-! ### §2.2: the constants in the lower Hilbert estimate (4) -/

/-- **§2.2**: "For `k > qv` the lower bound is therefore at least `Δ binom(k + N - qv, r)`. We can
take `C_N = 2(N+1)` and `c_N = 2^(-N)/N!`." With `r + q = N` and `k ≥ C_N v`:
`c_N k^r ≤ binom(k + N - qv, r)` (the common factor `Δ` omitted). -/
theorem sec2_2_hilbert_lower_constants (N r q v k : ℕ) (hrq : r + q = N) (hv : 1 ≤ v)
    (hk : 2 * (N + 1) * v ≤ k) :
    ((2 : ℝ) ^ N * N.factorial)⁻¹ * (k : ℝ) ^ r ≤ ((k + N - q * v).choose r : ℝ) := by
  exact Proofs.sec2_2_hilbert_lower_constants N r q v k hrq hv hk

/-! ### §3.2: the rank consequence of (9) -/

/-- **§3.2, after (9)**: "Consequently for `k h₀ ≤ 1` and `T = ⌈C₁ log(2k)⌉` with a sufficiently
large effective fixed `C₁`, we have `m ≤ 2R_*`. Here use `[K_v : ℚ_p] ≥ 1` and `log p ≥ log 2`."
Here `κ = [K : ℚ]` is the degree of the fixed number field, `dv = [K_v : ℚ_p]`, and the hypothesis
is inequality (9). `C₁` depends only on `κ` and `C₀`. -/
theorem sec3_2_rank_bound (κ C₀ : ℝ) (hκ : 1 ≤ κ) (hC₀ : 0 ≤ C₀) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ (k : ℕ) (h₀ : ℝ) (p : ℕ) (dv : ℝ) (m R : ℕ),
      1 ≤ k → (k : ℝ) * h₀ ≤ 1 → p.Prime → 1 ≤ dv →
      dv / κ * (⌈C₁ * Real.log (2 * k)⌉₊ : ℝ) * Real.log p * max ((m : ℝ) - R) 0 ≤
        m * (C₀ * Real.log (2 * k) + k * h₀) →
      m ≤ 2 * R := by
  exact Proofs.sec3_2_rank_bound κ C₀ hκ hC₀

/-! ### §3.3: the counts behind (10) -/

/-- **§3.3**: "the interval in (10) permits at most `N+1` nonnegative integers `j`", and "the first
`N` remainders determine the last by the sum constraint, giving at most `T^N` vectors". -/
theorem sec3_3_eq10_counts (N T k R : ℕ) (hT : 1 ≤ T) :
    ((Finset.range (k + 1)).filter
        (fun j : ℕ => (k : ℝ) / T - (N + 1) < j ∧ (j : ℝ) ≤ (k : ℝ) / T)).card ≤ N + 1 ∧
      ((Finset.univ : Finset (Fin (N + 1) → Fin T)).filter
        (fun ρ => ∑ i, (ρ i : ℕ) = R)).card ≤ T ^ N := by
  exact Proofs.sec3_3_eq10_counts N T k R hT

/-! ### §4.3: multiplication by separating sections -/

/-- **§4.3**: "In the coordinate algebra the degree filtration starts with dimension one and
increases at each step until full, since equality at any step implies stability under all
coordinate functions. Degree `m_A - 1` suffices." For a finite-dimensional commutative algebra `A`
generated by `S`, the span of the products of at most `finrank - 1` elements of `S` is all of
`A`. -/
theorem sec4_3_filtration_full {k A : Type*} [Field k] [CommRing A] [Algebra k A]
    [FiniteDimensional k A] (S : Set A) (hS : Algebra.adjoin k S = ⊤) :
    (Submodule.span k (insert (1 : A) S)) ^ (Module.finrank k A - 1) = ⊤ := by
  exact Proofs.sec4_3_filtration_full S hS

/-- **§4.3, end of proof of (13)**: "any nonzero cyclic submodule would have an associated prime
among those of the ring and would remain nonzero there." An element of a Noetherian ring whose
image vanishes in the localization at every associated prime of the ring is zero. -/
theorem sec4_3_eq_zero_of_associated {R : Type*} [CommRing R] [IsNoetherianRing R] (x : R)
    (hx : ∀ (P : Ideal R) [P.IsPrime], P ∈ associatedPrimes R R →
      algebraMap R (Localization.AtPrime P) x = 0) :
    x = 0 := by
  exact Proofs.sec4_3_eq_zero_of_associated x hx

/-- **§4.3, choice of the forms**: "Choose the forms so their translates give a basis at every such
fibre. There are finitely many associated points ... For each, the determinant in the coefficients
is a nonzero polynomial over a field extending `κ`. Such a condition can be met simultaneously with
coefficients in `κ`." Here `k` is the infinite field `κ`, the finitely many points `p` have residue
fields `K p ⊇ k`, and `A p` (columns indexed by the coefficients `J` of degree `d` forms) is the
restriction to the orbit scheme at `p`, assumed surjective ("Degree `d` forms surject onto the
restrictions to that finite scheme"). -/
theorem sec4_3_simultaneous_bases {ι J : Type*} [Fintype ι] [DecidableEq ι] [Fintype J]
    (k : Type*) [Field k] [Infinite k]
    {P : Type*} [Finite P] (K : P → Type*) [∀ p, Field (K p)] [∀ p, Algebra k (K p)]
    (A : ∀ p, Matrix ι J (K p))
    (hspan : ∀ p, ∃ L : Matrix J ι (K p), A p * L = 1) :
    ∃ X : Matrix J ι k, ∀ p, (A p * X.map (algebraMap k (K p))).det ≠ 0 := by
  exact Proofs.simultaneous_bases k K A hspan

/-- **§4.3, (13) in local form**: the deduction of the injectivity of (13) from its local data,
over local rings that may be nonreduced. `R p` are the local rings at the finitely many associated
points; `value p v` is the value of a section `v` in a local trivialization, and these values
detect `v` (`hsep`); `u p y t` is the `t`-th coordinate, in a local basis of the pushforward of rank
`|ι|`, of the pullback by the action of the form with coefficients `y ∈ κ^J`, whose residue is the
restriction `A p y` to the orbit scheme (`hres`), with `A p` surjective (`hspan`); `pull p` is pullback
by the action followed by pushforward, and `hprod` is "The line bundle ... and every `v_i` in it pull
back exactly as under `π` ... Apply `π_*` and the projection formula." Conclusion: for some forms
`X` with coefficients in `κ`, the map `(v_i) ↦ ∑ u_i v_i` of (13) is injective. -/
theorem sec4_3_eq13_local_injective {ι J : Type*} [Fintype ι] [DecidableEq ι] [Fintype J]
    (k : Type*) [Field k] [Infinite k] {P : Type*} [Finite P]
    (R : P → Type*) [∀ p, CommRing (R p)] [∀ p, IsLocalRing (R p)]
    [∀ p, Algebra k (IsLocalRing.ResidueField (R p))]
    {V W : Type*} [AddCommGroup W]
    (value : ∀ p, V → R p)
    (hsep : ∀ v w, (∀ p, value p v = value p w) → v = w)
    (A : ∀ p, Matrix ι J (IsLocalRing.ResidueField (R p)))
    (hspan : ∀ p, ∃ L : Matrix J ι (IsLocalRing.ResidueField (R p)), A p * L = 1)
    (u : ∀ p, (J → k) → ι → R p)
    (hres : ∀ p y t, IsLocalRing.residue (R p) (u p y t) =
      ∑ j, A p t j * algebraMap k (IsLocalRing.ResidueField (R p)) (y j))
    (mult : (J → k) → V → W) (pull : ∀ p, W →+ (ι → R p))
    (hprod : ∀ p y v t, pull p (mult y v) t = u p y t * value p v) :
    ∃ X : Matrix J ι k, Function.Injective
      (fun v : ι → V => ∑ i, mult (fun j => X j i) (v i)) := by
  exact Proofs.independent_multiples k R value hsep A hspan u hres mult pull hprod

/-- **§4.3, associated points on a finite cover**: "There are finitely many associated points,
including the embedded ones", and on a finite affine cover by Noetherian charts whose coordinates
detect sections, the localizations at the associated primes of the charts detect sections. -/
theorem sec4_3_associated_detect {C V : Type*} [Finite C]
    (R : C → Type*) [∀ c, CommRing (R c)] [∀ c, IsNoetherianRing (R c)]
    (coord : ∀ c, V → R c)
    (hcoord : ∀ v w, (∀ c, coord c v = coord c w) → v = w) :
    Finite (Σ c, associatedPrimes (R c) (R c)) ∧
    ∀ v w, (∀ c, ∀ P : associatedPrimes (R c) (R c),
      algebraMap (R c) (Localization.AtPrime P.1) (coord c v) =
      algebraMap (R c) (Localization.AtPrime P.1) (coord c w)) → v = w := by
  exact Proofs.associated_chart_values R coord hcoord

/-! ### §5.2: distinct weights modulo `p M_T` -/

/-- **§5.2**: "Select coordinate characters whose residues give a basis of `M_T / p M_T`. Use all
exponents from `0` to `p - 1`" — the resulting `p^s` weights are distinct modulo `p M_T`. Here the
hypothesis `hind` says that the residues of `χ` are independent modulo `p`. -/
theorem sec5_2_distinct_weights {M : Type*} [AddCommGroup M] (p s : ℕ) (χ : Fin s → M)
    (hind : ∀ c : Fin s → ℤ, (∃ y : M, ∑ j, c j • χ j = (p : ℤ) • y) → ∀ j, (p : ℤ) ∣ c j)
    (e e' : Fin s → Fin p)
    (h : ∃ y : M, ∑ j, ((e j : ℕ) : ℤ) • χ j - ∑ j, ((e' j : ℕ) : ℤ) • χ j = (p : ℤ) • y) :
    e = e' := by
  exact Proofs.sec5_2_distinct_weights p s χ hind e e' h

/-! ### §6.2: the repeated dimension -/

/-- **§6.2** (and again §7.2, §8.1): "The largest dimension ... is nonincreasing and belongs to
`{dim V, …, u-1}`. In `g+1` choices it repeats consecutively." -/
theorem sec6_2_consecutive_repeat (n lo hi : ℕ) (f : ℕ → ℕ)
    (hanti : ∀ i, i < n → f (i + 1) ≤ f i) (hrange : ∀ i, i ≤ n → lo ≤ f i ∧ f i ≤ hi)
    (hsize : hi - lo < n) :
    ∃ i, i < n ∧ f (i + 1) = f i := by
  exact Proofs.sec6_2_consecutive_repeat n lo hi f hanti hrange hsize

/-! ### §6.3: a usable prime -/

/-- **§6.3**: "The central binomial coefficient is at least `4^m/(2m+1)`. Each prime contributes a
power at most `2m` ... Thus the number of primes at most `2m` is at least
`(m log 4 - log(2m+1)) / log(2m)`." -/
theorem sec6_3_primeCounting_lower (m : ℕ) (hm : 1 ≤ m) :
    ((m : ℝ) * Real.log 4 - Real.log (2 * m + 1)) / Real.log (2 * m) ≤
      (Nat.primeCounting (2 * m) : ℝ) := by
  exact Proofs.sec6_3_primeCounting_lower m hm

/-- **§6.3**: "If an integer `M ≥ 1` satisfies `log M ≤ C_* B` with `C_*` fixed, then for fixed
`σ > 1` and sufficiently large `B` there exists a prime `B^σ ≤ p ≤ B^(2σ)`, `p ∤ M`." -/
theorem sec6_3_usable_prime (Cstar σ : ℝ) (hσ : 1 < σ) :
    ∃ B₀ : ℝ, ∀ B : ℝ, B₀ ≤ B → ∀ M : ℕ, 1 ≤ M → Real.log M ≤ Cstar * B →
      ∃ p : ℕ, p.Prime ∧ B ^ σ ≤ (p : ℝ) ∧ (p : ℝ) ≤ B ^ (2 * σ) ∧ ¬ p ∣ M := by
  exact Proofs.sec6_3_usable_prime Cstar σ hσ

/-! ### §7.1–§7.2: exponents and the two contradictions -/

/-- **§7.1–§7.2**, the exponent facts for (17) with `a_- = a_i`, `a_+ = a_(i+1)`,
`σ = a_+/(40(g+1))`: `σ > N+1`; `a_+/2 + 4σ < a_+`; `N+1+2gσ+c(a_- - a_+/3) < 0` for
`1 ≤ c ≤ g`; `N+1 < a_+/200`; `c a_- < a_+/200` for `c ≤ g`; `6gσ < 3a_+/20`. -/
theorem sec7_exponents (g N i : ℕ) :
    ((N : ℝ) + 1 < sigma17 g N i) ∧
    ((exponentA g N (i + 1) : ℝ) / 2 + 4 * sigma17 g N i < exponentA g N (i + 1)) ∧
    (∀ c : ℕ, 1 ≤ c → c ≤ g →
      (N : ℝ) + 1 + 2 * g * sigma17 g N i +
        c * ((exponentA g N i : ℝ) - (exponentA g N (i + 1) : ℝ) / 3) < 0) ∧
    ((N : ℝ) + 1 < (exponentA g N (i + 1) : ℝ) / 200) ∧
    (∀ c : ℕ, c ≤ g → (c : ℝ) * exponentA g N i < (exponentA g N (i + 1) : ℝ) / 200) ∧
    (6 * (g : ℝ) * sigma17 g N i < 3 * (exponentA g N (i + 1) : ℝ) / 20) := by
  exact Proofs.sec7_exponents g N i

/-- **§7.2, case `r' = r`**: "`p^(r-s) ≪ B^(N+1)`. This contradicts `r - s ≥ 1` and `σ > N+1`."
For every implied constant `K`, once `B` is large, no `p ≥ B^σ` and `e ≥ 1` satisfy
`p^e ≤ K B^(N+1)`. (The same step closes the case `r' = r` of §8.1 with `σ = β`.) -/
theorem sec7_2_equal_dim_contradiction (N : ℕ) (σ K : ℝ) (hσ : (N : ℝ) + 1 < σ) :
    ∃ B₀ : ℝ, ∀ B : ℝ, B₀ ≤ B → ∀ p : ℝ, B ^ σ ≤ p → ∀ e : ℕ, 1 ≤ e →
      K * B ^ ((N : ℝ) + 1) < p ^ e := by
  exact Proofs.sec7_2_equal_dim_contradiction N σ K hσ

/-- **§7.2, case `r' > r`**: "`B^((r'-r)a_+/3) ≪ B^(N+1+c a_- + 2σ(r-s+2c'))`. ... This too is
impossible." Uniformly in the consecutive pair `a_i, a_(i+1)`, in `c ≤ g`, in
`x = r - s + 2c' ≤ 3g` and in `e = r' - r ≥ 1`. -/
theorem sec7_2_larger_dim_contradiction (g N : ℕ) (K : ℝ) :
    ∃ B₀ : ℝ, ∀ B : ℝ, B₀ ≤ B → ∀ i c x e : ℕ, c ≤ g → x ≤ 3 * g → 1 ≤ e →
      K * B ^ ((N : ℝ) + 1 + c * (exponentA g N i : ℝ) + 2 * sigma17 g N i * x) <
        B ^ ((e : ℝ) * (exponentA g N (i + 1) : ℝ) / 3) := by
  exact Proofs.sec7_2_larger_dim_contradiction g N K

/-- **§7.2, both cases together** ("This proves (18)"): the inequalities that §7.2 collects cannot
all hold once `B` is large. Here `a_- = a_i`, `a_+ = a_(i+1)`, `σ = a_+/(40(g+1))` as in (17);
`D = deg H`, `u = dim H ≤ g`; `W` has dimension `r` with connected stabilizer of dimension `s < r`;
`W'` has dimension `r'` with `r ≤ r' < u`; `k ≥ t B^(a_+/3)` is the upper degree of the second
choice and `k_- ≤ 2 t B^(a_-)` the lower degree of the first; the prime satisfies
`B^σ ≤ p ≤ B^(2σ)`. The hypotheses are: the upper bound of (20), `deg W ≤ D k_-^c` with
`c = u - r`; (24) with its implied constant `K`; for `r' = r`, (21) `deg W' = p^(2(r-s)) deg W`; for
`r' > r`, the bound `p^(2c') deg W' ≥ D t^(c')` from (6) and (19), with `c' = u - r'`. -/
theorem sec7_2_two_cases (g N : ℕ) (K : ℝ) :
    ∃ B₀ : ℝ, ∀ B : ℝ, B₀ ≤ B →
      ∀ (i u r s r' : ℕ) (D t k kminus p degW degW' : ℝ),
        u ≤ g → s < r → r ≤ r' → r' < u →
        1 ≤ D → 0 < t → 0 < k → 0 ≤ kminus → 0 < degW → 0 < degW' →
        B ^ sigma17 g N i ≤ p → p ≤ B ^ (2 * sigma17 g N i) →
        t * B ^ ((exponentA g N (i + 1) : ℝ) / 3) ≤ k →
        kminus ≤ 2 * t * B ^ (exponentA g N i : ℝ) →
        degW ≤ D * kminus ^ (u - r) →
        degW' * k ^ r' ≤ K * B ^ ((N : ℝ) + 1) * p ^ (r - s) * degW * k ^ r →
        (r' = r → degW' = p ^ (2 * (r - s)) * degW) →
        (r < r' → D * t ^ (u - r') ≤ p ^ (2 * (u - r')) * degW') →
        False := by
  exact Proofs.sec7_2_two_cases g N K

/-! ### §8.1: the cut -/

/-- **§8.1**: with `β = N+4` and `d = 10(g+1)β`: `β > N+1` (used for `r' = r`) and
`d > N+1+6gβ` ("This contradicts the choice of `d`"). -/
theorem sec8_1_exponents (g N : ℕ) : N + 1 < beta8 N ∧ N + 1 + 6 * g * beta8 N < d8 g N := by
  exact Proofs.sec8_1_exponents g N

/-- **§8.1, case `r' > r`**: "`B^(d(r'-r)) ≤ (k/M)^(r'-r) ≪ B^(N+1+6gβ)`. This contradicts the
choice of `d`." For every implied constant `K`, once `B` is large, uniformly in `e = r'-r ≥ 1`. -/
theorem sec8_1_larger_dim_contradiction (g N : ℕ) (K : ℝ) :
    ∃ B₀ : ℝ, ∀ B : ℝ, B₀ ≤ B → ∀ e : ℕ, 1 ≤ e →
      K * B ^ (N + 1 + 6 * g * beta8 N) < B ^ (d8 g N * e) := by
  exact Proofs.sec8_1_larger_dim_contradiction g N K

/-- **§8.1, both cases together** ("We have proved the cut assertion"): the inequalities that
§8.1 collects cannot all hold once `B` is large. `W` has dimension `r`, connected stabilizer of
dimension `s < r`, and `Λ(W) ≤ M`; `W'` has dimension `r'` with `r ≤ r' ≤ g`; `k ≥ M B^d`; the
prime satisfies `B^β ≤ p ≤ B^(2β)`. The hypotheses are: the display of §8.1 from (4) and (16)
with its implied constant `K`; for `r' = r`, (8) `deg W' = p^(2(r-s)) deg W`; for `r' > r`, a
component `U` of the inverse image with `deg U ≤ p^(2(g-r')) deg W'` (by (6)) and
`deg W ≤ M^(r'-r) deg U` (by `Λ(W) ≤ M`). -/
theorem sec8_1_two_cases (g N : ℕ) (K : ℝ) :
    ∃ B₀ : ℝ, ∀ B : ℝ, B₀ ≤ B →
      ∀ (r s r' : ℕ) (M k p degW degW' degU : ℝ),
        s < r → r ≤ r' → r' ≤ g → 0 < M → 0 < k → 0 < degW → 0 < degW' →
        B ^ beta8 N ≤ p → p ≤ B ^ (2 * beta8 N) →
        M * B ^ d8 g N ≤ k →
        degW' * k ^ r' ≤ K * B ^ (N + 1) * p ^ (r - s) * degW * k ^ r →
        (r' = r → degW' = p ^ (2 * (r - s)) * degW) →
        (r < r' → degU ≤ p ^ (2 * (g - r')) * degW' ∧ degW ≤ M ^ (r' - r) * degU) →
        False := by
  exact Proofs.sec8_1_two_cases g N K

/-! ### §8.2: the degree bookkeeping -/

/-- **§8.2**: "Every increment of `E` above `r` is at most `A_r - 2`." -/
theorem sec8_2_increment (g N r r' : ℕ) (hr : r < r') (hr' : r' ≤ g) :
    E8 g N r' - E8 g N (r' - 1) + 2 ≤ A8 g N r := by
  exact Proofs.sec8_2_increment g N r r' hr hr'

/-- **§8.2, enlargement step**: "Its degree is less than `(deg W)(m B^(A_r))^(-(q-r))`. ... the
cost ratio is at most `B^(-2(q-r))`." Costs are `(deg W) m^r B^(E_r)`. -/
theorem sec8_2_enlarge_ratio (g N r q : ℕ) (hrq : r < q) (hq : q ≤ g) (m B degW degU : ℝ)
    (hm : 1 ≤ m) (hB : 1 ≤ B) (hU : 0 ≤ degU)
    (hdeg : degU * (m * B ^ A8 g N r) ^ (q - r) ≤ degW) :
    B ^ (2 * (q - r)) * (degU * m ^ q * B ^ E8 g N q) ≤ degW * m ^ r * B ^ E8 g N r := by
  exact Proofs.sec8_2_enlarge_ratio g N r q hrq hq m B degW degU hm hB hU hdeg

/-- **§8.2, cut step**: "Their total cost is at most `B^(-1)` times the parent's cost by Bézout and
the defining increment of `E_r`." The children of a node of dimension `r ≥ 1` have total degree
`S ≤ (deg W)·(degree of the cut)`, the cut having degree at most `m` (an original equation) or at
most `M B^c` with `M = m B^(A_r)` (§8.1). -/
theorem sec8_2_cut_ratio (g N r : ℕ) (hr : 1 ≤ r) (m B degW S δcut : ℝ) (hm : 1 ≤ m)
    (hB : 1 ≤ B) (hW : 0 ≤ degW) (hS0 : 0 ≤ S)
    (hδ : δcut ≤ max m (m * B ^ A8 g N r * B ^ c8 g N)) (hS : S ≤ degW * δcut) :
    B * (S * m ^ (r - 1) * B ^ E8 g N (r - 1)) ≤ degW * m ^ r * B ^ E8 g N r := by
  exact Proofs.sec8_2_cut_ratio g N r hr m B degW S δcut hm hB hW hS0 hδ hS

/-- **§8.2**: "Then `T_(j+1) ≤ (T_j - F_j)/B`, so `T_j ≤ B^(-j) T_0` and `T_j + ∑_(i<j) F_i` is
nonincreasing." -/
theorem sec8_2_cost_recursion (B : ℝ) (hB : 1 ≤ B) (T F : ℕ → ℝ) (hF0 : ∀ j, 0 ≤ F j)
    (hFT : ∀ j, F j ≤ T j) (hrec : ∀ j, B * T (j + 1) ≤ T j - F j) :
    (∀ j, T j * B ^ j ≤ T 0) ∧
      (∀ j, T (j + 1) + ∑ i ∈ Finset.range (j + 1), F i ≤ T j + ∑ i ∈ Finset.range j, F i) := by
  exact Proofs.sec8_2_cost_recursion B hB T F hF0 hFT hrec

/-- **§8.2**: "Take `C_4 ≥ max(E_g, A_0 + c)`" — then every weight `B^(E_r)`, `r ≤ g`, is at most
`B^(C_4)`, and every height threshold exponent `A_r + c` is at most `C_4`. -/
theorem sec8_2_constants (g N C₄ : ℕ) (hC : max (E8 g N g) (A8 g N 0 + c8 g N) ≤ C₄) :
    ∀ r, r ≤ g → E8 g N r ≤ C₄ ∧ A8 g N r + c8 g N ≤ C₄ := by
  exact Proofs.sec8_2_constants g N C₄ hC

end EffectiveBogomolov
