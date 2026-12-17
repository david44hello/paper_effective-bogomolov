-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import EffectiveBogomolov.Defs.Core
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The two possible image dimensions in the obstruction and covering arguments -/

public section

namespace EffectiveBogomolov.Proofs

/-- Cancelling the common power of the evaluation degree in (24). -/
private theorem cancel_rank_degree {deg deg' k A p : ℝ} {r r' h : ℕ}
    (hk : 0 < k) (hrr : r ≤ r')
    (hrank : deg' * k ^ r' ≤ A * p ^ h * deg * k ^ r) :
    deg' * k ^ (r' - r) ≤ A * p ^ h * deg := by
  apply le_of_mul_le_mul_right _ (pow_pos hk r)
  rwa [mul_assoc, ← pow_add, Nat.sub_add_cancel hrr]

/-- If the dimensions coincide, image degree growth is quadratic in
the prime factor that occurs in the restriction bound. -/
private theorem rank_same_dimension {deg deg' p A : ℝ} {h : ℕ}
    (hdeg : 0 < deg) (hp : 1 ≤ p) (hh : 0 < h) (hlarge : A < p)
    (himage : p ^ (2 * h) * deg ≤ deg') (hrank : deg' ≤ A * p ^ h * deg) :
    False := by
  have hlt : A < p ^ h := hlarge.trans_le (le_self_pow₀ hp hh.ne')
  rw [two_mul, pow_add] at himage
  have hp' : 0 < p := zero_lt_one.trans_le hp
  exact (not_lt_of_ge (himage.trans hrank))
    (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hlt (pow_pos hp' h)) hdeg)

/-- For a positive dimension jump, the inverse image degree controls
the extra powers of the evaluation degree. Here `t` is the normalized
obstruction scale in Section 7, and the cut scale in Section 8. -/
private theorem rank_dimension_jump {deg deg' p A loss k t : ℝ} {h j q : ℕ}
    (hdeg : 0 < deg) (hp : 0 < p) (ht : 0 < t) (htk : t ≤ k)
    (hloss : 0 ≤ loss) (hj : 0 < j)
    (hlarge : A * loss * p ^ (h + q) * t < k)
    (hinv : deg ≤ loss * p ^ q * deg' * t ^ j)
    (hrank : deg' * k ^ j ≤ A * p ^ h * deg) : False := by
  have hscale : A * loss * p ^ (h + q) * t ^ j < k ^ j := by
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    rw [pow_succ' t, pow_succ' k, ← mul_assoc]
    exact (mul_lt_mul_of_pos_right hlarge (pow_pos ht i)).trans_le
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.le htk _) (ht.le.trans htk))
  have hk := ht.trans_le htk
  have hcomp : deg * k ^ j ≤ deg * (A * loss * p ^ (h + q) * t ^ j) := calc
    _ ≤ loss * p ^ q * deg' * t ^ j * k ^ j := mul_le_mul_of_nonneg_right hinv (by positivity)
    _ = loss * p ^ q * t ^ j * (deg' * k ^ j) := by ring
    _ ≤ loss * p ^ q * t ^ j * (A * p ^ h * deg) :=
      mul_le_mul_of_nonneg_left hrank (by positivity)
    _ = deg * (A * loss * p ^ (h + q) * t ^ j) := by rw [pow_add]; ring
  exact (not_lt_of_ge hcomp) (mul_lt_mul_of_pos_left hscale hdeg)

/-- The two cases in (24). When the dimension grows, the degree
loss is allowed to depend on the codimension at either level. -/
private theorem rank_contradiction {deg deg' p A loss k t : ℝ} {r r' s q : ℕ}
    (hdeg : 0 < deg) (hp : 1 ≤ p) (ht : 0 < t) (htk : t ≤ k)
    (hloss : 0 ≤ loss) (hs : s < r) (hrr : r ≤ r')
    (hsmall : A < p) (hlarge : A * loss * p ^ (r - s + q) * t < k)
    (himage : r' = r → p ^ (2 * (r - s)) * deg ≤ deg')
    (hinv : r < r' → deg ≤ loss * p ^ q * deg' * t ^ (r' - r))
    (hrank : deg' * k ^ r' ≤ A * p ^ (r - s) * deg * k ^ r) : False := by
  have hcancel := cancel_rank_degree (ht.trans_le htk) hrr hrank
  rcases hrr.eq_or_lt with heq | hlt
  · rw [heq, Nat.sub_self, pow_zero, mul_one] at hcancel
    exact rank_same_dimension hdeg hp (Nat.sub_pos_of_lt hs) hsmall
      (himage heq.symm) (by simpa only [heq] using hcancel)
  · exact rank_dimension_jump hdeg (zero_lt_one.trans_le hp) ht htk hloss
      (Nat.sub_pos_of_lt hlt) hlarge (hinv hlt) hcancel

/-- Conversion of the initial Bézout bound (20) and the preimage
bound (19) into the loss in the growing-dimension case. -/
private theorem preimage_loss {deg deg' D k₀ t p L : ℝ} {c c' j q : ℕ}
    (hD : 0 ≤ D) (hk : 0 ≤ k₀) (ht : 0 ≤ t) (hL : 0 ≤ L)
    (hc : c = c' + j) (hdeg : deg ≤ D * k₀ ^ c) (hk₀ : k₀ ≤ t * L)
    (hinv : D * t ^ c' ≤ p ^ q * deg') :
    deg ≤ L ^ c * p ^ q * deg' * t ^ j := by
  calc
    _ ≤ D * (t * L) ^ c := hdeg.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hk hk₀ _) hD)
    _ = L ^ c * (D * t ^ c') * t ^ j := by rw [mul_pow, hc, pow_add t]; ring
    _ ≤ L ^ c * (p ^ q * deg') * t ^ j := by gcongr
    _ = _ := by ring

/-- A numerical threshold common to both ranges of the argument.
The single power `B` absorbs the constant `C * F`, while the exponent
`a` represents the remaining logarithmic degree loss. -/
private theorem rank_power_thresholds {B C F p t k : ℝ} {N σ a m d : ℕ}
    (hB : 1 < B) (hC : 0 ≤ C) (hF : 1 ≤ F) (hCF : C * F ≤ B)
    (ht : 0 < t) (hp : B ^ σ ≤ p) (hp' : p ≤ B ^ (2 * σ))
    (hk : t * B ^ d ≤ k) (hσ : N + 2 < σ) (hd : N + 2 + a + 2 * σ * m < d) :
    C * B ^ (N + 1) < p ∧
      C * B ^ (N + 1) * (F * B ^ a) * p ^ m * t < k := by
  have hb := zero_lt_one.trans hB
  have hf := zero_lt_one.trans_le hF
  have hprime : 0 < p := (pow_pos hb _).trans_le hp
  have hc := (le_mul_of_one_le_right hC hF).trans hCF
  constructor
  · calc
      _ ≤ B * B ^ (N + 1) := by gcongr
      _ = B ^ (N + 2) := (pow_succ' B (N + 1)).symm
      _ < B ^ σ := pow_lt_pow_right₀ hB hσ
      _ ≤ p := hp
  · calc
      _ = t * (C * F * B ^ (N + 1) * B ^ a * p ^ m) := by ring
      _ ≤ t * (B * B ^ (N + 1) * B ^ a * (B ^ (2 * σ)) ^ m) := by gcongr
      _ = t * B ^ (N + 2 + a + 2 * σ * m) := by
        rw [pow_add B (N + 2 + a), pow_add B (N + 2) a, pow_mul B (2 * σ), pow_succ' B (N + 1)]
      _ < t * B ^ d := mul_lt_mul_of_pos_left (pow_lt_pow_right₀ hB hd) ht
      _ ≤ k := hk

/-- Section 7.2 uses σ = 5a₋. Even the smaller integer exponent
60(g+1)a₋ is below a₊/3 and suffices to dominate every loss. -/
private theorem image_exponents {g N a c h q : ℕ}
    (ha : N + 5 ≤ a) (hc : c ≤ g) (hh : h ≤ g) (hq : q ≤ g) :
    N + 2 < 5 * a ∧
    N + 2 + a * c + 2 * (5 * a) * (h + 2 * q) < 60 * (g + 1) * a ∧
    3 * (60 * (g + 1) * a) ≤ 200 * (g + 1) * a := by
  have hc' := Nat.mul_le_mul_left a hc
  have hsum := Nat.mul_le_mul_left a (show h + 2 * q ≤ 3 * g by omega)
  exact ⟨by omega, by nlinarith, by nlinarith⟩

/-- Section 8.1 uses β = N + 4 and d = 10(g+1)β. -/
private theorem cut_exponents {g N h q : ℕ} (hh : h ≤ g) (hq : q ≤ g) :
    N + 2 < N + 4 ∧
    N + 2 + 0 + 2 * (N + 4) * (h + 2 * q) < 10 * (g + 1) * (N + 4) := by
  have hsum := Nat.mul_le_mul_left (N + 4) (show h + 2 * q ≤ 3 * g by omega)
  exact ⟨by omega, by nlinarith⟩

/-- Section 7.2. Here `a` is the exponent at the lower of the first two
degrees. The lower bound on `k` only uses the weaker integral exponent
from `image_exponents`. All multiplicative constants in (24) are in `C`. -/
private theorem image_contradiction {B C p D deg deg' t k₀ k : ℝ} {N g u r r' s a : ℕ}
    (hB : 1 < B) (hC : 0 ≤ C) (hconst : C * 2 ^ g ≤ B)
    (hD : 0 < D) (hdeg : 0 < deg) (ht : 0 < t) (hk₀ : 0 ≤ k₀)
    (ha : N + 5 ≤ a) (hs : s < r) (hrr : r ≤ r') (hru : r' ≤ u) (hug : u ≤ g)
    (hp : B ^ (5 * a) ≤ p) (hp' : p ≤ B ^ (2 * (5 * a)))
    (hlo : k₀ ≤ 2 * t * B ^ a) (hk : t * B ^ (60 * (g + 1) * a) ≤ k)
    (hupper : deg ≤ D * k₀ ^ (u - r))
    (himage : r' = r → p ^ (2 * (r - s)) * deg ≤ deg')
    (hinv : r < r' → D * t ^ (u - r') ≤ p ^ (2 * (u - r')) * deg')
    (hrank : deg' * k ^ r' ≤ C * B ^ (N + 1) * p ^ (r - s) * deg * k ^ r) :
    False := by
  have hb := zero_lt_one.trans hB
  have hc : u - r ≤ g := by omega
  have hexp := image_exponents ha hc (show r - s ≤ g by omega) (show u - r' ≤ g by omega)
  have hf : 1 ≤ (2 : ℝ) ^ (u - r) := one_le_pow₀ (by norm_num)
  have hcf : C * 2 ^ (u - r) ≤ B :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hc) hC).trans hconst
  have hgap := rank_power_thresholds hB hC hf hcf ht hp hp' hk hexp.1 hexp.2.1
  have htk : t ≤ k := (le_mul_of_one_le_right ht.le (one_le_pow₀ hB.le)).trans hk
  have hprime : 1 ≤ p := (one_le_pow₀ hB.le).trans hp
  refine rank_contradiction hdeg hprime ht htk (by positivity) hs hrr hgap.1 hgap.2
    himage (fun hlt => ?_) hrank
  have h₀ : k₀ ≤ t * (2 * B ^ a) := hlo.trans_eq (by ring)
  have hdim : u - r = (u - r') + (r' - r) := by omega
  have hv := preimage_loss hD.le hk₀ ht.le (by positivity) hdim hupper h₀ (hinv hlt)
  rwa [mul_pow, ← pow_mul] at hv

/-- Section 8.1. The inverse image only needs to contain one component
through the variety under consideration. No properness of the image
locus is needed, so the case `r' = g` is included. -/
private theorem cut_contradiction {B C p deg deg' M k : ℝ} {N g r r' s : ℕ}
    (hB : 1 < B) (hC : 0 ≤ C) (hconst : C ≤ B) (hdeg : 0 < deg) (hM : 0 < M)
    (hs : s < r) (hrr : r ≤ r') (hrg : r' ≤ g)
    (hp : B ^ (N + 4) ≤ p) (hp' : p ≤ B ^ (2 * (N + 4)))
    (hk : M * B ^ (10 * (g + 1) * (N + 4)) ≤ k)
    (himage : r' = r → p ^ (2 * (r - s)) * deg ≤ deg')
    (hinv : r < r' → deg ≤ p ^ (2 * (g - r')) * deg' * M ^ (r' - r))
    (hrank : deg' * k ^ r' ≤ C * B ^ (N + 1) * p ^ (r - s) * deg * k ^ r) :
    False := by
  have hexp := cut_exponents (N := N) (show r - s ≤ g by omega) (show g - r' ≤ g by omega)
  have hgap := rank_power_thresholds hB hC le_rfl (by simpa using hconst)
    hM hp hp' hk hexp.1 hexp.2
  have htk : M ≤ k := (le_mul_of_one_le_right hM.le (one_le_pow₀ hB.le)).trans hk
  have hprime : 1 ≤ p := (one_le_pow₀ hB.le).trans hp
  simp only [pow_zero, mul_one] at hgap
  refine rank_contradiction (loss := 1) (q := 2 * (g - r')) hdeg hprime hM htk
    zero_le_one hs hrr hgap.1 (by simpa using hgap.2) himage ?_ hrank
  simpa only [one_mul] using hinv

/-- The natural-number exponents used in the finite comparison are the
exact prime exponent and a lower bound on the new degree exponent. -/
private theorem power_parameters (g N i : ℕ) :
    N + 5 ≤ exponentA g N i ∧
    sigma17 g N i = ((5 * exponentA g N i : ℕ) : ℝ) ∧
    ((60 * (g + 1) * exponentA g N i : ℕ) : ℝ) ≤
      (exponentA g N (i + 1) : ℝ) / 3 := by
  have hn : N + 5 ≤ exponentA g N i := Nat.le_mul_of_pos_left _ (by positivity)
  have ha : exponentA g N (i + 1) = 200 * (g + 1) * exponentA g N i := by
    unfold exponentA
    rw [pow_succ' _ (i + 1), mul_assoc]
  refine ⟨hn, ?_, ?_⟩
  · unfold sigma17
    rw [ha]
    push_cast
    field_simp
    ring
  · rw [ha, le_div_iff₀ (by norm_num : (0 : ℝ) < 3)]
    exact_mod_cast (show 60 * (g + 1) * exponentA g N i * 3 ≤
      200 * (g + 1) * exponentA g N i by nlinarith)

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
  let C := max 0 K
  have hC : 0 ≤ C := le_max_left _ _
  have hK : K ≤ C := le_max_right _ _
  refine ⟨max 2 (C * 2 ^ g), ?_⟩
  intro B hB i u r s r' D t k kminus p degW degW' hug hs hrr hru hD ht hk
    hk₀ hw _hw' hp hp' hdeg hlo hupper hrank himage hinv
  have hb : 1 < B := lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) (le_of_max_le_left hB)
  have hb' := zero_lt_one.trans hb
  obtain ⟨ha, hσ, hfrac⟩ := power_parameters g N i
  rw [hσ, Real.rpow_natCast] at hp
  rw [hσ, ← Nat.cast_ofNat (n := 2), ← Nat.cast_mul, Real.rpow_natCast] at hp'
  rw [Real.rpow_natCast] at hlo
  have hlog : B ^ ((N : ℝ) + 1) = B ^ (N + 1) := by
    rw [← Nat.cast_add_one, Real.rpow_natCast]
  rw [hlog] at hrank
  have hp₀ : 0 < p := (pow_pos hb' _).trans_le hp
  have hdegree := (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hb.le hfrac) ht.le).trans hdeg
  rw [Real.rpow_natCast] at hdegree
  apply image_contradiction hb hC (le_of_max_le_right hB) (zero_lt_one.trans_le hD)
    hw ht hk₀ ha hs hrr hru.le hug hp hp' hlo hdegree hupper
    (fun h => (himage h).ge) hinv
  exact hrank.trans (by gcongr)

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
  let C := max 0 K
  have hC : 0 ≤ C := le_max_left _ _
  have hK : K ≤ C := le_max_right _ _
  refine ⟨max 2 C, ?_⟩
  intro B hB r s r' M k p degW degW' degU hs hrr hrg hM hk hw _hw'
    hp hp' hdeg hrank himage hinv
  have hb : 1 < B := lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) (le_of_max_le_left hB)
  have hb' := zero_lt_one.trans hb
  have hp₀ : 0 < p := (pow_pos hb' _).trans_le hp
  apply cut_contradiction (N := N) hb hC (le_of_max_le_right hB) hw hM hs hrr hrg
    hp hp' hdeg (fun h => (himage h).ge)
  · intro h
    obtain ⟨hU, hW⟩ := hinv h
    exact hW.trans ((mul_le_mul_of_nonneg_left hU (pow_pos hM _).le).trans_eq (mul_comm _ _))
  · exact hrank.trans (by gcongr)

end EffectiveBogomolov.Proofs
