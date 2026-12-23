module

public import Bost.KK.Uniqueness.Module

@[expose] public section

noncomputable section
open ContinuousLinearMap

namespace Bost.KK.Associativity

open Bost.Analytic Bost.KK.Uniqueness

theorem amp_iterate {u m K : ℝ} (s : ℕ → ℝ) (hs : ∀ k, 0 ≤ s k) (hu : 0 ≤ u) (hm : 0 ≤ m)
    (hstep : ∀ k, s k ^ 2 ≤ u * s (k + 1)) (hK : ∀ k, s k ≤ K * m ^ 2 ^ k) : s 0 ≤ u * m := by
  rcases hu.eq_or_lt with hu0 | hu'
  · subst hu0
    have h := hstep 0
    rw [zero_mul] at h
    rw [zero_mul]
    nlinarith [hs 0]
  rcases hm.eq_or_lt with hm0 | hm'
  · subst hm0
    have h := hK 0
    simp only [pow_zero, pow_one, mul_zero] at h
    rw [mul_zero]
    exact h
  have claim : ∀ k, u * s 0 ^ 2 ^ k ≤ u ^ 2 ^ k * s k := by
    intro k
    induction k with
    | zero => simp only [pow_zero, pow_one, le_refl]
    | succ k ih =>
      have h1 : (u * s 0 ^ 2 ^ k) ^ 2 ≤ (u ^ 2 ^ k * s k) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg hu (pow_nonneg (hs 0) _)) ih 2
      have h2 : (u ^ 2 ^ k * s k) ^ 2 ≤ u ^ 2 ^ k * u ^ 2 ^ k * (u * s (k + 1)) := by
        calc (u ^ 2 ^ k * s k) ^ 2 = u ^ 2 ^ k * u ^ 2 ^ k * s k ^ 2 := by ring
          _ ≤ u ^ 2 ^ k * u ^ 2 ^ k * (u * s (k + 1)) :=
            mul_le_mul_of_nonneg_left (hstep k) (mul_nonneg (pow_nonneg hu _) (pow_nonneg hu _))
      rw [pow_succ (2 : ℕ) k, pow_mul, pow_mul]
      refine le_of_mul_le_mul_left ?_ hu'
      calc u * (u * (s 0 ^ 2 ^ k) ^ 2) = (u * s 0 ^ 2 ^ k) ^ 2 := by ring
        _ ≤ u ^ 2 ^ k * u ^ 2 ^ k * (u * s (k + 1)) := h1.trans h2
        _ = u * ((u ^ 2 ^ k) ^ 2 * s (k + 1)) := by ring
  by_contra hlt
  push Not at hlt
  have hum : 0 < u * m := mul_pos hu' hm'
  have hρ : 1 < s 0 / (u * m) := (one_lt_div hum).mpr hlt
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (K / u) hρ
  have h1 : (s 0 / (u * m)) ^ n ≤ (s 0 / (u * m)) ^ 2 ^ n :=
    pow_le_pow_right₀ hρ.le n.lt_two_pow_self.le
  have h2 : (s 0 / (u * m)) ^ 2 ^ n ≤ K / u := by
    rw [div_pow, div_le_div_iff₀ (pow_pos hum _) hu', mul_pow]
    have h3 := (claim n).trans (mul_le_mul_of_nonneg_left (hK n) (pow_nonneg hu _))
    have e1 : s 0 ^ 2 ^ n * u = u * s 0 ^ 2 ^ n := mul_comm _ _
    have e2 : K * (u ^ 2 ^ n * m ^ 2 ^ n) = u ^ 2 ^ n * (K * m ^ 2 ^ n) := by ring
    rw [e1, e2]
    exact h3
  exact lt_irrefl _ (hn.trans_le (h1.trans h2))

section Amplification

variable {𝕜 : Type} {G A B C : Type*} [RCLike 𝕜] [Group G]
  [NonUnitalNormedRing A] [StarRing A] [NormedSpace 𝕜 A]
  [NonUnitalNormedRing B] [StarRing B] [CStarRing B] [NormedSpace 𝕜 B] [StarModule 𝕜 B]
  [NonUnitalNormedRing C] [StarRing C] [CStarRing C] [NormedSpace 𝕜 C] [StarModule 𝕜 C]
  {α : IsometricAction 𝕜 G A} {β : IsometricAction 𝕜 G B} {γ : IsometricAction 𝕜 G C}
  {x : KasparovCycle α β} {y : KasparovCycle β γ} {z : KasparovCycle α γ}
  {T : x.E.hilbert.V →L[𝕜] (y.E.hilbert.V →L[𝕜] z.E.hilbert.V)}

variable (T) in
def ampGen (U : x.E.hilbert.V →L[𝕜] x.E.hilbert.V) (p : x.E.hilbert.V × y.E.hilbert.V) :
    z.E.hilbert.V :=
  T (U p.1) p.2

variable (T) in
def ampMap (S : x.E.hilbert.adjointable) : z.E.hilbert.V →L[𝕜] z.E.hilbert.V :=
  (Finsupp.linearCombination 𝕜 (ampGen T S.val)).extendOfNorm
    (Finsupp.linearCombination 𝕜 (ampGen T (ContinuousLinearMap.id 𝕜 x.E.hilbert.V)))

theorem amp_inner_gen
    (hinner : ∀ e e' η η', z.E.hilbert.inner (T e η) (T e' η') =
      y.E.hilbert.inner η (y.representation (x.E.hilbert.inner e e') η'))
    {U U' V V' : x.E.hilbert.V →L[𝕜] x.E.hilbert.V}
    (h : ∀ e e', x.E.hilbert.inner (U e) (U' e') = x.E.hilbert.inner (V e) (V' e'))
    (p q : x.E.hilbert.V × y.E.hilbert.V) :
    z.E.hilbert.inner (ampGen T U p) (ampGen T U' q) =
      z.E.hilbert.inner (ampGen T V p) (ampGen T V' q) := by
  simp only [ampGen]
  rw [hinner, hinner, h]

theorem amp_inner_comb
    (hinner : ∀ e e' η η', z.E.hilbert.inner (T e η) (T e' η') =
      y.E.hilbert.inner η (y.representation (x.E.hilbert.inner e e') η'))
    {U U' V V' : x.E.hilbert.V →L[𝕜] x.E.hilbert.V}
    (h : ∀ e e', x.E.hilbert.inner (U e) (U' e') = x.E.hilbert.inner (V e) (V' e'))
    (a a' : x.E.hilbert.V × y.E.hilbert.V →₀ 𝕜) :
    z.E.hilbert.inner (Finsupp.linearCombination 𝕜 (ampGen T U) a)
        (Finsupp.linearCombination 𝕜 (ampGen T U') a') =
      z.E.hilbert.inner (Finsupp.linearCombination 𝕜 (ampGen T V) a)
        (Finsupp.linearCombination 𝕜 (ampGen T V') a') := by
  have h₀ (i : x.E.hilbert.V × y.E.hilbert.V) (a' : x.E.hilbert.V × y.E.hilbert.V →₀ 𝕜) :
      z.E.hilbert.inner (ampGen T U i) (Finsupp.linearCombination 𝕜 (ampGen T U') a') =
        z.E.hilbert.inner (ampGen T V i) (Finsupp.linearCombination 𝕜 (ampGen T V') a') := by
    induction a' using Finsupp.induction_linear with
    | zero => simp only [map_zero, HilbertModule.inner_zero_right]
    | add a₁ a₂ h₁ h₂ => simp only [map_add, HilbertModule.inner_add, h₁, h₂]
    | single j r =>
      simp only [Finsupp.linearCombination_single, HilbertModule.inner_smul,
        amp_inner_gen hinner h]
  induction a using Finsupp.induction_linear with
  | zero => simp only [map_zero, HilbertModule.inner_zero_left]
  | add a₁ a₂ h₁ h₂ => simp only [map_add, HilbertModule.inner_add_left, h₁, h₂]
  | single i r =>
    simp only [Finsupp.linearCombination_single, HilbertModule.inner_smul_left, h₀]

theorem amp_exists_bound (a : x.E.hilbert.V × y.E.hilbert.V →₀ 𝕜) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ U : x.E.hilbert.V →L[𝕜] x.E.hilbert.V,
      ‖Finsupp.linearCombination 𝕜 (ampGen T U) a‖ ≤ K * ‖U‖ := by
  induction a using Finsupp.induction_linear with
  | zero => exact ⟨0, le_rfl, fun U => by simp only [map_zero, norm_zero, zero_mul, le_refl]⟩
  | add a₁ a₂ h₁ h₂ =>
    obtain ⟨K₁, hK₁0, hK₁⟩ := h₁
    obtain ⟨K₂, hK₂0, hK₂⟩ := h₂
    refine ⟨K₁ + K₂, add_nonneg hK₁0 hK₂0, fun U => ?_⟩
    rw [map_add, add_mul]
    exact (norm_add_le _ _).trans (add_le_add (hK₁ U) (hK₂ U))
  | single p r =>
    refine ⟨‖r‖ * (‖T‖ * ‖p.1‖ * ‖p.2‖), by positivity, fun U => ?_⟩
    have hb : ‖ampGen T U p‖ ≤ ‖T‖ * ‖p.1‖ * ‖p.2‖ * ‖U‖ :=
      calc ‖ampGen T U p‖ ≤ ‖T (U p.1)‖ * ‖p.2‖ := le_opNorm (T (U p.1)) p.2
        _ ≤ ‖T‖ * ‖U p.1‖ * ‖p.2‖ :=
          mul_le_mul_of_nonneg_right (le_opNorm T (U p.1)) (norm_nonneg _)
        _ ≤ ‖T‖ * (‖U‖ * ‖p.1‖) * ‖p.2‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_opNorm U p.1) (norm_nonneg T))
            (norm_nonneg _)
        _ = ‖T‖ * ‖p.1‖ * ‖p.2‖ * ‖U‖ := by ring
    rw [Finsupp.linearCombination_single, norm_smul]
    calc ‖r‖ * ‖ampGen T U p‖ ≤ ‖r‖ * (‖T‖ * ‖p.1‖ * ‖p.2‖ * ‖U‖) :=
        mul_le_mul_of_nonneg_left hb (norm_nonneg r)
      _ = ‖r‖ * (‖T‖ * ‖p.1‖ * ‖p.2‖) * ‖U‖ := by ring

theorem amp_norm_sq
    (hinner : ∀ e e' η η', z.E.hilbert.inner (T e η) (T e' η') =
      y.E.hilbert.inner η (y.representation (x.E.hilbert.inner e e') η'))
    (R : x.E.hilbert.adjointable) (a : x.E.hilbert.V × y.E.hilbert.V →₀ 𝕜) :
    ‖Finsupp.linearCombination 𝕜 (ampGen T R.val) a‖ ^ 2 ≤
      ‖Finsupp.linearCombination 𝕜 (ampGen T (ContinuousLinearMap.id 𝕜 x.E.hilbert.V)) a‖ *
        ‖Finsupp.linearCombination 𝕜 (ampGen T (star R * R).val) a‖ := by
  rw [← z.E.hilbert.inner_norm,
    amp_inner_comb hinner (U := R.val) (U' := R.val) (V := ContinuousLinearMap.id 𝕜 x.E.hilbert.V)
      (V' := (star R * R).val)
      (fun e e' => x.E.hilbert.isAdjoint_star R e (R.val e')) a a]
  exact z.E.hilbert.inner_bound _ _

theorem amp_norm_le
    (hinner : ∀ e e' η η', z.E.hilbert.inner (T e η) (T e' η') =
      y.E.hilbert.inner η (y.representation (x.E.hilbert.inner e e') η'))
    (S : x.E.hilbert.adjointable) (a : x.E.hilbert.V × y.E.hilbert.V →₀ 𝕜) :
    ‖Finsupp.linearCombination 𝕜 (ampGen T S.val) a‖ ≤
      ‖S‖ * ‖Finsupp.linearCombination 𝕜 (ampGen T (ContinuousLinearMap.id 𝕜 x.E.hilbert.V)) a‖ := by
  obtain ⟨K, hK0, hK⟩ := amp_exists_bound (T := T) a
  have hH : star (star S * S) = star S * S := by rw [star_mul, star_star]
  have hit := amp_iterate (K := K)
    (u := ‖Finsupp.linearCombination 𝕜 (ampGen T (ContinuousLinearMap.id 𝕜 x.E.hilbert.V)) a‖)
    (m := ‖star S * S‖)
    (fun k => ‖Finsupp.linearCombination 𝕜 (ampGen T ((star S * S) ^ 2 ^ k).val) a‖)
    (fun n => norm_nonneg (Finsupp.linearCombination 𝕜 (ampGen T ((star S * S) ^ 2 ^ n).val) a)) (norm_nonneg _) (norm_nonneg _)
    (fun k => by
      have h := amp_norm_sq hinner ((star S * S) ^ 2 ^ k) a
      rwa [star_pow, hH, ← pow_add, ← mul_two, ← pow_succ] at h)
    (fun k => by
      refine (hK _).trans (mul_le_mul_of_nonneg_left ?_ hK0)
      exact norm_pow_le' (star S * S) (n := 2 ^ k) (by positivity))
  have h0 : ‖Finsupp.linearCombination 𝕜 (ampGen T (star S * S).val) a‖ ≤
      ‖Finsupp.linearCombination 𝕜 (ampGen T (ContinuousLinearMap.id 𝕜 x.E.hilbert.V)) a‖ *
        ‖star S * S‖ := by
    simpa only [pow_zero, pow_one] using hit
  refine le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (norm_nonneg _) (norm_nonneg _)) ?_
  calc ‖Finsupp.linearCombination 𝕜 (ampGen T S.val) a‖ ^ 2
      ≤ ‖Finsupp.linearCombination 𝕜 (ampGen T (ContinuousLinearMap.id 𝕜 x.E.hilbert.V)) a‖ *
        ‖Finsupp.linearCombination 𝕜 (ampGen T (star S * S).val) a‖ := amp_norm_sq hinner S a
    _ ≤ ‖Finsupp.linearCombination 𝕜 (ampGen T (ContinuousLinearMap.id 𝕜 x.E.hilbert.V)) a‖ *
        (‖Finsupp.linearCombination 𝕜 (ampGen T (ContinuousLinearMap.id 𝕜 x.E.hilbert.V)) a‖ *
          ‖star S * S‖) := mul_le_mul_of_nonneg_left h0 (norm_nonneg _)
    _ = (‖S‖ * ‖Finsupp.linearCombination 𝕜
          (ampGen T (ContinuousLinearMap.id 𝕜 x.E.hilbert.V)) a‖) ^ 2 := by
      rw [CStarRing.norm_star_mul_self]
      ring

theorem ampMap_combination
    (hinner : ∀ e e' η η', z.E.hilbert.inner (T e η) (T e' η') =
      y.E.hilbert.inner η (y.representation (x.E.hilbert.inner e e') η'))
    (hdense : Dense (Submodule.span 𝕜 (Set.range fun p : x.E.hilbert.V × y.E.hilbert.V =>
      T p.1 p.2) : Set z.E.hilbert.V))
    (S : x.E.hilbert.adjointable) (a : x.E.hilbert.V × y.E.hilbert.V →₀ 𝕜) :
    ampMap T S (Finsupp.linearCombination 𝕜 (ampGen T (ContinuousLinearMap.id 𝕜 x.E.hilbert.V)) a) =
      Finsupp.linearCombination 𝕜 (ampGen T S.val) a :=
  LinearMap.extendOfNorm_eq
    (denseRange_combination z.E.hilbert (ampGen T (ContinuousLinearMap.id 𝕜 x.E.hilbert.V)) hdense)
    ⟨‖S‖, amp_norm_le hinner S⟩ a

theorem ampMap_apply
    (hinner : ∀ e e' η η', z.E.hilbert.inner (T e η) (T e' η') =
      y.E.hilbert.inner η (y.representation (x.E.hilbert.inner e e') η'))
    (hdense : Dense (Submodule.span 𝕜 (Set.range fun p : x.E.hilbert.V × y.E.hilbert.V =>
      T p.1 p.2) : Set z.E.hilbert.V))
    (S : x.E.hilbert.adjointable) (e : x.E.hilbert.V) (η : y.E.hilbert.V) :
    ampMap T S (T e η) = T (S.val e) η := by
  have h := ampMap_combination hinner hdense S (Finsupp.single (e, η) 1)
  simpa only [Finsupp.linearCombination_single, one_smul, ampGen,
    ContinuousLinearMap.id_apply] using h

theorem ampMap_isAdjoint
    (hinner : ∀ e e' η η', z.E.hilbert.inner (T e η) (T e' η') =
      y.E.hilbert.inner η (y.representation (x.E.hilbert.inner e e') η'))
    (hdense : Dense (Submodule.span 𝕜 (Set.range fun p : x.E.hilbert.V × y.E.hilbert.V =>
      T p.1 p.2) : Set z.E.hilbert.V))
    (S : x.E.hilbert.adjointable) :
    z.E.hilbert.IsAdjoint (ampMap T S) (ampMap T (star S)) := by
  intro p q
  have hL : Continuous fun r : z.E.hilbert.V × z.E.hilbert.V =>
      z.E.hilbert.inner (ampMap T S r.1) r.2 :=
    z.E.hilbert.continuous_pairing.comp
      (((ampMap T S).continuous.comp continuous_fst).prodMk continuous_snd)
  have hR : Continuous fun r : z.E.hilbert.V × z.E.hilbert.V =>
      z.E.hilbert.inner r.1 (ampMap T (star S) r.2) :=
    z.E.hilbert.continuous_pairing.comp
      (continuous_fst.prodMk ((ampMap T (star S)).continuous.comp continuous_snd))
  exact (denseRange_combination z.E.hilbert (ampGen T (ContinuousLinearMap.id 𝕜 x.E.hilbert.V))
    hdense).induction_on₂ (isClosed_eq hL hR) (fun a b => by
      rw [ampMap_combination hinner hdense, ampMap_combination hinner hdense]
      exact amp_inner_comb hinner (U := S.val) (U' := ContinuousLinearMap.id 𝕜 x.E.hilbert.V)
        (V := ContinuousLinearMap.id 𝕜 x.E.hilbert.V) (V' := (star S).val)
        (fun e e' => x.E.hilbert.isAdjoint_star S e e') a b) p q

variable (hinner : ∀ e e' η η', z.E.hilbert.inner (T e η) (T e' η') =
    y.E.hilbert.inner η (y.representation (x.E.hilbert.inner e e') η'))
  (hdense : Dense (Submodule.span 𝕜 (Set.range fun p : x.E.hilbert.V × y.E.hilbert.V =>
    T p.1 p.2) : Set z.E.hilbert.V))

def ampAdj (S : x.E.hilbert.adjointable) : z.E.hilbert.adjointable :=
  ⟨ampMap T S,ampMap T (star S),ampMap_isAdjoint hinner hdense S⟩

theorem ampAdj_apply (S : x.E.hilbert.adjointable) (e : x.E.hilbert.V) (η : y.E.hilbert.V) :
    (ampAdj hinner hdense S).val (T e η)=T (S.val e) η := ampMap_apply hinner hdense S e η

include hdense in
theorem amp_ext {S R : z.E.hilbert.V →L[𝕜] z.E.hilbert.V}
    (h : ∀ e η, S (T e η)=R (T e η)) : S=R := by
  apply ContinuousLinearMap.ext
  intro w
  have hc : IsClosed {x | S x=R x} := isClosed_eq S.continuous R.continuous
  have hp : (Submodule.span 𝕜 (Set.range fun p : x.E.hilbert.V × y.E.hilbert.V =>
      T p.1 p.2) : Set z.E.hilbert.V) ⊆ {x | S x=R x} := by
    intro u hu
    induction hu using Submodule.span_induction with
    | mem u hu => obtain ⟨⟨e,η⟩,rfl⟩ := hu; exact h e η
    | zero => simp
    | add u v hu hv ihu ihv =>
      change S u=R u at ihu
      change S v=R v at ihv
      change S (u+v)=R (u+v)
      rw [map_add,map_add,ihu,ihv]
    | smul r u hu ihu =>
      change S u=R u at ihu
      change S (r • u)=R (r • u)
      rw [map_smul,map_smul,ihu]
  exact closure_minimal hp hc (hdense w)

def ampHom : x.E.hilbert.adjointable →⋆ₐ[𝕜] z.E.hilbert.adjointable where
  toFun := ampAdj hinner hdense
  map_zero' := by
    apply Subtype.ext
    apply amp_ext hdense
    intro e η
    rw [ampAdj_apply]
    change T (0 : x.E.hilbert.V) η = 0
    rw [map_zero,zero_apply]
  map_one' := by
    apply Subtype.ext
    apply amp_ext hdense
    intro e η
    rw [ampAdj_apply]
    rfl
  map_add' S R := by
    apply Subtype.ext
    apply amp_ext hdense
    intro e η
    rw [ampAdj_apply]
    change T (S.val e+R.val e) η=(ampAdj hinner hdense S).val (T e η)+(ampAdj hinner hdense R).val (T e η)
    rw [map_add,add_apply,ampAdj_apply,ampAdj_apply]
  map_mul' S R := by
    apply Subtype.ext
    apply amp_ext hdense
    intro e η
    rw [ampAdj_apply]
    change T (S.val (R.val e)) η=(ampAdj hinner hdense S).val ((ampAdj hinner hdense R).val (T e η))
    rw [ampAdj_apply,ampAdj_apply]
  commutes' r := by
    apply Subtype.ext
    apply amp_ext hdense
    intro e η
    rw [ampAdj_apply]
    change T (r • e) η = r • T e η
    rw [map_smul,smul_apply]
  map_star' S := by
    apply Subtype.ext
    exact ((z.E.hilbert.isAdjoint_star (ampAdj hinner hdense S)).unique (ampMap_isAdjoint hinner hdense S)).symm

theorem ampHom_apply (S : x.E.hilbert.adjointable) (e : x.E.hilbert.V) (η : y.E.hilbert.V) :
    (ampHom hinner hdense S).val (T e η)=T (S.val e) η := ampAdj_apply hinner hdense S e η

end Amplification

end Bost.KK.Associativity
