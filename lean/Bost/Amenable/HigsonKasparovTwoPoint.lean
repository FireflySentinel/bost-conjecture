module

public import Mathlib.Analysis.CStarAlgebra.Spectrum
public import Mathlib.Algebra.Star.StarProjection
public import Mathlib.Analysis.Normed.Group.Continuity

@[expose] public noncomputable section

namespace Bost.Amenable.HigsonKasparov

open Filter Topology
open scoped CStarAlgebra

variable {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]

theorem starHom_spectralSquare (ι : A →⋆ₐ[ℂ] B) (r : ℝ) (T : A)
    (h : T*T = r^2 • (1 : A)) : ι T * ι T = r^2 • (1 : B) := by
  rw [← map_mul,h,RCLike.real_smul_eq_coe_smul (K:=ℂ)]
  rw [map_smul,map_one]
  exact (RCLike.real_smul_eq_coe_smul (K:=ℂ) (r^2) (1:B)).symm

def pairEval (ι : A →⋆ₐ[ℂ] B) (p : B) (hp : IsStarProjection p)
    (hc : ∀ a, Commute p (ι a)) : A × A →⋆ₐ[ℂ] B where
  toFun a := p * ι a.1 + (1-p) * ι a.2
  map_one' := by simp
  map_zero' := by simp
  map_add' a b := by simp only [Prod.fst_add, Prod.snd_add, map_add, mul_add]; abel
  map_mul' a b := by
    have hpp := hp.isIdempotentElem.eq
    have hqq := hp.one_sub.isIdempotentElem.eq
    have hpq : p * (1-p) = 0 := by rw [mul_sub,mul_one,hpp,sub_self]
    have hqp : (1-p) * p = 0 := by rw [sub_mul,one_mul,hpp,sub_self]
    have hq (a : A) : Commute (1-p) (ι a) := (Commute.one_left _).sub_left (hc a)
    have term (e f : B) (u v : A) (h : Commute f (ι u)) :
        (e * ι u) * (f * ι v) = (e * f) * (ι u * ι v) := by
      rw [← mul_assoc (e * ι u) f,mul_assoc e (ι u) f,h.symm.eq,
        ← mul_assoc e f,mul_assoc (e*f)]
    simp only [Prod.fst_mul,Prod.snd_mul,map_mul,add_mul,mul_add,term _ _ _ _ (hc _),
      term _ _ _ _ (hq _), hpp,hqq,hpq,hqp,zero_mul,zero_add,add_zero]
  commutes' c := by
    change p * ι (algebraMap ℂ A c) + (1-p) * ι (algebraMap ℂ A c) = algebraMap ℂ B c
    rw [← add_mul,add_sub_cancel,one_mul]
    exact ι.commutes c
  map_star' a := by
    change p * ι (star a.1) + (1-p) * ι (star a.2) = star (p * ι a.1 + (1-p) * ι a.2)
    simp only [star_add,star_mul,hp.isSelfAdjoint.star_eq,hp.one_sub.isSelfAdjoint.star_eq,← map_star]
    exact congrArg₂ (· + ·) (hc (star a.1)).eq
      ((Commute.one_left (ι (star a.2))).sub_left (hc (star a.2))).eq

theorem pairEval_apply (ι : A →⋆ₐ[ℂ] B) (p : B) (hp : IsStarProjection p)
    (hc : ∀ a, Commute p (ι a)) (a b : A) :
    pairEval ι p hp hc (a,b) = p * ι a + (1-p) * ι b := rfl

theorem pairEval_diagonal (ι : A →⋆ₐ[ℂ] B) (p : B) (hp : IsStarProjection p)
    (hc : ∀ a, Commute p (ι a)) (a : A) : pairEval ι p hp hc (a,a) = ι a := by
  rw [pairEval_apply,← add_mul,add_sub_cancel,one_mul]

def positiveSpectralPart (r : ℝ) (T : B) : B :=
  (1/2 : ℝ) • (1 + r⁻¹ • T)

theorem isStarProjection_positiveSpectralPart {r : ℝ} (hr : r ≠ 0) {T : B}
    (hT : IsSelfAdjoint T) (hSq : T*T = r^2 • (1 : B)) :
    IsStarProjection (positiveSpectralPart r T) := by
  let U : B := r⁻¹ • T
  have hU : U*U = 1 := by
    dsimp [U]
    rw [smul_mul_smul_comm,hSq,smul_smul]
    have hc : r⁻¹ * r⁻¹ * r^2 = 1 := by field_simp
    rw [hc,one_smul]
  have hUstar : star U = U := by simp [U,star_smul,hT.star_eq]
  rw [isStarProjection_iff']
  constructor
  · change ((1/2 : ℝ) • (1 + U)) * ((1/2 : ℝ) • (1 + U)) = (1/2 : ℝ) • (1+U)
    rw [smul_mul_smul_comm,add_mul,mul_add,mul_add,hU]
    simp only [one_mul,mul_one]
    rw [show (1+U)+(U+1) = (2:ℝ) • (1+U) by rw [two_smul]; abel,smul_smul]
    norm_num
  · change star ((1/2 : ℝ) • (1+U)) = (1/2 : ℝ) • (1+U)
    rw [star_smul,star_add,star_one,hUstar,star_trivial]

theorem positiveSpectralPart_commute {r : ℝ} {T x : B} (h : Commute T x) :
    Commute (positiveSpectralPart r T) x := by
  have hs : Commute (r⁻¹ • T) x := by
    change _ * x = x * _
    rw [smul_mul_assoc,mul_smul_comm,h.eq]
  change _ * x = x * _
  rw [positiveSpectralPart,smul_mul_assoc,mul_smul_comm,((Commute.one_left x).add_left hs).eq]

def spectralPair (ι : A →⋆ₐ[ℂ] B) (r : ℝ) (T : B) (hT : IsSelfAdjoint T)
    (hSq : T*T = r^2 • (1 : B)) (hc : ∀ a, Commute T (ι a)) : A × A →⋆ₐ[ℂ] B :=
  if hr : r = 0 then ι.comp (StarAlgHom.snd ℂ A A)
  else pairEval ι (positiveSpectralPart r T) (isStarProjection_positiveSpectralPart hr hT hSq)
    (fun a => positiveSpectralPart_commute (hc a))

theorem spectralPair_apply (ι : A →⋆ₐ[ℂ] B) (r : ℝ) (T : B) (hT : IsSelfAdjoint T)
    (hSq : T*T = r^2 • (1 : B)) (hc : ∀ a, Commute T (ι a)) (a b : A) :
    spectralPair ι r T hT hSq hc (a,b) =
    if r = 0 then ι b else positiveSpectralPart r T * ι a + (1-positiveSpectralPart r T) * ι b := by
  unfold spectralPair
  split_ifs <;> rfl

theorem spectralPair_norm_le (ι : A →⋆ₐ[ℂ] B) (r : ℝ) (T : B) (hT : IsSelfAdjoint T)
    (hSq : T*T = r^2 • (1 : B)) (hc : ∀ a, Commute T (ι a)) (a b : A) :
    ‖spectralPair ι r T hT hSq hc (a,b)‖ ≤ max ‖a‖ ‖b‖ :=
  NonUnitalStarAlgHom.norm_apply_le (spectralPair ι r T hT hSq hc) (a,b)

theorem spectralPair_diagonal (ι : A →⋆ₐ[ℂ] B) (r : ℝ) (T : B) (hT : IsSelfAdjoint T)
    (hSq : T*T = r^2 • (1 : B)) (hc : ∀ a, Commute T (ι a)) (a : A) :
    spectralPair ι r T hT hSq hc (a,a) = ι a := by
  rw [spectralPair_apply]
  split_ifs
  · rfl
  · rw [← add_mul,add_sub_cancel,one_mul]

theorem spectralPair_sub_norm_le (ι : A →⋆ₐ[ℂ] B) (r : ℝ) (T : B) (hT : IsSelfAdjoint T)
    (hSq : T*T = r^2 • (1 : B)) (hc : ∀ a, Commute T (ι a)) (a b : A) :
    ‖spectralPair ι r T hT hSq hc (a,b) - ι b‖ ≤ ‖a-b‖ := by
  rw [spectralPair_apply]
  split_ifs with hr
  · simpa only [sub_self,norm_zero] using norm_nonneg (a-b)
  · let p := positiveSpectralPart r T
    change ‖p * ι a + (1-p) * ι b - ι b‖ ≤ ‖a-b‖
    rw [show p * ι a + (1-p) * ι b - ι b = p * ι (a-b) by rw [map_sub]; noncomm_ring]
    refine (norm_mul_le _ _).trans ?_
    exact (mul_le_mul ((isStarProjection_positiveSpectralPart hr hT hSq).norm_le p)
      (NonUnitalStarAlgHom.norm_apply_le ι (a-b)) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)

theorem continuous_spectralPair {X : Type*} [TopologicalSpace X] (ι : A →⋆ₐ[ℂ] B)
    (r : X → ℝ) (T : X → B) (hT : ∀ x, IsSelfAdjoint (T x))
    (hSq : ∀ x, T x * T x = (r x)^2 • (1 : B)) (hc : ∀ x a, Commute (T x) (ι a))
    (a b : X → A) (hr : Continuous r) (hTc : Continuous T) (ha : Continuous a)
    (hb : Continuous b) (hab : ∀ x, r x = 0 → a x = b x) :
    Continuous fun x => spectralPair ι (r x) (T x) (hT x) (hSq x) (hc x) (a x,b x) := by
  let F := fun x => spectralPair ι (r x) (T x) (hT x) (hSq x) (hc x) (a x,b x)
  have hι : Continuous ι := map_continuous ι
  change Continuous F
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : r x = 0
  · have hFx : F x = ι (b x) := by simp [F,spectralPair_apply,hx]
    change Tendsto F (𝓝 x) (𝓝 (F x))
    rw [hFx]
    have hdiff : Tendsto (fun y => F y - ι (b y)) (𝓝 x) (𝓝 0) := by
      apply squeeze_zero_norm (fun y => spectralPair_sub_norm_le ι (r y) (T y) (hT y) (hSq y)
        (hc y) (a y) (b y))
      have hh : Tendsto (fun y => ‖a y-b y‖) (𝓝 x) (𝓝 ‖a x-b x‖) :=
        (ha.sub hb).norm.continuousAt
      rwa [hab x hx,sub_self,norm_zero] at hh
    have hb' : Tendsto (fun y => ι (b y)) (𝓝 x) (𝓝 (ι (b x))) := (hι.comp hb).continuousAt
    simpa only [sub_add_cancel,zero_add] using hdiff.add hb'
  have hnear : ∀ᶠ y in 𝓝 x, r y ≠ 0 := hr.continuousAt.eventually_ne hx
  let P := fun y => positiveSpectralPart (r y) (T y)
  have hP : ContinuousAt P x := by
    exact continuousAt_const.smul (continuousAt_const.add ((hr.continuousAt.inv₀ hx).smul hTc.continuousAt))
  have he : F =ᶠ[𝓝 x] fun y => P y * ι (a y) + (1-P y) * ι (b y) := by
    filter_upwards [hnear] with y hy
    simp [F,P,spectralPair_apply,hy]
  have hG : ContinuousAt (fun y => P y * ι (a y) + (1-P y) * ι (b y)) x :=
    (hP.mul (hι.comp ha).continuousAt).add
      ((continuousAt_const (y:=(1:B))).sub hP |>.mul (hι.comp hb).continuousAt)
  exact hG.congr he.symm

end Bost.Amenable.HigsonKasparov
