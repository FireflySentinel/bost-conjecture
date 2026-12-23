module

public import Bost.Amenable.HigsonKasparovCenterDensity
public import Bost.Amenable.HigsonKasparovDeformationSection
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute

@[expose] public noncomputable section

open Set Filter Topology Metric ContinuousLinearMap
open scoped InnerProductSpace ZeroAtInfty

namespace Bost.Amenable.HigsonKasparov

structure OddTransform (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] where
  transform : H →L[ℂ] H
  root : H →L[ℂ] H
  grade : H →L[ℂ] H
  transform_selfAdjoint : IsSelfAdjoint transform
  root_selfAdjoint : IsSelfAdjoint root
  grade_selfAdjoint : IsSelfAdjoint grade
  commute : Commute transform root
  square_identity : transform*transform+root*root=1
  root_injective : Function.Injective root
  grade_square : grade*grade=1
  grade_root : Commute grade root
  grade_transform : grade*transform = -(transform*grade)

def resolventCircle : Set ℂ := {z | z.im=‖z‖^2}

theorem isClosed_resolventCircle : IsClosed resolventCircle :=
  isClosed_eq Complex.continuous_im (continuous_norm.pow 2)

theorem isCompact_resolventDisc : IsCompact (resolventCircle ∩ closedBall (0:ℂ) 1) :=
  (isCompact_closedBall _ _).inter_left isClosed_resolventCircle

theorem inv_of_mem_resolventCircle {z : ℂ} (hz : z ∈ resolventCircle) (h : z ≠ 0) :
    z⁻¹=((z⁻¹.re : ℝ) : ℂ)-Complex.I := by
  have hn : ‖z‖^2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr h)
  have him : z⁻¹.im = -1 := by
    rw [Complex.inv_im,Complex.normSq_eq_norm_sq,show z.im=‖z‖^2 from hz,neg_div,div_self hn]
  apply Complex.ext <;> simp [him]

def scalarTransfer (f : C₀(ℝ,ℂ)) (z : ℂ) : ℂ := if z=0 then 0 else f (z⁻¹).re

theorem scalarTransfer_zero (f : C₀(ℝ,ℂ)) : scalarTransfer f 0=0 := ite_eq_left rfl

theorem continuousOn_scalarTransfer (f : C₀(ℝ,ℂ)) :
    ContinuousOn (scalarTransfer f) resolventCircle := by
  intro z _
  by_cases h : z=0
  · subst z
    apply Metric.continuousWithinAt_iff.mpr
    intro ε hε
    have hf : ∀ᶠ t in cocompact ℝ, dist (f t) 0<ε :=
      Metric.tendsto_nhds.mp (zero_at_infty f) ε hε
    obtain ⟨K,hK,hKf⟩ := hasBasis_cocompact.eventually_iff.mp hf
    obtain ⟨r,hr⟩ := hK.isBounded.subset_closedBall (0:ℝ)
    have hp : 0 < |r| + 2 := by positivity
    refine ⟨(|r| + 2)⁻¹,inv_pos.mpr hp,fun {y} hy hd => ?_⟩
    rw [scalarTransfer_zero]
    by_cases hy0 : y=0
    · rw [hy0,scalarTransfer_zero,dist_self]
      exact hε
    rw [scalarTransfer,ite_eq_right hy0]
    apply hKf
    intro hm
    have h₁ : |y⁻¹.re| ≤ r := by
      simpa only [mem_closedBall,dist_zero_right,Real.norm_eq_abs] using hr hm
    have h₂ : |r| + 2 < ‖y⁻¹‖ := by
      rw [norm_inv]
      rw [dist_zero_right] at hd
      exact (lt_inv_comm₀ (norm_pos_iff.mpr hy0) hp).mp hd
    have h₃ : ‖y⁻¹‖ ≤ |y⁻¹.re| + 1 := by
      nth_rw 1 [inv_of_mem_resolventCircle hy hy0]
      refine (norm_sub_le _ _).trans ?_
      rw [Complex.norm_real,Complex.norm_I,Real.norm_eq_abs]
    linarith [le_abs_self r]
  · have he : (fun y : ℂ => f (y⁻¹).re) =ᶠ[𝓝 z] scalarTransfer f := by
      filter_upwards [isOpen_ne.mem_nhds h] with y hy
      exact (ite_eq_right hy).symm
    exact ((f.continuous.continuousAt.comp
      (Complex.continuous_re.continuousAt.comp (continuousAt_inv₀ h))).congr he).continuousWithinAt

def resolventFunction : C₀(ℝ,ℂ) where
  toFun t := ((t:ℂ)-Complex.I)⁻¹
  continuous_toFun := by
    refine (Complex.continuous_ofReal.sub continuous_const).inv₀ fun t h => ?_
    simpa using congrArg Complex.im h
  zero_at_infty' := by
    apply squeeze_zero_norm' (a:=fun t : ℝ => ‖t‖⁻¹)
    · have h : ∀ᶠ t : ℝ in cocompact ℝ, 0<‖t‖ :=
        tendsto_norm_cocompact_atTop.eventually (eventually_gt_atTop 0)
      filter_upwards [h] with t ht
      rw [norm_inv]
      apply inv_anti₀ ht
      simpa using Complex.abs_re_le_norm ((t:ℂ)-Complex.I)
    · exact tendsto_inv_atTop_zero.comp tendsto_norm_cocompact_atTop

theorem resolventFunction_apply (t : ℝ) : resolventFunction t=((t:ℂ)-Complex.I)⁻¹ := rfl

theorem resolventFunction_ne_zero (t : ℝ) : resolventFunction t ≠ 0 := by
  rw [resolventFunction_apply]
  exact inv_ne_zero fun h => by simpa using congrArg Complex.im h

theorem resolventFunction_injective : Function.Injective resolventFunction := by
  intro s t h
  rw [resolventFunction_apply,resolventFunction_apply,inv_inj] at h
  exact Complex.ofReal_injective (sub_left_inj.mp h)

theorem scalarTransfer_resolventFunction {z : ℂ} (hz : z ∈ resolventCircle) :
    scalarTransfer resolventFunction z=z := by
  by_cases h : z=0
  · rw [h,scalarTransfer_zero]
  · rw [scalarTransfer,ite_eq_right h,resolventFunction_apply,
      ← inv_of_mem_resolventCircle hz h,inv_inv]

namespace OddTransform

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (D : OddTransform H) (x : ℝ)

def shifted : H →L[ℂ] H := D.transform+(x:ℂ) • (D.grade*D.root)

def denominator : H →L[ℂ] H := 1+((x:ℂ) • D.root)*((x:ℂ) • D.root)

def weight : H →L[ℂ] H := Ring.inverse (D.denominator x)

def resolvent : H →L[ℂ] H := (D.shifted x+Complex.I • D.root)*(D.root*D.weight x)

theorem scaled_root_selfAdjoint : IsSelfAdjoint ((x:ℂ) • D.root) :=
  IsSelfAdjoint.smul (show IsSelfAdjoint (x:ℂ) from Complex.conj_ofReal x) D.root_selfAdjoint

theorem isUnit_denominator : IsUnit (D.denominator x) := by
  refine CStarAlgebra.isUnit_of_le 1 (le_add_of_nonneg_right ?_)
  have h := star_mul_self_nonneg ((x:ℂ) • D.root)
  rwa [(D.scaled_root_selfAdjoint x).star_eq] at h

theorem denominator_weight : D.denominator x*D.weight x=1 :=
  Ring.mul_inverse_cancel _ (D.isUnit_denominator x)

theorem weight_denominator : D.weight x*D.denominator x=1 :=
  Ring.inverse_mul_cancel _ (D.isUnit_denominator x)

theorem commute_weight {T : H →L[ℂ] H} (h : Commute T D.root) : Commute T (D.weight x) := by
  have hd : Commute T (D.denominator x) :=
    (Commute.one_right T).add_right ((h.smul_right (x:ℂ)).mul_right (h.smul_right (x:ℂ)))
  obtain ⟨u,hu⟩ := D.isUnit_denominator x
  rw [weight,← hu,Ring.inverse_unit]
  exact (hu ▸ hd : Commute T (u:H →L[ℂ] H)).units_inv_right

theorem weight_selfAdjoint : IsSelfAdjoint (D.weight x) := by
  apply IsSelfAdjoint.ringInverse
  apply (IsSelfAdjoint.one _).add
  have h := IsSelfAdjoint.star_mul_self ((x:ℂ) • D.root)
  rwa [(D.scaled_root_selfAdjoint x).star_eq] at h

theorem grade_root_selfAdjoint : IsSelfAdjoint (D.grade*D.root) :=
  (D.grade_selfAdjoint.commute_iff D.root_selfAdjoint).mp D.grade_root

theorem shifted_selfAdjoint : IsSelfAdjoint (D.shifted x) :=
  D.transform_selfAdjoint.add
    (IsSelfAdjoint.smul (show IsSelfAdjoint (x:ℂ) from Complex.conj_ofReal x) D.grade_root_selfAdjoint)

theorem commute_shifted_root : Commute (D.shifted x) D.root :=
  D.commute.add_left ((D.grade_root.mul_left (Commute.refl _)).smul_left (x:ℂ))

theorem shifted_mul_self : D.shifted x*D.shifted x+D.root*D.root=D.denominator x := by
  have hc : D.grade*D.root*D.transform=D.grade*D.transform*D.root := by
    rw [mul_assoc,← D.commute.eq,← mul_assoc]
  have ha : D.transform*(D.grade*D.root)+D.grade*D.root*D.transform=0 := by
    rw [hc,D.grade_transform,← mul_assoc,neg_mul,add_neg_cancel]
  have hs : D.grade*D.root*(D.grade*D.root)=D.root*D.root := by
    rw [mul_assoc,← mul_assoc D.root,← D.grade_root.eq,mul_assoc D.grade,
      ← mul_assoc D.grade,D.grade_square,one_mul]
  have he : D.shifted x*D.shifted x=D.transform*D.transform+
      (x:ℂ) • (D.transform*(D.grade*D.root)+D.grade*D.root*D.transform)+
      ((x:ℂ)*(x:ℂ)) • (D.root*D.root) := by
    rw [shifted,add_mul,mul_add,mul_add,smul_mul_smul_comm,hs,mul_smul_comm,smul_mul_assoc,
      smul_add]
    abel
  rw [he,ha,smul_zero,add_zero,denominator,smul_mul_smul_comm,← D.square_identity]
  abel

theorem factor_minus_plus :
    (D.shifted x-Complex.I • D.root)*(D.shifted x+Complex.I • D.root)=D.denominator x := by
  have hc : D.shifted x*(Complex.I • D.root)=(Complex.I • D.root)*D.shifted x :=
    ((D.commute_shifted_root x).smul_right Complex.I).eq
  have hs : (Complex.I • D.root)*(Complex.I • D.root) = -(D.root*D.root) := by
    rw [smul_mul_smul_comm,Complex.I_mul_I,neg_one_smul]
  rw [sub_mul,mul_add,mul_add,hc,hs,← D.shifted_mul_self x]
  abel

theorem factor_plus_minus :
    (D.shifted x+Complex.I • D.root)*(D.shifted x-Complex.I • D.root)=D.denominator x := by
  have hc : D.shifted x*(Complex.I • D.root)=(Complex.I • D.root)*D.shifted x :=
    ((D.commute_shifted_root x).smul_right Complex.I).eq
  have h : Commute (D.shifted x-Complex.I • D.root) (D.shifted x+Complex.I • D.root) := by
    have h₀ : Commute (D.shifted x) (Complex.I • D.root) := hc
    exact ((Commute.refl _).add_right h₀).sub_left (h₀.symm.add_right (Commute.refl _))
  rw [← h.eq,D.factor_minus_plus]

theorem commute_minus_rootWeight :
    Commute (D.shifted x-Complex.I • D.root) (D.root*D.weight x) := by
  have hr : Commute (D.shifted x-Complex.I • D.root) D.root :=
    (D.commute_shifted_root x).sub_left ((Commute.refl _).smul_left _)
  exact hr.mul_right (D.commute_weight x hr)

theorem commute_plus_rootWeight :
    Commute (D.shifted x+Complex.I • D.root) (D.root*D.weight x) := by
  have hr : Commute (D.shifted x+Complex.I • D.root) D.root :=
    (D.commute_shifted_root x).add_left ((Commute.refl _).smul_left _)
  exact hr.mul_right (D.commute_weight x hr)

theorem star_resolvent :
    star (D.resolvent x)=(D.shifted x-Complex.I • D.root)*(D.root*D.weight x) := by
  have hp : star (D.root*D.weight x)=D.root*D.weight x := by
    rw [star_mul,D.root_selfAdjoint.star_eq,(D.weight_selfAdjoint x).star_eq,
      (D.commute_weight x (Commute.refl D.root)).eq]
  have ha : star (D.shifted x+Complex.I • D.root)=D.shifted x-Complex.I • D.root := by
    rw [star_add,star_smul,(D.shifted_selfAdjoint x).star_eq,D.root_selfAdjoint.star_eq,
      Complex.star_def,Complex.conj_I,neg_smul,sub_eq_add_neg]
  rw [resolvent,star_mul,hp,ha,(D.commute_minus_rootWeight x).eq]

theorem rootWeight_denominator :
    D.root*D.weight x*D.denominator x=D.root := by
  rw [mul_assoc,D.weight_denominator,mul_one]

theorem denominator_mul_rootWeight :
    D.denominator x*(D.root*D.weight x)=D.root := by
  have h : Commute (D.denominator x) D.root :=
    (Commute.one_left _).add_left (((Commute.refl _).smul_left _).mul_left
      ((Commute.refl _).smul_left _))
  rw [← mul_assoc,h.eq,mul_assoc,D.denominator_weight,mul_one]

theorem star_resolvent_mul :
    star (D.resolvent x)*D.resolvent x=D.root*(D.root*D.weight x) := by
  rw [D.star_resolvent,(D.commute_minus_rootWeight x).eq,resolvent,mul_assoc,
    ← mul_assoc (D.shifted x-Complex.I • D.root),D.factor_minus_plus,
    D.denominator_mul_rootWeight,mul_assoc,← (D.commute_weight x (Commute.refl D.root)).eq]

theorem resolvent_mul_factor (u : H) :
    D.resolvent x ((D.shifted x-Complex.I • D.root) u)=D.root u := by
  have h : D.resolvent x*(D.shifted x-Complex.I • D.root)=D.root := by
    rw [resolvent,(D.commute_plus_rootWeight x).eq,mul_assoc,D.factor_plus_minus,
      D.rootWeight_denominator]
  exact congrArg (fun T : H →L[ℂ] H => T u) h

theorem resolvent_mul_star :
    D.resolvent x*star (D.resolvent x)=D.root*(D.root*D.weight x) := by
  have h : D.resolvent x*(D.shifted x-Complex.I • D.root)=D.root := by
    rw [resolvent,(D.commute_plus_rootWeight x).eq,mul_assoc,D.factor_plus_minus,
      D.rootWeight_denominator]
  rw [D.star_resolvent,← mul_assoc (D.resolvent x),h]

instance resolvent_normal : IsStarNormal (D.resolvent x) :=
  ⟨show star (D.resolvent x)*D.resolvent x=D.resolvent x*star (D.resolvent x) by
    rw [D.star_resolvent_mul,D.resolvent_mul_star]⟩

theorem resolvent_sub_star :
    D.resolvent x-star (D.resolvent x)=(2*Complex.I) • (star (D.resolvent x)*D.resolvent x) := by
  rw [D.star_resolvent_mul,D.star_resolvent,resolvent,← sub_mul,
    show D.shifted x+Complex.I • D.root-(D.shifted x-Complex.I • D.root)=
      (2*Complex.I) • D.root by rw [two_mul,add_smul]; abel,
    smul_mul_assoc]

theorem quasispectrum_resolvent : quasispectrum ℂ (D.resolvent x) ⊆ resolventCircle := by
  rw [quasispectrum_eq_spectrum_union_zero]
  rintro z (hz|hz)
  · let R := D.resolvent x
    have h : cfc (fun w : ℂ => w-star w-(2*Complex.I)*(star w*w)) R=cfc (fun _ : ℂ => (0:ℂ)) R := by
      rw [cfc_const_zero,cfc_sub (fun w : ℂ => w-star w) (fun w : ℂ => (2*Complex.I)*(star w*w)) R,
        cfc_sub (fun w : ℂ => w) (fun w : ℂ => star w) R,
        cfc_const_mul (2*Complex.I) (fun w : ℂ => star w*w) R,
        cfc_mul (fun w : ℂ => star w) (fun w : ℂ => w) R,cfc_star (fun w : ℂ => w) R,
        cfc_id' ℂ R,D.resolvent_sub_star x,sub_self]
    have hq := eqOn_of_cfc_eq_cfc h
    have he := hq hz
    change z-star z-(2*Complex.I)*(star z*z)=0 at he
    rw [Complex.star_def,Complex.sub_conj,← Complex.normSq_eq_conj_mul_self,
      Complex.normSq_eq_norm_sq] at he
    change z.im=‖z‖^2
    have hh := congrArg Complex.im he
    simp only [Complex.sub_im,Complex.mul_im,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      Complex.I_re,Complex.I_im,Complex.re_ofNat,Complex.im_ofNat,Complex.zero_im] at hh
    linarith
  · rw [mem_singleton_iff.mp hz]
    change (0:ℂ).im=‖(0:ℂ)‖^2
    simp

theorem norm_sq_decomposition (v : H) : ‖D.transform v‖^2+‖D.root v‖^2=‖v‖^2 := by
  have h := congrArg (fun T : H →L[ℂ] H => ⟪v,T v⟫_ℂ) D.square_identity
  change ⟪v,D.transform (D.transform v)+D.root (D.root v)⟫_ℂ=⟪v,v⟫_ℂ at h
  have hf (a b : H) : ⟪a,D.transform b⟫_ℂ=⟪D.transform a,b⟫_ℂ :=
    (D.transform_selfAdjoint.isSymmetric a b).symm
  have hs (a b : H) : ⟪a,D.root b⟫_ℂ=⟪D.root a,b⟫_ℂ :=
    (D.root_selfAdjoint.isSymmetric a b).symm
  rw [inner_add_right,hf,hs,inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K,
    inner_self_eq_norm_sq_to_K] at h
  exact_mod_cast h

theorem norm_root_le : ‖D.root‖ ≤ 1 := by
  refine opNorm_le_bound _ zero_le_one fun v => ?_
  rw [one_mul]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  linarith [D.norm_sq_decomposition v,sq_nonneg ‖D.transform v‖]

theorem weight_bounds (v : H) :
    ‖D.weight x v‖ ≤ ‖v‖ ∧ x^2*‖D.root (D.root (D.weight x v))‖ ≤ ‖v‖ := by
  let w := D.weight x v
  let B := (x:ℂ) • D.root
  have hv : w+B (B w)=v := congrArg (fun T : H →L[ℂ] H => T v) (D.denominator_weight x)
  have hi : ⟪w,B (B w)⟫_ℂ=⟪B w,B w⟫_ℂ := ((D.scaled_root_selfAdjoint x).isSymmetric w (B w)).symm
  have h := norm_add_sq (𝕜:=ℂ) w (B (B w))
  rw [hv,hi,inner_self_eq_norm_sq] at h
  have hb : B (B w)=(x:ℂ)^2 • D.root (D.root w) := by
    change (x:ℂ) • D.root ((x:ℂ) • D.root w)=_
    rw [map_smul,smul_smul,pow_two]
  have hn : ‖B (B w)‖=x^2*‖D.root (D.root w)‖ := by
    rw [hb,norm_smul,norm_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  constructor
  · apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change ‖w‖^2 ≤ ‖v‖^2
    nlinarith [sq_nonneg ‖B w‖,sq_nonneg ‖B (B w)‖]
  · change x^2*‖D.root (D.root w)‖ ≤ ‖v‖
    rw [← hn]
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    nlinarith [sq_nonneg ‖B w‖,sq_nonneg ‖w‖]

theorem norm_resolvent_sq : ‖D.resolvent x‖^2=‖D.root*(D.root*D.weight x)‖ := by
  rw [pow_two,← CStarRing.norm_star_mul_self,D.star_resolvent_mul]

theorem norm_resolvent_le_one : ‖D.resolvent x‖ ≤ 1 := by
  apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [D.norm_resolvent_sq,one_pow]
  have hw : ‖D.weight x‖ ≤ 1 := opNorm_le_bound _ zero_le_one fun v => by
    rw [one_mul]
    exact (D.weight_bounds x v).1
  have h (a b : H →L[ℂ] H) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) : ‖a*b‖ ≤ 1 :=
    (norm_mul_le a b).trans ((mul_le_of_le_one_left (norm_nonneg _) ha).trans hb)
  exact h _ _ D.norm_root_le (h _ _ D.norm_root_le hw)

theorem norm_resolvent_le_inv (hx : x ≠ 0) : ‖D.resolvent x‖ ≤ ‖x‖⁻¹ := by
  apply (sq_le_sq₀ (norm_nonneg _) (inv_nonneg.mpr (norm_nonneg _))).mp
  rw [D.norm_resolvent_sq,inv_pow,Real.norm_eq_abs,sq_abs]
  have hx2 : 0<x^2 := by positivity
  refine opNorm_le_bound _ (inv_nonneg.mpr hx2.le) fun v => ?_
  rw [inv_mul_eq_div,le_div_iff₀' hx2]
  exact (D.weight_bounds x v).2

theorem continuous_resolvent : Continuous fun x => D.resolvent x := by
  have hc : Continuous fun x : ℝ => (x:ℂ) := Complex.continuous_ofReal
  have hw : Continuous fun x => D.weight x := by
    have hd : Continuous fun x => D.denominator x :=
      continuous_const.add ((hc.smul continuous_const).mul (hc.smul continuous_const))
    refine continuous_iff_continuousAt.mpr fun x => ?_
    obtain ⟨u,hu⟩ := D.isUnit_denominator x
    have h := NormedRing.inverse_continuousAt u
    rw [hu] at h
    exact h.comp (f:=fun y => D.denominator y) hd.continuousAt
  exact ((continuous_const.add (hc.smul continuous_const)).add continuous_const).mul
    (continuous_const.mul hw)

def fieldAt : C₀(ℝ,ℂ) →⋆ₙₐ[ℂ] (H →L[ℂ] H) where
  toFun f := cfcₙ (scalarTransfer f) (D.resolvent x)
  map_smul' c f := by
    have h : scalarTransfer (c • f)=fun z => c • scalarTransfer f z := by
      funext z
      simp [scalarTransfer]
    change cfcₙ (scalarTransfer (c • f)) (D.resolvent x)=c • cfcₙ (scalarTransfer f) (D.resolvent x)
    rw [h]
    exact cfcₙ_smul c (scalarTransfer f) (D.resolvent x)
      ((continuousOn_scalarTransfer f).mono (D.quasispectrum_resolvent x)) (scalarTransfer_zero f)
  map_zero' := by
    have h : scalarTransfer 0=fun _ => (0:ℂ) := by
      funext z
      simp [scalarTransfer]
    rw [h]
    exact cfcₙ_const_zero ℂ (D.resolvent x)
  map_add' f g := by
    have h : scalarTransfer (f+g)=fun z => scalarTransfer f z+scalarTransfer g z := by
      funext z
      by_cases hz : z=0 <;> simp [scalarTransfer,hz]
    rw [h]
    exact cfcₙ_add (scalarTransfer f) (scalarTransfer g) (D.resolvent x)
      ((continuousOn_scalarTransfer f).mono (D.quasispectrum_resolvent x)) (scalarTransfer_zero f)
      ((continuousOn_scalarTransfer g).mono (D.quasispectrum_resolvent x)) (scalarTransfer_zero g)
  map_mul' f g := by
    have h : scalarTransfer (f*g)=fun z => scalarTransfer f z*scalarTransfer g z := by
      funext z
      by_cases hz : z=0 <;> simp [scalarTransfer,hz]
    rw [h]
    exact cfcₙ_mul (scalarTransfer f) (scalarTransfer g) (D.resolvent x)
      ((continuousOn_scalarTransfer f).mono (D.quasispectrum_resolvent x)) (scalarTransfer_zero f)
      ((continuousOn_scalarTransfer g).mono (D.quasispectrum_resolvent x)) (scalarTransfer_zero g)
  map_star' f := by
    have h : scalarTransfer (star f)=fun z => star (scalarTransfer f z) := by
      funext z
      by_cases hz : z=0 <;> simp [scalarTransfer,hz]
    rw [h]
    exact cfcₙ_star (scalarTransfer f) (D.resolvent x)

theorem fieldAt_apply (f : C₀(ℝ,ℂ)) :
    D.fieldAt x f=cfcₙ (scalarTransfer f) (D.resolvent x) := rfl

theorem fieldAt_resolventFunction : D.fieldAt x resolventFunction=D.resolvent x := by
  rw [fieldAt_apply]
  refine (cfcₙ_congr fun z hz => ?_).trans (cfcₙ_id' ℂ (D.resolvent x))
  exact scalarTransfer_resolventFunction (D.quasispectrum_resolvent x hz)

theorem continuous_fieldAt (f : C₀(ℝ,ℂ)) : Continuous fun x => D.fieldAt x f := by
  refine Continuous.cfcₙ' isCompact_resolventDisc (scalarTransfer f) D.continuous_resolvent
    (fun y z hz => ⟨D.quasispectrum_resolvent y hz,?_⟩)
    ((continuousOn_scalarTransfer f).mono inter_subset_left) (scalarTransfer_zero f)
    (fun y => D.resolvent_normal y)
  rw [mem_closedBall,dist_zero_right]
  exact (quasispectrum.norm_le_norm_of_mem hz).trans (D.norm_resolvent_le_one y)

theorem tendsto_resolvent_cocompact :
    Tendsto (fun x => ‖D.resolvent x‖) (cocompact ℝ) (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (tendsto_inv_atTop_zero.comp (tendsto_norm_cocompact_atTop (E:=ℝ)))
  have h : ∀ᶠ t : ℝ in cocompact ℝ, 0<‖t‖ :=
    tendsto_norm_cocompact_atTop.eventually (eventually_gt_atTop 0)
  filter_upwards [h] with t ht
  exact D.norm_resolvent_le_inv t (norm_pos_iff.mp ht)

theorem tendsto_fieldAt_cocompact (f : C₀(ℝ,ℂ)) :
    Tendsto (fun x => D.fieldAt x f) (cocompact ℝ) (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have h0 : (0:ℂ) ∈ resolventCircle := by
    change (0:ℂ).im=‖(0:ℂ)‖^2
    simp
  obtain ⟨δ,hδ,h⟩ := Metric.continuousWithinAt_iff.mp (continuousOn_scalarTransfer f 0 h0)
    (ε/2) (half_pos hε)
  filter_upwards [D.tendsto_resolvent_cocompact.eventually (eventually_lt_nhds hδ)] with t ht
  rw [dist_zero_right,fieldAt_apply]
  refine (norm_cfcₙ_le fun z hz => ?_).trans_lt (half_lt_self hε)
  have hz' := h (D.quasispectrum_resolvent t hz)
    (show dist z 0<δ by
      rw [dist_zero_right]
      exact (quasispectrum.norm_le_norm_of_mem hz).trans_lt ht)
  rw [scalarTransfer_zero,dist_zero_right] at hz'
  exact hz'.le

def fieldHom : C₀(ℝ,ℂ) →⋆ₙₐ[ℂ] C₀(ℝ,H →L[ℂ] H) where
  toFun f := ⟨⟨fun x => D.fieldAt x f,D.continuous_fieldAt f⟩,D.tendsto_fieldAt_cocompact f⟩
  map_smul' c f := ZeroAtInftyContinuousMap.ext fun x => map_smul (D.fieldAt x) c f
  map_zero' := ZeroAtInftyContinuousMap.ext fun x => map_zero (D.fieldAt x)
  map_add' f g := ZeroAtInftyContinuousMap.ext fun x => map_add (D.fieldAt x) f g
  map_mul' f g := ZeroAtInftyContinuousMap.ext fun x => map_mul (D.fieldAt x) f g
  map_star' f := ZeroAtInftyContinuousMap.ext fun x => map_star (D.fieldAt x) f

theorem fieldHom_apply (f : C₀(ℝ,ℂ)) : D.fieldHom f x=D.fieldAt x f := rfl

theorem compact_fieldHom (h : IsCompactOperator D.root) (f : C₀(ℝ,ℂ)) :
    IsCompactOperator (D.fieldHom f x) := by
  let K : NonUnitalStarSubalgebra ℂ (H →L[ℂ] H) :=
    { carrier := {T | IsCompactOperator T}
      zero_mem' := isCompactOperator_zero
      add_mem' := fun hx hy => hx.add hy
      mul_mem' := fun hx _ => hx.comp_clm _
      smul_mem' := fun c _ hx => hx.smul c
      star_mem' := Deformation.compact_star }
  have : IsClosed (K : Set (H →L[ℂ] H)) := isClosed_setOfPred_isCompactOperator
  have hr : D.resolvent x ∈ K :=
    Bost.Lafforgue.Dirac.isCompactOperator_mul_left _
      (Bost.Lafforgue.Dirac.isCompactOperator_mul_right h (D.weight x))
  exact cfcₙ_mem (s:=K) (scalarTransfer f) hr

def Comparable (D₁ D₂ : OddTransform H) (ε : ℝ) : Prop :=
  D₁.grade=D₂.grade ∧ ∃ U : Set H, Dense U ∧ ∀ u ∈ U, ∃ v : H, D₂.root v=D₁.root u ∧
    ‖D₂.transform v-D₁.transform u‖ ≤ ε*‖D₁.transform u‖

theorem norm_resolvent_sub_le {D₁ D₂ : OddTransform H} {ε : ℝ} (hε : 0 ≤ ε)
    (h : Comparable D₁ D₂ ε) : ‖D₁.resolvent x-D₂.resolvent x‖ ≤ ε := by
  obtain ⟨hg,U,hU,hu⟩ := h
  let M := D₁.shifted x-Complex.I • D₁.root
  have hM : Function.Surjective M := fun w =>
    ⟨(D₁.shifted x+Complex.I • D₁.root) (D₁.weight x w),by
      have h := congrArg (fun T : H →L[ℂ] H => T (D₁.weight x w)) (D₁.factor_minus_plus x)
      exact h.trans (congrArg (fun T : H →L[ℂ] H => T w) (D₁.denominator_weight x))⟩
  have hd : Dense (M '' U) := hM.denseRange.dense_image M.continuous hU
  refine opNorm_le_bound _ hε fun η => ?_
  refine hd.induction (P:=fun η => ‖(D₁.resolvent x-D₂.resolvent x) η‖ ≤ ε*‖η‖) ?_
    (isClosed_le (by fun_prop) (by fun_prop)) η
  rintro _ ⟨u,hum,rfl⟩
  obtain ⟨v,hv,hb⟩ := hu u hum
  let δ := D₂.transform v-D₁.transform u
  have h₂ : (D₂.shifted x-Complex.I • D₂.root) v=M u+δ := by
    change D₂.transform v+(x:ℂ) • D₂.grade (D₂.root v)-Complex.I • D₂.root v=
      D₁.transform u+(x:ℂ) • D₁.grade (D₁.root u)-Complex.I • D₁.root u+
        (D₂.transform v-D₁.transform u)
    rw [hv,hg]
    abel
  have he : D₁.resolvent x (M u)-D₂.resolvent x (M u)=D₂.resolvent x δ := by
    have ha := D₂.resolvent_mul_factor x v
    rw [h₂,map_add,hv,← D₁.resolvent_mul_factor x u] at ha
    change D₂.resolvent x (M u)+D₂.resolvent x δ=D₁.resolvent x (M u) at ha
    rw [← ha,add_sub_cancel_left]
  have hn : ‖D₁.transform u‖ ≤ ‖M u‖ := by
    have hs : star M=D₁.shifted x+Complex.I • D₁.root := by
      rw [star_sub,star_smul,(D₁.shifted_selfAdjoint x).star_eq,D₁.root_selfAdjoint.star_eq,
        Complex.star_def,Complex.conj_I,neg_smul,sub_neg_eq_add]
    have hsq : ‖M u‖^2=‖u‖^2+‖((x:ℂ) • D₁.root) u‖^2 := by
      have hi : ⟪M u,M u⟫_ℂ=⟪u,D₁.denominator x u⟫_ℂ := by
        rw [← adjoint_inner_right,← star_eq_adjoint,hs]
        exact congrArg (fun T : H →L[ℂ] H => ⟪u,T u⟫_ℂ) (D₁.factor_plus_minus x)
      have hj : ⟪u,((x:ℂ) • D₁.root) (((x:ℂ) • D₁.root) u)⟫_ℂ=
          ⟪((x:ℂ) • D₁.root) u,((x:ℂ) • D₁.root) u⟫_ℂ :=
        ((D₁.scaled_root_selfAdjoint x).isSymmetric _ _).symm
      change ⟪M u,M u⟫_ℂ=⟪u,u+((x:ℂ) • D₁.root) (((x:ℂ) • D₁.root) u)⟫_ℂ at hi
      rw [inner_add_right,hj,inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K,
        inner_self_eq_norm_sq_to_K] at hi
      exact_mod_cast hi
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    nlinarith [D₁.norm_sq_decomposition u,sq_nonneg ‖D₁.root u‖,
      sq_nonneg ‖((x:ℂ) • D₁.root) u‖]
  change ‖D₁.resolvent x (M u)-D₂.resolvent x (M u)‖ ≤ ε*‖M u‖
  rw [he]
  calc
    _ ≤ ‖D₂.resolvent x‖*‖δ‖ := le_opNorm _ _
    _ ≤ 1*(ε*‖D₁.transform u‖) := mul_le_mul (D₂.norm_resolvent_le_one x) hb (norm_nonneg _)
      zero_le_one
    _ ≤ ε*‖M u‖ := by
      rw [one_mul]
      exact mul_le_mul_of_nonneg_left hn hε

theorem tendsto_fieldHom_sub {ι : Type*} {l : Filter ι} (D₁ D₂ : ι → OddTransform H)
    (ε : ι → ℝ) (hε : Tendsto ε l (𝓝 0)) (hε₀ : ∀ᶠ i in l, 0 ≤ ε i)
    (h : ∀ᶠ i in l, Comparable (D₁ i) (D₂ i) (ε i)) (f : C₀(ℝ,ℂ)) :
    Tendsto (fun i => ‖(D₁ i).fieldHom f-(D₂ i).fieldHom f‖) l (𝓝 0) := by
  let Δ (i : ι) (g : C₀(ℝ,ℂ)) := (D₁ i).fieldHom g-(D₂ i).fieldHom g
  let A : NonUnitalStarSubalgebra ℂ C₀(ℝ,ℂ) :=
    { carrier := {g | Tendsto (fun i => ‖Δ i g‖) l (𝓝 0)}
      zero_mem' := by
        refine tendsto_const_nhds.congr fun i => ?_
        simp only [Δ,map_zero,sub_self,norm_zero]
      add_mem' := by
        intro a b ha hb
        refine squeeze_zero (fun _ => norm_nonneg _) (fun i => ?_)
          (by simpa only [add_zero] using ha.add hb)
        have he : Δ i (a+b)=Δ i a+Δ i b := by
          simp only [Δ,map_add]
          abel
        rw [he]
        exact norm_add_le _ _
      mul_mem' := by
        intro a b ha hb
        refine squeeze_zero (g:=fun i => ‖a‖*‖Δ i b‖+‖Δ i a‖*‖b‖) (fun _ => norm_nonneg _)
          (fun i => ?_) (by simpa only [mul_zero,zero_mul,add_zero] using
            (hb.const_mul ‖a‖).add (ha.mul_const ‖b‖))
        have he : Δ i (a*b)=(D₁ i).fieldHom a*Δ i b+Δ i a*(D₂ i).fieldHom b := by
          simp only [Δ,map_mul,mul_sub,sub_mul]
          abel
        rw [he]
        refine (norm_add_le _ _).trans (add_le_add ((norm_mul_le _ _).trans ?_)
          ((norm_mul_le _ _).trans ?_))
        · exact mul_le_mul_of_nonneg_right
            (NonUnitalStarAlgHom.norm_apply_le (D₁ i).fieldHom a) (norm_nonneg _)
        · exact mul_le_mul_of_nonneg_left
            (NonUnitalStarAlgHom.norm_apply_le (D₂ i).fieldHom b) (norm_nonneg _)
      smul_mem' := by
        intro c a ha
        have hc := ha.const_mul ‖c‖
        rw [mul_zero] at hc
        refine hc.congr fun i => ?_
        simp only [Δ,map_smul]
        rw [← norm_smul]
        refine congrArg norm (ZeroAtInftyContinuousMap.ext fun t => ?_)
        exact smul_sub c ((D₁ i).fieldHom a t) ((D₂ i).fieldHom a t)
      star_mem' := by
        intro a ha
        refine Tendsto.congr (fun i => ?_) ha
        simp only [Δ,map_star]
        exact (norm_star _).symm.trans (congrArg norm (ZeroAtInftyContinuousMap.ext fun t =>
          star_sub ((D₁ i).fieldHom a t) ((D₂ i).fieldHom a t))) }
  have hclosed : IsClosed (A : Set C₀(ℝ,ℂ)) := by
    refine isClosed_of_closure_subset fun g hg => ?_
    apply Metric.tendsto_nhds.mpr
    intro δ hδ
    obtain ⟨a,ha,hd⟩ := Metric.mem_closure_iff.mp hg (δ/4) (by positivity)
    filter_upwards [Metric.tendsto_nhds.mp ha (δ/2) (half_pos hδ)] with i hi
    rw [dist_zero_right,norm_norm] at hi ⊢
    have he : Δ i g=(D₁ i).fieldHom (g-a)+Δ i a-(D₂ i).fieldHom (g-a) := by
      simp only [Δ,map_sub]
      abel
    have h₁ := NonUnitalStarAlgHom.norm_apply_le (D₁ i).fieldHom (g-a)
    have h₂ := NonUnitalStarAlgHom.norm_apply_le (D₂ i).fieldHom (g-a)
    rw [dist_eq_norm] at hd
    rw [he]
    have h₃ := (norm_sub_le ((D₁ i).fieldHom (g-a)+Δ i a) ((D₂ i).fieldHom (g-a))).trans
      (add_le_add (norm_add_le _ _) le_rfl)
    linarith
  have hr : resolventFunction ∈ A := by
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hε
    filter_upwards [h,hε₀] with i hi hi₀
    change ‖(Δ i resolventFunction).toBCF‖ ≤ ε i
    refine (BoundedContinuousFunction.norm_le hi₀).mpr fun t => ?_
    change ‖(D₁ i).fieldAt t resolventFunction-(D₂ i).fieldAt t resolventFunction‖ ≤ ε i
    rw [fieldAt_resolventFunction,fieldAt_resolventFunction]
    exact norm_resolvent_sub_le t hi₀ hi
  have hd : Dense (A : Set C₀(ℝ,ℂ)) :=
    dense_nonunitalStarSubalgebra A
      (fun s t hst => ⟨resolventFunction,hr,fun he => hst (resolventFunction_injective he)⟩)
      (fun t => ⟨resolventFunction,hr,resolventFunction_ne_zero t⟩)
  exact hclosed.closure_subset (hd f)

def conjugate (e : (H →L[ℂ] H) ≃⋆ₐ[ℂ] (H →L[ℂ] H)) (he : Function.Injective (e D.root)) :
    OddTransform H where
  transform := e D.transform
  root := e D.root
  grade := e D.grade
  transform_selfAdjoint := D.transform_selfAdjoint.map e
  root_selfAdjoint := D.root_selfAdjoint.map e
  grade_selfAdjoint := D.grade_selfAdjoint.map e
  commute := D.commute.map e
  square_identity := by rw [← map_mul,← map_mul,← map_add,D.square_identity,map_one]
  root_injective := he
  grade_square := by rw [← map_mul,D.grade_square,map_one]
  grade_root := D.grade_root.map e
  grade_transform := by rw [← map_mul,D.grade_transform,map_neg,map_mul]

theorem resolvent_conjugate (e : (H →L[ℂ] H) ≃⋆ₐ[ℂ] (H →L[ℂ] H))
    (he : Function.Injective (e D.root)) : (D.conjugate e he).resolvent x=e (D.resolvent x) := by
  have hs : (D.conjugate e he).shifted x=e (D.shifted x) := by
    simp only [shifted,conjugate,map_add,map_smul,map_mul]
  have hd : (D.conjugate e he).denominator x=e (D.denominator x) := by
    simp only [denominator,conjugate,map_add,map_one,map_smul,map_mul]
  have hw : (D.conjugate e he).weight x=e (D.weight x) := by
    have h : e (D.weight x)*(D.conjugate e he).denominator x=1 := by
      rw [hd,← map_mul,D.weight_denominator,map_one]
    have h' := congrArg (fun T => T*(D.conjugate e he).weight x) h
    simp only [mul_assoc,(D.conjugate e he).denominator_weight x,mul_one,one_mul] at h'
    exact h'.symm
  rw [resolvent,resolvent,hs,hw,map_mul,map_add,map_mul,map_smul]
  rfl

theorem fieldAt_conjugate (e : (H →L[ℂ] H) ≃⋆ₐ[ℂ] (H →L[ℂ] H))
    (he : Function.Injective (e D.root)) (f : C₀(ℝ,ℂ)) :
    (D.conjugate e he).fieldAt x f=e (D.fieldAt x f) := by
  have hec : Continuous e := (StarAlgEquiv.isometry e).continuous
  rw [fieldAt_apply,fieldAt_apply,D.resolvent_conjugate]
  exact (NonUnitalStarAlgHomClass.map_cfcₙ (R:=ℂ) (S:=ℂ) e (scalarTransfer f) (D.resolvent x)
    ((continuousOn_scalarTransfer f).mono (D.quasispectrum_resolvent x)) (scalarTransfer_zero f)
    hec (D.resolvent_normal x)
    (by rw [← D.resolvent_conjugate x e he]; exact (D.conjugate e he).resolvent_normal x)).symm

variable (t : ℝ)

def scaleMetric : H →L[ℂ] H := ((t:ℂ) • D.transform)*((t:ℂ) • D.transform)+D.root*D.root

def scaleFactor : H →L[ℂ] H := cfc (fun r : ℝ => (Real.sqrt r)⁻¹) (D.scaleMetric t)

theorem scaled_transform_selfAdjoint : IsSelfAdjoint ((t:ℂ) • D.transform) :=
  IsSelfAdjoint.smul (show IsSelfAdjoint (t:ℂ) from Complex.conj_ofReal t) D.transform_selfAdjoint

theorem scaleMetric_selfAdjoint : IsSelfAdjoint (D.scaleMetric t) := by
  have h (a : H →L[ℂ] H) (ha : IsSelfAdjoint a) : IsSelfAdjoint (a*a) := by
    rw [isSelfAdjoint_iff,star_mul,ha.star_eq]
  exact (h _ (D.scaled_transform_selfAdjoint t)).add (h _ D.root_selfAdjoint)

theorem commute_scaleMetric {T : H →L[ℂ] H} (hF : Commute (D.transform*D.transform) T)
    (hS : Commute D.root T) : Commute (D.scaleMetric t) T := by
  refine Commute.add_left ?_ (hS.mul_left hS)
  rw [smul_mul_smul_comm]
  exact hF.smul_left _

theorem commute_scaleFactor {T : H →L[ℂ] H} (hF : Commute (D.transform*D.transform) T)
    (hS : Commute D.root T) : Commute (D.scaleFactor t) T :=
  Commute.cfc_real (D.commute_scaleMetric t hF hS) _

theorem commute_scaleFactor_transform : Commute (D.scaleFactor t) D.transform :=
  D.commute_scaleFactor t ((Commute.refl _).mul_left (Commute.refl _)) D.commute.symm

theorem commute_scaleFactor_root : Commute (D.scaleFactor t) D.root :=
  D.commute_scaleFactor t (D.commute.mul_left D.commute) (Commute.refl _)

theorem commute_scaleFactor_grade : Commute (D.scaleFactor t) D.grade := by
  refine D.commute_scaleFactor t ?_ D.grade_root.symm
  change D.transform*D.transform*D.grade=D.grade*(D.transform*D.transform)
  rw [← mul_assoc,D.grade_transform,neg_mul,mul_assoc D.transform D.grade,D.grade_transform,
    mul_neg,neg_neg,mul_assoc]

theorem scaleFactor_selfAdjoint : IsSelfAdjoint (D.scaleFactor t) := cfc_predicate _ _

theorem scaleFactor_square (ht : 0<t) :
    D.scaleMetric t*D.scaleFactor t*D.scaleFactor t=1 := by
  let M := D.scaleMetric t
  let m : ℝ := min 1 (t^2)
  have hm : 0<m := lt_min one_pos (pow_pos ht 2)
  have hM : IsSelfAdjoint M := D.scaleMetric_selfAdjoint t
  have hle : algebraMap ℝ (H →L[ℂ] H) m ≤ M := by
    have he : M-algebraMap ℝ (H →L[ℂ] H) m=
        (t^2-m) • (D.transform*D.transform)+(1-m) • (D.root*D.root) := by
      have h₁ : ((t:ℂ) • D.transform)*((t:ℂ) • D.transform)=
          (t^2) • (D.transform*D.transform) := by
        rw [smul_mul_smul_comm,← Complex.ofReal_mul,← pow_two]
        rfl
      rw [Algebra.algebraMap_eq_smul_one,← D.square_identity]
      change ((t:ℂ) • D.transform)*((t:ℂ) • D.transform)+D.root*D.root-_=_
      rw [h₁,smul_add,sub_smul,sub_smul,one_smul]
      abel
    rw [← sub_nonneg,he]
    refine add_nonneg (smul_nonneg (sub_nonneg.mpr (min_le_right _ _)) ?_)
      (smul_nonneg (sub_nonneg.mpr (min_le_left _ _)) ?_)
    · have h := star_mul_self_nonneg D.transform
      rwa [D.transform_selfAdjoint.star_eq] at h
    · have h := star_mul_self_nonneg D.root
      rwa [D.root_selfAdjoint.star_eq] at h
  have hs : ∀ r ∈ spectrum ℝ M, 0<r := fun r hr =>
    hm.trans_le ((algebraMap_le_iff_le_spectrum hM).mp hle r hr)
  have hc : ContinuousOn (fun r : ℝ => (Real.sqrt r)⁻¹) (spectrum ℝ M) :=
    Real.continuous_sqrt.continuousOn.inv₀ fun r hr => (Real.sqrt_pos.mpr (hs r hr)).ne'
  change M*cfc (fun r : ℝ => (Real.sqrt r)⁻¹) M*cfc (fun r : ℝ => (Real.sqrt r)⁻¹) M=1
  nth_rw 1 [← cfc_id' ℝ M]
  rw [← cfc_mul (fun r : ℝ => r) (fun r : ℝ => (Real.sqrt r)⁻¹) M continuousOn_id hc,
    ← cfc_mul (fun r : ℝ => r*(Real.sqrt r)⁻¹) (fun r : ℝ => (Real.sqrt r)⁻¹) M
      (continuousOn_id.mul hc) hc,← cfc_const_one ℝ M]
  refine cfc_congr fun r hr => ?_
  change r*(Real.sqrt r)⁻¹*(Real.sqrt r)⁻¹=1
  rw [mul_assoc,← mul_inv,Real.mul_self_sqrt (hs r hr).le,mul_inv_cancel₀ (hs r hr).ne']

theorem scaleFactor_inverse (ht : 0<t) (u : H) :
    D.scaleFactor t ((D.scaleMetric t*D.scaleFactor t) u)=u ∧
      (D.scaleMetric t*D.scaleFactor t) (D.scaleFactor t u)=u := by
  have h := D.scaleFactor_square t ht
  have hc : Commute (D.scaleFactor t) (D.scaleMetric t) :=
    Commute.cfc_real (Commute.refl (D.scaleMetric t)) _
  refine ⟨congrArg (fun T : H →L[ℂ] H => T u) (show
      D.scaleFactor t*(D.scaleMetric t*D.scaleFactor t)=1 by rw [← mul_assoc,hc.eq,h]),
    congrArg (fun T : H →L[ℂ] H => T u) h⟩

def scale (ht : 0<t) : OddTransform H where
  transform := ((t:ℂ) • D.transform)*D.scaleFactor t
  root := D.root*D.scaleFactor t
  grade := D.grade
  transform_selfAdjoint :=
    ((D.scaled_transform_selfAdjoint t).commute_iff (D.scaleFactor_selfAdjoint t)).mp
      ((D.commute_scaleFactor_transform t).symm.smul_left _)
  root_selfAdjoint := (D.root_selfAdjoint.commute_iff (D.scaleFactor_selfAdjoint t)).mp
    (D.commute_scaleFactor_root t).symm
  grade_selfAdjoint := D.grade_selfAdjoint
  commute := by
    have hF := (D.commute_scaleFactor_transform t).symm.smul_left (t:ℂ)
    have hS : Commute ((t:ℂ) • D.transform) D.root := D.commute.smul_left _
    exact (hS.mul_right hF).mul_left
      ((D.commute_scaleFactor_root t).mul_right (Commute.refl _))
  square_identity := by
    have hF : Commute (D.scaleFactor t) ((t:ℂ) • D.transform) :=
      (D.commute_scaleFactor_transform t).smul_right _
    have h (a : H →L[ℂ] H) (ha : Commute (D.scaleFactor t) a) :
        a*D.scaleFactor t*(a*D.scaleFactor t)=a*a*(D.scaleFactor t*D.scaleFactor t) := by
      rw [mul_assoc,← mul_assoc (D.scaleFactor t),ha.eq,mul_assoc a (D.scaleFactor t),
        ← mul_assoc a a]
    rw [h _ hF,h _ (D.commute_scaleFactor_root t),← add_mul]
    exact (mul_assoc _ _ _).symm.trans (D.scaleFactor_square t ht)
  root_injective := by
    intro a b h
    have he := D.root_injective h
    have h' := congrArg (D.scaleMetric t*D.scaleFactor t) he
    exact (D.scaleFactor_inverse t ht a).2.symm.trans (h'.trans (D.scaleFactor_inverse t ht b).2)
  grade_square := D.grade_square
  grade_root := D.grade_root.mul_right (D.commute_scaleFactor_grade t).symm
  grade_transform := by
    rw [← mul_assoc,mul_smul_comm,D.grade_transform,smul_neg,neg_mul,mul_assoc
      ((t:ℂ) • D.transform),(D.commute_scaleFactor_grade t).eq,← mul_assoc,smul_mul_assoc,
      smul_mul_assoc,smul_mul_assoc]

theorem comparable_scale {D₁ D₂ : OddTransform H} {ε : ℝ} (h : Comparable D₁ D₂ ε) (ht : 0<t) :
    Comparable (D₁.scale t ht) (D₂.scale t ht) ε := by
  obtain ⟨hg,U,hU,hu⟩ := h
  refine ⟨hg,(D₁.scaleMetric t*D₁.scaleFactor t) '' U,?_,?_⟩
  · have hs : Function.Surjective (D₁.scaleMetric t*D₁.scaleFactor t) := fun w =>
      ⟨D₁.scaleFactor t w,(D₁.scaleFactor_inverse t ht w).2⟩
    exact hs.denseRange.dense_image (D₁.scaleMetric t*D₁.scaleFactor t).continuous hU
  · rintro _ ⟨w,hw,rfl⟩
    obtain ⟨v,hv,hb⟩ := hu w hw
    have h₁ := (D₁.scaleFactor_inverse t ht w).1
    have h₂ := (D₂.scaleFactor_inverse t ht v).1
    refine ⟨(D₂.scaleMetric t*D₂.scaleFactor t) v,?_,?_⟩
    · change D₂.root (D₂.scaleFactor t _)=D₁.root (D₁.scaleFactor t _)
      rw [h₁,h₂,hv]
    · change ‖(t:ℂ) • D₂.transform (D₂.scaleFactor t _)-
          (t:ℂ) • D₁.transform (D₁.scaleFactor t _)‖ ≤
        ε*‖(t:ℂ) • D₁.transform (D₁.scaleFactor t _)‖
      rw [h₁,h₂,← smul_sub,norm_smul,norm_smul,mul_left_comm]
      exact mul_le_mul_of_nonneg_left hb (norm_nonneg _)

theorem eventually_fieldHom_scale_sub {ι : Type*} {l : Filter ι} (D₁ D₂ : ι → OddTransform H)
    (ε : ι → ℝ) (hε : Tendsto ε l (𝓝 0)) (hε₀ : ∀ᶠ i in l, 0 ≤ ε i)
    (h : ∀ᶠ i in l, Comparable (D₁ i) (D₂ i) (ε i)) (f : C₀(ℝ,ℂ)) {δ : ℝ} (hδ : 0<δ) :
    ∀ᶠ i in l, ∀ t (ht : 0<t),
      ‖((D₁ i).scale t ht).fieldHom f-((D₂ i).scale t ht).fieldHom f‖<δ := by
  have hm := tendsto_fieldHom_sub (l:=l ×ˢ (⊤ : Filter {t : ℝ // 0<t}))
    (fun p => (D₁ p.1).scale p.2.val p.2.property) (fun p => (D₂ p.1).scale p.2.val p.2.property)
    (fun p => ε p.1) (hε.comp tendsto_fst) (tendsto_fst.eventually hε₀)
    (by
      filter_upwards [(tendsto_fst (f:=l) (g:=(⊤ : Filter {t : ℝ // 0<t}))).eventually h]
        with p hp
      exact comparable_scale p.2.val hp p.2.property) f
  exact mem_of_superset (mem_prod_top.mp (hm.eventually (eventually_lt_nhds hδ)))
    fun i hi t ht => hi ⟨t,ht⟩

end OddTransform

end Bost.Amenable.HigsonKasparov
