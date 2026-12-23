module

public import Bost.Amenable.HigsonKasparovJoinModule
public import Bost.Analytic.HilbertModuleCompact

@[expose] public section

noncomputable section
open Set Filter Topology TopologicalSpace
open scoped unitInterval

namespace Bost.Amenable.HigsonKasparov.Join

open Bost.Analytic Bost.Asymptotic Bost.KK ProperExtension

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {D : Bost.KK.Obj.{u} ℂ G} (E E' : HilbertObj D)

local instance joinOpOrder : PartialOrder D.path.alg.carrier := CStarAlgebra.spectralOrder _
local instance joinOpStarOrder : StarOrderedRing D.path.alg.carrier :=
  CStarAlgebra.spectralOrderedRing _

def scaled (h : C(I, ℝ)) {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] (K : V →L[ℂ] W) (z : C(I, V)) : C(I, W) :=
  ⟨fun r => ((h r : ℝ) : ℂ) • K (z r),
    (Complex.continuous_ofReal.comp h.continuous).smul (K.continuous.comp z.continuous)⟩

theorem norm_scaled_le (h : C(I, ℝ)) {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] (K : V →L[ℂ] W) (z : C(I, V)) :
    ‖scaled h K z‖ ≤ ‖h‖ * ‖K‖ * ‖z‖ := by
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun r => ?_
  change ‖((h r : ℝ) : ℂ) • K (z r)‖ ≤ _
  rw [norm_smul, Complex.norm_real, mul_assoc]
  exact mul_le_mul (h.norm_coe_le_norm r)
    ((K.le_opNorm _).trans (mul_le_mul_of_nonneg_left (z.norm_coe_le_norm r) (norm_nonneg K)))
    (norm_nonneg _) (norm_nonneg _)

def Preserves (h : C(I, ℝ)) (t t' : I) : Prop := t = t' ∨ h t' = 0

variable (F F' : HilbertObj D) (t t' : I) (h : C(I, ℝ)) (ht : Preserves h t t')

include ht in
theorem scaled_vanishes (K : F.module.hilbert.V →L[ℂ] F'.module.hilbert.V)
    (z : vanishing F t) :
    scaled h K (show C(I, F.module.hilbert.V) from z.val) ∈ vanishing F' t' := by
  change ((h t' : ℝ) : ℂ) • K ((show C(I, F.module.hilbert.V) from z.val) t') = 0
  rcases ht with ht | ht
  · have hz : (show C(I, F.module.hilbert.V) from z.val) t = 0 := z.property
    rw [← ht, hz, map_zero, smul_zero]
  · rw [ht, Complex.ofReal_zero, zero_smul]

def lift : (F.module.hilbert.V →L[ℂ] F'.module.hilbert.V) →L[ℂ]
    ((vanishingModule F t).hilbert.V →L[ℂ] (vanishingModule F' t').hilbert.V) :=
  LinearMap.mkContinuous
    { toFun := fun K => LinearMap.mkContinuous
        { toFun := fun z =>
            (⟨scaled h K (show C(I, F.module.hilbert.V) from
              (show vanishing F t from z).val),
              scaled_vanishes F F' t t' h ht K z⟩ : vanishing F' t')
          map_add' := fun x y => Subtype.ext (ContinuousMap.ext fun r => by
            change ((h r : ℝ) : ℂ) • K (_ + _) = ((h r : ℝ) : ℂ) • K _ + ((h r : ℝ) : ℂ) • K _
            rw [map_add, smul_add])
          map_smul' := fun c x => Subtype.ext (ContinuousMap.ext fun r => by
            change ((h r : ℝ) : ℂ) • K (c • _) = c • ((h r : ℝ) : ℂ) • K _
            rw [map_smul, smul_comm]) }
        (‖h‖ * ‖K‖) fun z => norm_scaled_le h K _
      map_add' := fun K L => ContinuousLinearMap.ext fun z =>
        Subtype.ext (ContinuousMap.ext fun r => smul_add (((h r : ℝ) : ℂ)) _ _)
      map_smul' := fun c K => ContinuousLinearMap.ext fun z =>
        Subtype.ext (ContinuousMap.ext fun r => smul_comm (((h r : ℝ) : ℂ)) c _) }
    ‖h‖ fun K => ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg (norm_nonneg _) (norm_nonneg _)) fun z => norm_scaled_le h K _

theorem norm_join_first (x : (vanishingModule E 1).hilbert.V) :
    ‖(((vanishingModule E 1).hilbert.directSumCoordinates (vanishingModule E' 0).hilbert).symm
      (x, 0) : (joinModule E E').hilbert.V)‖ = ‖x‖ := by
  refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp ?_
  refine ((vanishingModule E 1).hilbert.directSum_norm_sq (vanishingModule E' 0).hilbert _).trans ?_
  change ‖(vanishingModule E 1).hilbert.inner x x +
    (vanishingModule E' 0).hilbert.inner 0 0‖ = ‖x‖ ^ 2
  rw [(vanishingModule E' 0).hilbert.inner_zero_left, add_zero,
    (vanishingModule E 1).hilbert.inner_norm]

theorem norm_join_second (x : (vanishingModule E' 0).hilbert.V) :
    ‖(((vanishingModule E 1).hilbert.directSumCoordinates (vanishingModule E' 0).hilbert).symm
      (0, x) : (joinModule E E').hilbert.V)‖ = ‖x‖ := by
  refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp ?_
  refine ((vanishingModule E 1).hilbert.directSum_norm_sq (vanishingModule E' 0).hilbert _).trans ?_
  change ‖(vanishingModule E 1).hilbert.inner 0 0 +
    (vanishingModule E' 0).hilbert.inner x x‖ = ‖x‖ ^ 2
  rw [(vanishingModule E 1).hilbert.inner_zero_left, zero_add,
    (vanishingModule E' 0).hilbert.inner_norm]

def firstProjection : (joinModule E E').hilbert.V →L[ℂ] (vanishingModule E 1).hilbert.V :=
  LinearMap.mkContinuous
    ((LinearMap.fst ℂ (vanishingModule E 1).hilbert.V (vanishingModule E' 0).hilbert.V).comp
      ((vanishingModule E 1).hilbert.directSumCoordinates
        (vanishingModule E' 0).hilbert).toLinearMap) 1 fun f => by
    rw [one_mul]
    exact (vanishingModule E 1).hilbert.norm_directSum_fst_le (vanishingModule E' 0).hilbert f

def secondProjection : (joinModule E E').hilbert.V →L[ℂ] (vanishingModule E' 0).hilbert.V :=
  LinearMap.mkContinuous
    ((LinearMap.snd ℂ (vanishingModule E 1).hilbert.V (vanishingModule E' 0).hilbert.V).comp
      ((vanishingModule E 1).hilbert.directSumCoordinates
        (vanishingModule E' 0).hilbert).toLinearMap) 1 fun f => by
    rw [one_mul]
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp ?_
    refine le_of_le_of_eq ?_ (((vanishingModule E 1).hilbert.directSum_norm_sq
      (vanishingModule E' 0).hilbert f).symm)
    refine ((vanishingModule E' 0).hilbert.inner_norm (f.2)).symm.trans_le ?_
    exact CStarAlgebra.norm_le_norm_of_le_of_nonneg
      (le_add_of_nonneg_left ((vanishingModule E 1).hilbert.inner_self_nonneg _))
      ((vanishingModule E' 0).hilbert.inner_self_nonneg _)

def firstInclusion : (vanishingModule E 1).hilbert.V →L[ℂ] (joinModule E E').hilbert.V :=
  LinearMap.mkContinuous
    (((vanishingModule E 1).hilbert.directSumCoordinates
      (vanishingModule E' 0).hilbert).symm.toLinearMap.comp
        (LinearMap.inl ℂ (vanishingModule E 1).hilbert.V (vanishingModule E' 0).hilbert.V)) 1
    fun x => by
      rw [one_mul]
      exact (norm_join_first E E' x).le

def secondInclusion : (vanishingModule E' 0).hilbert.V →L[ℂ] (joinModule E E').hilbert.V :=
  LinearMap.mkContinuous
    (((vanishingModule E 1).hilbert.directSumCoordinates
      (vanishingModule E' 0).hilbert).symm.toLinearMap.comp
        (LinearMap.inr ℂ (vanishingModule E 1).hilbert.V (vanishingModule E' 0).hilbert.V)) 1
    fun x => by
      rw [one_mul]
      exact (norm_join_second E E' x).le

def block11 (h : C(I, ℝ)) (K : E.module.hilbert.V →L[ℂ] E.module.hilbert.V) :
    (joinModule E E').hilbert.V →L[ℂ] (joinModule E E').hilbert.V :=
  (firstInclusion E E').comp ((lift E E 1 1 h (Or.inl rfl) K).comp (firstProjection E E'))

def block22 (h : C(I, ℝ)) (K : E'.module.hilbert.V →L[ℂ] E'.module.hilbert.V) :
    (joinModule E E').hilbert.V →L[ℂ] (joinModule E E').hilbert.V :=
  (secondInclusion E E').comp ((lift E' E' 0 0 h (Or.inl rfl) K).comp (secondProjection E E'))

def block12 (h : C(I, ℝ)) (h1 : h 1 = 0) (K : E'.module.hilbert.V →L[ℂ] E.module.hilbert.V) :
    (joinModule E E').hilbert.V →L[ℂ] (joinModule E E').hilbert.V :=
  (firstInclusion E E').comp ((lift E' E 0 1 h (Or.inr h1) K).comp (secondProjection E E'))

def block21 (h : C(I, ℝ)) (h0 : h 0 = 0) (K : E.module.hilbert.V →L[ℂ] E'.module.hilbert.V) :
    (joinModule E E').hilbert.V →L[ℂ] (joinModule E E').hilbert.V :=
  (secondInclusion E E').comp ((lift E E' 1 0 h (Or.inr h0) K).comp (firstProjection E E'))

theorem block11_first (h : C(I, ℝ)) (K) (f : (joinModule E E').hilbert.V) :
    joinFirst E E' (block11 E E' h K f) = scaled h K (joinFirst E E' f) := rfl

theorem block11_second (h : C(I, ℝ)) (K) (f : (joinModule E E').hilbert.V) :
    joinSecond E E' (block11 E E' h K f) = 0 := rfl

theorem block22_first (h : C(I, ℝ)) (K) (f : (joinModule E E').hilbert.V) :
    joinFirst E E' (block22 E E' h K f) = 0 := rfl

theorem block22_second (h : C(I, ℝ)) (K) (f : (joinModule E E').hilbert.V) :
    joinSecond E E' (block22 E E' h K f) = scaled h K (joinSecond E E' f) := rfl

theorem block12_first (h : C(I, ℝ)) (h1) (K) (f : (joinModule E E').hilbert.V) :
    joinFirst E E' (block12 E E' h h1 K f) = scaled h K (joinSecond E E' f) := rfl

theorem block12_second (h : C(I, ℝ)) (h1) (K) (f : (joinModule E E').hilbert.V) :
    joinSecond E E' (block12 E E' h h1 K f) = 0 := rfl

theorem block21_first (h : C(I, ℝ)) (h0) (K) (f : (joinModule E E').hilbert.V) :
    joinFirst E E' (block21 E E' h h0 K f) = 0 := rfl

theorem block21_second (h : C(I, ℝ)) (h0) (K) (f : (joinModule E E').hilbert.V) :
    joinSecond E E' (block21 E E' h h0 K f) = scaled h K (joinFirst E E' f) := rfl

theorem continuous_block11 (h : C(I, ℝ)) : Continuous (block11 E E' h) :=
  continuous_const.clm_comp
    ((lift E E 1 1 h (Or.inl rfl)).continuous.clm_comp continuous_const)

theorem continuous_block22 (h : C(I, ℝ)) : Continuous (block22 E E' h) :=
  continuous_const.clm_comp
    ((lift E' E' 0 0 h (Or.inl rfl)).continuous.clm_comp continuous_const)

theorem continuous_block12 (h : C(I, ℝ)) (h1 : h 1 = 0) : Continuous (block12 E E' h h1) :=
  continuous_const.clm_comp
    ((lift E' E 0 1 h (Or.inr h1)).continuous.clm_comp continuous_const)

theorem continuous_block21 (h : C(I, ℝ)) (h0 : h 0 = 0) : Continuous (block21 E E' h h0) :=
  continuous_const.clm_comp
    ((lift E E' 1 0 h (Or.inr h0)).continuous.clm_comp continuous_const)

omit [IsTopologicalGroup G] in
theorem smul_real_star (r : ℝ) (b : D.alg.carrier) : star ((r : ℂ)) • b = (r : ℂ) • b := by
  rw [Complex.star_def, Complex.conj_ofReal]

theorem block11_inner (h : C(I, ℝ)) (K K' : E.module.hilbert.V →L[ℂ] E.module.hilbert.V)
    (hK : ∀ x y, E.module.hilbert.inner (K x) y = E.module.hilbert.inner x (K' y))
    (f g : (joinModule E E').hilbert.V) :
    (joinModule E E').hilbert.inner (block11 E E' h K f) g =
      (joinModule E E').hilbert.inner f (block11 E E' h K' g) := by
  refine ContinuousMap.ext fun r => ?_
  rw [join_inner_apply, join_inner_apply, block11_first, block11_second, block11_first,
    block11_second]
  change E.module.hilbert.inner (((h r : ℝ) : ℂ) • K (joinFirst E E' f r)) (joinFirst E E' g r) +
      E'.module.hilbert.inner 0 (joinSecond E E' g r) =
    E.module.hilbert.inner (joinFirst E E' f r) (((h r : ℝ) : ℂ) • K' (joinFirst E E' g r)) +
      E'.module.hilbert.inner (joinSecond E E' f r) 0
  rw [E.module.hilbert.inner_smul_left, E.module.hilbert.inner_smul, smul_real_star, hK,
    E'.module.hilbert.inner_zero_left, E'.module.hilbert.inner_zero_right]

theorem block22_inner (h : C(I, ℝ)) (K K' : E'.module.hilbert.V →L[ℂ] E'.module.hilbert.V)
    (hK : ∀ x y, E'.module.hilbert.inner (K x) y = E'.module.hilbert.inner x (K' y))
    (f g : (joinModule E E').hilbert.V) :
    (joinModule E E').hilbert.inner (block22 E E' h K f) g =
      (joinModule E E').hilbert.inner f (block22 E E' h K' g) := by
  refine ContinuousMap.ext fun r => ?_
  rw [join_inner_apply, join_inner_apply, block22_first, block22_second, block22_first,
    block22_second]
  change E.module.hilbert.inner 0 (joinFirst E E' g r) +
      E'.module.hilbert.inner (((h r : ℝ) : ℂ) • K (joinSecond E E' f r))
        (joinSecond E E' g r) =
    E.module.hilbert.inner (joinFirst E E' f r) 0 +
      E'.module.hilbert.inner (joinSecond E E' f r)
        (((h r : ℝ) : ℂ) • K' (joinSecond E E' g r))
  rw [E'.module.hilbert.inner_smul_left, E'.module.hilbert.inner_smul, smul_real_star, hK,
    E.module.hilbert.inner_zero_left, E.module.hilbert.inner_zero_right]

theorem block12_inner (h : C(I, ℝ)) (h1 : h 1 = 0) (h0 : h 0 = 0)
    (K : E'.module.hilbert.V →L[ℂ] E.module.hilbert.V)
    (K' : E.module.hilbert.V →L[ℂ] E'.module.hilbert.V)
    (hK : ∀ x y, E.module.hilbert.inner (K x) y = E'.module.hilbert.inner x (K' y))
    (f g : (joinModule E E').hilbert.V) :
    (joinModule E E').hilbert.inner (block12 E E' h h1 K f) g =
      (joinModule E E').hilbert.inner f (block21 E E' h h0 K' g) := by
  refine ContinuousMap.ext fun r => ?_
  rw [join_inner_apply, join_inner_apply, block12_first, block12_second, block21_first,
    block21_second]
  change E.module.hilbert.inner (((h r : ℝ) : ℂ) • K (joinSecond E E' f r)) (joinFirst E E' g r) +
      E'.module.hilbert.inner 0 (joinSecond E E' g r) =
    E.module.hilbert.inner (joinFirst E E' f r) 0 +
      E'.module.hilbert.inner (joinSecond E E' f r) (((h r : ℝ) : ℂ) • K' (joinFirst E E' g r))
  rw [E.module.hilbert.inner_smul_left, E'.module.hilbert.inner_smul, smul_real_star, hK,
    E'.module.hilbert.inner_zero_left, E.module.hilbert.inner_zero_right, add_zero, zero_add]

theorem block_inner_flip (S T : (joinModule E E').hilbert.V →L[ℂ] (joinModule E E').hilbert.V)
    (hST : ∀ f g, (joinModule E E').hilbert.inner (S f) g =
      (joinModule E E').hilbert.inner f (T g)) (f g : (joinModule E E').hilbert.V) :
    (joinModule E E').hilbert.inner (T f) g = (joinModule E E').hilbert.inner f (S g) := by
  rw [← (joinModule E E').hilbert.inner_star, ← hST, (joinModule E E').hilbert.inner_star]

end Bost.Amenable.HigsonKasparov.Join
