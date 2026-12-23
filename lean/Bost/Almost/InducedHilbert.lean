module

public import Bost.Almost.InducedSections
public import Bost.Analytic.HilbertModuleComplete
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

@[expose] public section

noncomputable section
open scoped BoundedContinuousFunction CStarAlgebra
open Set Topology ContinuousLinearMap
open Bost.Analytic

namespace Bost.Lafforgue.Dirac

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (K : Subgroup G) {B : Type*} [NonUnitalCStarAlgebra B] {β : IsometricAction ℂ K B} [β.PreservesStar]
  (E : EquivariantHilbertModule β)

local instance : PartialOrder B := CStarAlgebra.spectralOrder B
local instance : StarOrderedRing B := CStarAlgebra.spectralOrderedRing B

local notation "M" => E.hilbert
local notation "𝓥" => InducedSections K E
local notation "A" => Induced K β

def inducedInner (x y : 𝓥) : A := by
  let f : G →ᵇ B := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun g => (M).inner (x.val g) (y.val g)) ((M).continuous_pairing.comp (x.val.continuous.prodMk y.val.continuous))
    (‖x‖ * ‖y‖) (fun g => ((M).inner_bound _ _).trans (mul_le_mul (inducedSection_norm_apply_le K E x g) (inducedSection_norm_apply_le K E y g) (norm_nonneg _) (norm_nonneg _)))
  refine ⟨f,⟨fun g k => ?_,(inducedSection_vanishes K E y |>.const_mul ‖x‖ (norm_nonneg _) (fun _ => norm_nonneg _)).mono ?_⟩⟩
  · change (M).inner (x.val (g*k)) (y.val (g*k)) = β k⁻¹ ((M).inner (x.val g) (y.val g))
    rw [inducedSection_apply_mul K E,inducedSection_apply_mul K E,E.act_inner]
  · intro g
    change ‖(M).inner (x.val g) (y.val g)‖ ≤ ‖x‖ * ‖y.val g‖
    exact ((M).inner_bound _ _).trans (mul_le_mul_of_nonneg_right (inducedSection_norm_apply_le K E x g) (norm_nonneg _))

omit [IsTopologicalGroup G] in
@[simp] theorem inducedInner_apply (x y : 𝓥) (g : G) : (inducedInner K E x y : G →ᵇ B) g = (M).inner (x.val g) (y.val g) := rfl

def inducedRightFun (b : A) (x : 𝓥) : 𝓥 := by
  let f : G →ᵇ (M).V := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun g => (M).right ((b:G →ᵇ B) g) (x.val g))
    (((M).right.continuous.comp (b:G →ᵇ B).continuous).clm_apply x.val.continuous)
    (‖b‖ * ‖x‖) (fun g => ((M).right_bound _ _).trans (mul_le_mul (b.norm_apply_le g) (inducedSection_norm_apply_le K E x g) (norm_nonneg _) (norm_nonneg _)))
  refine ⟨f,⟨fun g k => ?_,(inducedSection_vanishes K E x |>.const_mul ‖b‖ (norm_nonneg _) (fun _ => norm_nonneg _)).mono ?_⟩⟩
  · change (M).right ((b:G →ᵇ B) (g*k)) (x.val (g*k)) = E.act k⁻¹ ((M).right ((b:G →ᵇ B) g) (x.val g))
    rw [b.apply_mul,inducedSection_apply_mul K E,E.act_right]
  · intro g
    change ‖(M).right ((b:G →ᵇ B) g) (x.val g)‖ ≤ ‖b‖ * ‖x.val g‖
    exact ((M).right_bound _ _).trans (mul_le_mul_of_nonneg_right (b.norm_apply_le g) (norm_nonneg _))

omit [IsTopologicalGroup G] in
@[simp] theorem inducedRightFun_apply (b : A) (x : 𝓥) (g : G) : (inducedRightFun K E b x).val g = (M).right ((b:G →ᵇ B) g) (x.val g) := rfl

omit [IsTopologicalGroup G] in
theorem inducedRightFun_bound (b : A) (x : 𝓥) : ‖inducedRightFun K E b x‖ ≤ ‖b‖ * ‖x‖ :=
  (BoundedContinuousFunction.norm_le (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr fun g =>
    ((M).right_bound _ _).trans (mul_le_mul (b.norm_apply_le g) (inducedSection_norm_apply_le K E x g) (norm_nonneg _) (norm_nonneg _))

def inducedRightCLM (b : A) : 𝓥 →L[ℂ] 𝓥 := LinearMap.mkContinuous
  { toFun := inducedRightFun K E b
    map_add' x y := Subtype.ext (BoundedContinuousFunction.ext fun g => map_add ((M).right ((b:G →ᵇ B) g)) (x.val g) (y.val g))
    map_smul' c x := Subtype.ext (BoundedContinuousFunction.ext fun g => map_smul ((M).right ((b:G →ᵇ B) g)) c (x.val g)) }
  ‖b‖ (inducedRightFun_bound K E b)

def inducedRight : A →L[ℂ] 𝓥 →L[ℂ] 𝓥 := LinearMap.mkContinuous
  { toFun := inducedRightCLM K E
    map_add' b c := ContinuousLinearMap.ext fun x => Subtype.ext (BoundedContinuousFunction.ext fun g => by change (M).right (((b:G →ᵇ B) g)+((c:G →ᵇ B) g)) (x.val g) = _; rw [map_add,add_apply]; rfl)
    map_smul' a b := ContinuousLinearMap.ext fun x => Subtype.ext (BoundedContinuousFunction.ext fun g => by change (M).right (a • ((b:G →ᵇ B) g)) (x.val g) = _; rw [map_smul,smul_apply]; rfl) }
  1 (fun b => by rw [one_mul]; exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (inducedRightFun_bound K E b))

omit [IsTopologicalGroup G] in
@[simp] theorem inducedRight_apply (b : A) (x : 𝓥) (g : G) : (inducedRight K E b x).val g = (M).right ((b:G →ᵇ B) g) (x.val g) := rfl

def inducedEval (g : G) : A →⋆ₙₐ[ℝ] B where
  toFun f := (f:G →ᵇ B) g
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_smul' _ _ := rfl
  map_star' _ := rfl

omit [IsTopologicalGroup G] in
theorem continuous_inducedEval (g : G) : Continuous (inducedEval (K:=K) (β:=β) g) :=
  ((continuous_apply g).comp BoundedContinuousFunction.continuous_coe).comp continuous_subtype_val

omit [IsTopologicalGroup G] in
theorem inducedInner_positive (x : 𝓥) : ∃ b : A, inducedInner K E x x = star b*b := by
  let a := inducedInner K E x x
  have hs : IsSelfAdjoint a := by
    apply Subtype.ext
    ext g
    exact (M).inner_star _ _
  let b := cfcₙ Real.sqrt a
  refine ⟨b,Subtype.ext (BoundedContinuousFunction.ext fun g => ?_)⟩
  have ha : 0 ≤ (a:G →ᵇ B) g := by
    obtain ⟨p,hp⟩ := (M).inner_positive (x.val g)
    change 0 ≤ (M).inner (x.val g) (x.val g)
    rw [hp]
    exact star_mul_self_nonneg p
  have hbg : (b:G →ᵇ B) g = CFC.sqrt ((a:G →ᵇ B) g) := by
    rw [CFC.sqrt_eq_real_sqrt _ ha]
    exact (inducedEval (K:=K) (β:=β) g).map_cfcₙ Real.sqrt a (hf := Real.continuous_sqrt.continuousOn)
      (hf₀ := Real.sqrt_zero) (hφ := continuous_inducedEval K (β := β) g) (ha := hs)
      (hφa := IsSelfAdjoint.of_nonneg ha)
  change (a:G →ᵇ B) g = star ((b:G →ᵇ B) g) * ((b:G →ᵇ B) g)
  rw [hbg,(IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg _)).star_eq,CFC.sqrt_mul_sqrt_self _ ha]

abbrev inducedHilbertModule : HilbertModule ℂ A where
  V := 𝓥
  right := inducedRight K E
  right_mul b c x := Subtype.ext (BoundedContinuousFunction.ext fun g => (M).right_mul ((b:G →ᵇ B) g) ((c:G →ᵇ B) g) (x.val g))
  right_bound := inducedRightFun_bound K E
  inner := inducedInner K E
  inner_add x y z := Subtype.ext (BoundedContinuousFunction.ext fun g => (M).inner_add (x.val g) (y.val g) (z.val g))
  inner_smul c x y := Subtype.ext (BoundedContinuousFunction.ext fun g => (M).inner_smul c (x.val g) (y.val g))
  inner_right x y b := Subtype.ext (BoundedContinuousFunction.ext fun g => (M).inner_right (x.val g) (y.val g) ((b:G →ᵇ B) g))
  inner_star x y := Subtype.ext (BoundedContinuousFunction.ext fun g => (M).inner_star (x.val g) (y.val g))
  inner_positive := inducedInner_positive K E
  inner_norm x := by
    apply le_antisymm
    · exact (BoundedContinuousFunction.norm_le (sq_nonneg ‖x‖)).mpr fun g => by
        change ‖(M).inner (x.val g) (x.val g)‖ ≤ ‖x‖^2
        rw [(M).inner_norm]
        exact pow_le_pow_left₀ (norm_nonneg _) (inducedSection_norm_apply_le K E x g) 2
    · have h : ‖x‖ ≤ Real.sqrt ‖inducedInner K E x x‖ := (BoundedContinuousFunction.norm_le (Real.sqrt_nonneg _)).mpr fun g => by
        change ‖x.val g‖ ≤ Real.sqrt ‖inducedInner K E x x‖
        apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
        rw [Real.sq_sqrt (norm_nonneg _),← (M).inner_norm]
        exact (inducedInner K E x x).norm_apply_le g
      exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq (Real.sq_sqrt (norm_nonneg _))
  inner_bound x y := (BoundedContinuousFunction.norm_le (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr fun g =>
    ((M).inner_bound _ _).trans (mul_le_mul (inducedSection_norm_apply_le K E x g) (inducedSection_norm_apply_le K E y g) (norm_nonneg _) (norm_nonneg _))

end Bost.Lafforgue.Dirac
