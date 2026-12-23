module

public import Bost.KK.External.LinkingEmbedding
public import Bost.KK.External.SubmoduleHilbert

@[expose] public section

noncomputable section
open Bost.Analytic OAI.WeakPureInfiniteness TopologicalSpace ContinuousLinearMap

namespace Bost.KK.External.TensorModel

universe u


theorem elementary_mul {A D : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra D]
    (a b : A) (c d : D) : minimalElementary a c * minimalElementary b d = minimalElementary (a*b) (c*d) :=
  Subtype.ext (spatialElementary_mul a b c d).symm

theorem elementary_star {A D : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra D]
    (a : A) (d : D) : star (minimalElementary a d) = minimalElementary (star a) (star d) :=
  Subtype.ext (spatialElementary_star a d).symm

theorem closure_span_map_mem {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] {σ : ℂ →+* ℂ} (f : X →ₛₗ[σ] Y) (hf : Continuous f)
    {T : Set X} (S : Submodule ℂ Y) (hS : IsClosed (S : Set Y))
    (h : ∀ x ∈ T, f x ∈ S) {x : X} (hx : x ∈ closure (Submodule.span ℂ T : Set X)) : f x ∈ S := by
  let W := S.comap f
  have hW : IsClosed (W : Set X) := hS.preimage hf
  have hspan : Submodule.span ℂ T ≤ W := Submodule.span_le.mpr h
  exact closure_minimal hspan hW hx

theorem closed_mul_mem {C₀ R₀ : Type*} [NonUnitalCStarAlgebra C₀] [NonUnitalCStarAlgebra R₀]
    (F : C₀ →L[ℂ] R₀) (S : Submodule ℂ R₀) (hS : IsClosed (S : Set R₀))
    (P₀ : Set R₀) (Q₀ : Set C₀) (hQ : Dense (Submodule.span ℂ Q₀ : Set C₀))
    (he : ∀ v ∈ P₀, ∀ c ∈ Q₀, v * F c ∈ S) (x : R₀)
    (hx : x ∈ closure (Submodule.span ℂ P₀ : Set R₀)) (c : C₀) : x * F c ∈ S := by
  have h v (hv : v ∈ P₀) : v * F c ∈ S := by
    let T := (ContinuousLinearMap.mul ℂ R₀ v).comp F
    exact closure_span_map_mem T.toLinearMap T.continuous S hS (he v hv) (hQ c)
  let T := (ContinuousLinearMap.mul ℂ R₀).flip (F c)
  exact closure_span_map_mem T.toLinearMap T.continuous S hS h hx

theorem closed_pair_mem {R₀ : Type*} [NonUnitalCStarAlgebra R₀] (S : Submodule ℂ R₀) (hS : IsClosed (S : Set R₀))
    (P₀ : Set R₀) (he : ∀ v ∈ P₀, ∀ w ∈ P₀, star v * w ∈ S) (x y : R₀)
    (hx : x ∈ closure (Submodule.span ℂ P₀ : Set R₀)) (hy : y ∈ closure (Submodule.span ℂ P₀ : Set R₀)) :
    star x * y ∈ S := by
  have h v (hv : v ∈ P₀) : star v * y ∈ S := by
    let F := ContinuousLinearMap.mul ℂ R₀ (star v)
    exact closure_span_map_mem F.toLinearMap F.continuous S hS (he v hv) hy
  let F : R₀ →ₗ⋆[ℂ] R₀ :=
    { toFun := fun z => star z * y
      map_add' a b := by rw [star_add,add_mul]
      map_smul' r a := by rw [star_smul,smul_mul_assoc,starRingEnd_apply] }
  exact closure_span_map_mem F (continuous_star.mul continuous_const) S hS h hx

variable {B N L₀ : Type u} [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra N] [NonUnitalCStarAlgebra L₀]

structure ModuleEmbedding (M : HilbertModule.{0,u,u} ℂ B) where
  vec : M.V →ₗᵢ[ℂ] L₀
  coeff : B →⋆ₙₐ[ℂ] L₀
  vec_right (x : M.V) (b : B) : vec x * coeff b = vec (M.right b x)
  vec_inner (x y : M.V) : star (vec x) * vec y = coeff (M.inner x y)
  norm_tensorCoeff (z : MinimalTensor B N) : ‖minimalMapBoth coeff (NonUnitalStarAlgHom.id ℂ N) z‖ = ‖z‖

variable {M : HilbertModule.{0,u,u} ℂ B} (e : ModuleEmbedding (N := N) (L₀ := L₀) M)

local notation "C" => MinimalTensor B N
local notation "Ambient" => MinimalTensor L₀ N

def tensorCoeff : C →⋆ₙₐ[ℂ] Ambient := minimalMapBoth e.coeff (NonUnitalStarAlgHom.id ℂ N)

abbrev generators := Set.range fun p : M.V × N => minimalElementary (e.vec p.1) p.2

abbrev vectors : Submodule ℂ Ambient := (Submodule.span ℂ (generators e)).topologicalClosure

local notation "W" => (vectors e)

instance : CompleteSpace W := (isClosed_closure : IsClosed (W : Set Ambient)).completeSpace_coe

def tmul (x : M.V) (n : N) : W :=
  ⟨minimalElementary (e.vec x) n,(Submodule.le_topologicalClosure _) (Submodule.subset_span ⟨(x,n),rfl⟩)⟩

@[simp] theorem tmul_val (x : M.V) (n : N) : (tmul e x n).val = minimalElementary (e.vec x) n := rfl

def coeffLin : C →ₗ[ℂ] Ambient := (tensorCoeff e : C →ₗ[ℂ] Ambient)

abbrev coeffRange := LinearMap.range (coeffLin e)

theorem coeffRange_closed : IsClosed (coeffRange e : Set Ambient) := nonUnitalStarHom_isClosed_range (tensorCoeff e)

theorem coeff_injective : Function.Injective (tensorCoeff e) :=
  (⟨coeffLin e,e.norm_tensorCoeff⟩ : C →ₗᵢ[ℂ] Ambient).injective

def coeffCLM : C →L[ℂ] Ambient where
  toLinearMap := coeffLin e
  cont := nonUnitalStarHom_continuous (tensorCoeff e)

theorem right_mem (x : W) (c : C) : x.val * tensorCoeff e c ∈ W := by
  have he : ∀ v ∈ generators e, ∀ a ∈ Set.range (fun p : B × N => minimalElementary p.1 p.2), v * coeffCLM e a ∈ W := by
    rintro _ ⟨⟨v,n⟩,rfl⟩ _ ⟨⟨b,d⟩,rfl⟩
    change (tmul e v n).val * tensorCoeff e (minimalElementary b d) ∈ W
    rw [tmul_val,tensorCoeff,minimalMapBoth_elementary,elementary_mul,e.vec_right]
    exact (tmul e (M.right b v) (n*d)).property
  have h := closed_mul_mem (coeffCLM e) W isClosed_closure (generators e)
    (Set.range fun p : B × N => minimalElementary p.1 p.2) dense_minimalElementary he x.val x.property c
  exact h

theorem pair_mem (x y : W) : star x.val * y.val ∈ coeffRange e := by
  have he : ∀ v ∈ generators e, ∀ w ∈ generators e, star v * w ∈ coeffRange e := by
    rintro _ ⟨⟨v,n⟩,rfl⟩ _ ⟨⟨w,m⟩,rfl⟩
    change star (tmul e v n).val * (tmul e w m).val ∈ coeffRange e
    rw [tmul_val,tmul_val,elementary_star,elementary_mul,e.vec_inner]
    exact ⟨minimalElementary (M.inner v w) (star n*m),by change tensorCoeff e (minimalElementary _ _) = _; rw [tensorCoeff,minimalMapBoth_elementary]; rfl⟩
  have h := closed_pair_mem (coeffRange e) (coeffRange_closed e)
    (generators e) he x.val y.val x.property y.property
  exact h

def moduleData : ClosedTensorSubmodule C Ambient where
  vectors := W
  closed := isClosed_closure
  coeff := tensorCoeff e
  norm_coeff := e.norm_tensorCoeff
  right_mem := right_mem e
  pair_mem := pair_mem e

abbrev pair (x y : W) : C := (moduleData e).pair x y

@[simp] theorem tensorCoeff_pair (x y : W) : tensorCoeff e (pair e x y) = star x.val * y.val :=
  (moduleData e).coeff_pair x y

abbrev right : C →L[ℂ] W →L[ℂ] W := (moduleData e).right

@[simp] theorem right_val (x : W) (c : C) : (right e c x).val = x.val * tensorCoeff e c := rfl

def hilb : HilbertModule ℂ C := (moduleData e).hilb

theorem inner_tmul (v w : M.V) (n m : N) :
    (hilb e).inner (tmul e v n) (tmul e w m) = minimalElementary (M.inner v w) (star n*m) := by
  apply coeff_injective e
  change tensorCoeff e (pair e _ _) = _
  rw [tensorCoeff_pair,tmul_val,tmul_val,elementary_star,elementary_mul,e.vec_inner,tensorCoeff,minimalMapBoth_elementary]
  rfl

theorem right_tmul (v : M.V) (n d : N) (b : B) :
    (hilb e).right (minimalElementary b d) (tmul e v n) = tmul e (M.right b v) (n*d) := by
  apply Subtype.ext
  change (right e (minimalElementary b d) (tmul e v n)).val = _
  rw [right_val,tmul_val,tmul_val,tensorCoeff,minimalMapBoth_elementary,elementary_mul,e.vec_right]
  rfl

def tmulLinear : M.V →ₗ[ℂ] N →ₗ[ℂ] W :=
  LinearMap.mk₂ ℂ (tmul e)
    (fun v w n => Subtype.ext (Subtype.ext (by
      change spatialElementary (e.vec (v+w)) n = _
      rw [map_add,spatialElementary_add_left]; rfl)))
    (fun r v n => Subtype.ext (Subtype.ext (by
      change spatialElementary (e.vec (r • v)) n = _
      rw [map_smul,spatialElementary_smul_left]; rfl)))
    (fun v n m => Subtype.ext (Subtype.ext (spatialElementary_add_right _ _ _)))
    (fun r v n => Subtype.ext (Subtype.ext (spatialElementary_smul_right _ _ _)))

def tmulCLM : M.V →L[ℂ] N →L[ℂ] W := (tmulLinear e).mkContinuous₂ 1 fun v n => by
  change ‖spatialElementary (e.vec v) n‖ ≤ 1 * ‖v‖ * ‖n‖
  rw [one_mul,← (e.vec).norm_map v]
  exact norm_spatialElementary_le _ _

@[simp] theorem tmulCLM_apply (v : M.V) (n : N) : tmulCLM e v n = tmul e v n := rfl

theorem dense_tmul_span : Dense (Submodule.span ℂ (Set.range fun p : M.V × N => tmul e p.1 p.2) : Set W) := by
  intro x
  rw [closure_subtype]
  have hpre : (Subtype.val : W → Ambient) '' (Submodule.span ℂ (Set.range fun p : M.V × N => tmul e p.1 p.2) : Set W) =
      (Submodule.span ℂ (generators e) : Set Ambient) := by
    change ((Submodule.span ℂ _).map (W).subtype : Set Ambient) = _
    rw [Submodule.map_span]
    congr 1
    rw [← Set.range_comp]
    rfl
  rw [hpre]
  exact x.property

theorem separable_vectors [SeparableSpace M.V] [SeparableSpace N] : SeparableSpace W := by
  have hr : IsSeparable (Set.range fun p : M.V × N => tmul e p.1 p.2) := isSeparable_range ((tmulCLM e).continuous₂)
  have hs := (TopologicalSpace.IsSeparable.span (R := ℂ) hr).closure
  rw [(dense_tmul_span e).closure_eq] at hs
  exact isSeparable_univ_iff.mp hs

theorem ext_tmul {W' : Type*} [NormedAddCommGroup W'] [NormedSpace ℂ W']
    {F G : (hilb e).V →L[ℂ] W'} (h : ∀ v n, F (tmul e v n) = G (tmul e v n)) : F = G := by
  let F' : W →L[ℂ] W' := F
  let G' : W →L[ℂ] W' := G
  let T := F' - G'
  have hspan : Submodule.span ℂ (Set.range fun p : M.V × N => tmul e p.1 p.2) ≤ T.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨v,n⟩,rfl⟩
    exact sub_eq_zero.mpr (h v n)
  apply ContinuousLinearMap.ext
  intro x
  exact sub_eq_zero.mp (closure_minimal hspan T.isClosed_ker (dense_tmul_span e x))

end Bost.KK.External.TensorModel
