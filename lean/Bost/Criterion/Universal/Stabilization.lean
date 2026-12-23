module

public import Bost.Criterion.Universal.StabilizationModule
public import Bost.Criterion.Universal.CornerData

@[expose] public noncomputable section

open scoped InnerProductSpace
open TensorProduct ContinuousLinearMap TopologicalSpace CategoryTheory

namespace Bost.Criterion

open KK Analytic Statement

universe u v

namespace Universal

set_option backward.isDefEq.respectTransparency false

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  (V : GHilbertSpace 𝕜 G) (X : Obj.{u} 𝕜 G)

local notation "B" => X.alg.carrier
local notation "P" => pre (𝕜 := 𝕜) B V.H
local notation "M" => hilb (𝕜 := 𝕜) B V.H

def create : B →L[𝕜] (M).V := tmul (𝕜 := 𝕜) B V.H V.unit

theorem norm_create (b : B) : ‖create V X b‖ = ‖b‖ := by
  rw [create,norm_tmul,V.norm_unit,one_mul]

def annihilateLin : (P).X →ₗ[𝕜] B :=
  TensorProduct.lift ((LinearMap.lsmul 𝕜 B).comp (innerSL 𝕜 V.unit).toLinearMap)

theorem annihilateLin_tmul (v : V.H) (b : B) :
    annihilateLin V X (v ⊗ₜ b) = inner 𝕜 V.unit v • b := rfl

theorem create_pair (b : B) (x : (P).X) :
    (M).inner (create V X b) ((P).embed x) = star b * annihilateLin V X x := by
  change V.H ⊗[𝕜] B at x
  induction x with
  | tmul v a => rw [← tmul_apply,create,inner_tmul,annihilateLin_tmul,mul_smul_comm]
  | add x y hx hy => rw [map_add,(M).inner_add,hx,hy,map_add,mul_add]

theorem annihilateLin_bound (x : (P).X) : ‖annihilateLin V X x‖ ≤ ‖(P).embed x‖ := by
  have h := (M).inner_bound (create V X (annihilateLin V X x)) ((P).embed x)
  rw [create_pair,norm_create,CStarRing.norm_star_mul_self] at h
  by_contra! hn
  have hp : 0 < ‖annihilateLin V X x‖ := (norm_nonneg _).trans_lt hn
  exact (not_le.mpr hn) ((mul_le_mul_iff_right₀ hp).mp h)

def annihilateSep : (P).Sep →ₗ[𝕜] B :=
  (P).radical.liftQ (annihilateLin V X) (fun x hx => by
    have h := annihilateLin_bound V X x
    have hz : (P).embed x = 0 := by
      have hsq := (P).norm_embed_sq x
      rw [((P).mem_radical x).mp hx,norm_zero] at hsq
      rw [pow_two] at hsq
      exact norm_eq_zero.mp (mul_self_eq_zero.mp hsq)
    rw [hz,norm_zero] at h
    exact norm_eq_zero.mp (le_antisymm h (norm_nonneg _)))

local instance sepNormedGroup : NormedAddCommGroup (P).Sep := (P).sepNormedAddCommGroup
local instance sepNormedSpace : NormedSpace 𝕜 (P).Sep := (P).sepNormedSpace

def annihilateSepCLM : (P).Sep →L[𝕜] B :=
  (annihilateSep V X).mkContinuous 1 fun x => by
    induction x using Submodule.Quotient.induction_on with | _ x =>
    rw [one_mul]
    exact (annihilateLin_bound V X x).trans_eq (UniformSpace.Completion.norm_coe _)

def annihilate : (M).V →L[𝕜] B := (annihilateSepCLM V X).extend (P).inclusion

theorem annihilate_embed (x : (P).X) : annihilate V X ((P).embed x) = annihilateLin V X x :=
  ContinuousLinearMap.extend_eq _ (P).dense_inclusion (P).isUniformInducing_inclusion (Submodule.Quotient.mk x)

theorem annihilate_tmul (v : V.H) (b : B) :
    annihilate V X (tmul (𝕜 := 𝕜) B V.H v b) = inner 𝕜 V.unit v • b := by
  rw [tmul_apply,annihilate_embed,annihilateLin_tmul]

theorem create_adjoint (b : B) (x : (M).V) :
    (M).inner (create V X b) x = star b * annihilate V X x := by
  refine isClosed_property (P).denseRange_embed (isClosed_eq ((M).innerCLM _).continuous
    (continuous_const.mul (annihilate V X).continuous)) (fun y => ?_) x
  change (M).inner (create V X b) ((P).embed y) = star b * annihilate V X ((P).embed y)
  rw [annihilate_embed,create_pair]

theorem annihilate_create (b : B) : annihilate V X (create V X b) = b := by
  rw [create,annihilate_tmul,inner_self_eq_norm_sq_to_K,V.norm_unit]
  simp

theorem create_inner (b c : B) : (M).inner (create V X b) (create V X c) = star b * c := by
  rw [create_adjoint,annihilate_create]

theorem create_right (b c : B) : (M).right b (create V X c) = create V X (c*b) :=
  right_tmul_eq _ _ _ _ _

variable (hV : ∀ g, V.U g V.unit = V.unit)

include hV in
theorem annihilate_equivariant (g : G) (x : (M).V) :
    annihilate V X ((stabilizationModule V X).act g x) = X.alg.action g (annihilate V X x) := by
  apply closure_minimal (s := (Submodule.span 𝕜 (Set.range fun p : V.H × B => tmul (𝕜 := 𝕜) B V.H p.1 p.2) : Set (M).V)) _
    (isClosed_eq ((annihilate V X).continuous.comp (actionCLM V X g).continuous)
      ((X.alg.action.continuous g).comp (annihilate V X).continuous))
    (dense_span_tmul (𝕜 := 𝕜) B V.H x)
  intro y hy
  change annihilate V X (actionCLM V X g y) = X.alg.action g (annihilate V X y)
  induction hy using Submodule.span_induction with
  | mem y hy =>
    rcases hy with ⟨⟨v,b⟩,rfl⟩
    rw [actionCLM_tmul,annihilate_tmul,annihilate_tmul,X.alg.action.map_smul,
      ← hV g, ContinuousLinearMap.inner_map_map_of_mem_unitary (V.isUnitary g), hV g]
  | zero => simp only [map_zero]
  | add y z _ _ hy hz => simp only [map_add,hy,hz]
  | smul r y _ hy => simp only [map_smul,hy,X.alg.action.map_smul]

include hV in
theorem create_equivariant (g : G) (b : B) :
    (stabilizationModule V X).act g (create V X b) = create V X (X.alg.action g b) := by
  change actionCLM V X g (tmul (𝕜 := 𝕜) B V.H V.unit b) = _
  rw [actionCLM_tmul,hV]; rfl

abbrev stabilizationData (hV : ∀ g, V.U g V.unit = V.unit) : CornerData X where
  E := stabilizationModule V X
  countablyGenerated := module_countablyGenerated V X
  create := create V X
  annihilate := annihilate V X
  adjoint := create_adjoint V X
  annihilate_create := annihilate_create V X
  create_equivariant := create_equivariant V X hV
  annihilate_equivariant := annihilate_equivariant V X hV

end Universal

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]

abbrev stabilization (V : GHilbertSpace 𝕜 G) (X : StarObj.{u} 𝕜 G) : StarObj.{u} 𝕜 G :=
  @Universal.compactObj 𝕜 _ G _ _ (X : Obj.{u} 𝕜 G) (Universal.stabilizationModule V X)
    (Universal.moduleContinuous V X) (Universal.moduleSeparable V X)

def stabilizationCorner (V : GHilbertSpace 𝕜 G) (X : StarObj.{u} 𝕜 G)
    (hV : ∀ g, V.U g V.unit = V.unit) : X ⟶ stabilization V X :=
  (Universal.stabilizationData V (X : Obj.{u} 𝕜 G) hV).corner

open Universal

def tensorRank (V : GHilbertSpace 𝕜 G) (X : Obj.{u} 𝕜 G) (x y : V.H)
    (a b : X.alg.carrier) : compact (stabilizationModule V X) :=
  let M := hilb (𝕜 := 𝕜) X.alg.carrier V.H
  let s := tmul (𝕜 := 𝕜) X.alg.carrier V.H x a
  let t := tmul (𝕜 := 𝕜) X.alg.carrier V.H y b
  ⟨⟨M.rankOne s t, M.rankOne t s, M.isAdjoint_rankOne s t⟩, M.rankOne_mem_compact s t⟩

def IsCorner (V W : GHilbertSpace 𝕜 G) (X : Obj.{u} 𝕜 G)
    (f : EquivHom (stabilization V X) (stabilization W X)) : Prop :=
  ∃ i : V.H →ₗᵢ[𝕜] W.H, (∀ g x, i (V.U g x) = W.U g (i x)) ∧
    ∀ x y a b, f.toHom (tensorRank V X x y a b) = tensorRank W X (i x) (i y) a b

end Bost.Criterion
