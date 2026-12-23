module

public import Bost.KK.External.Module
public import Bost.KK.External.ScalarRep
public import Bost.Amenable.HilbertOps
public import Bost.Analytic.HilbertModuleDiagonal

@[expose] public section

noncomputable section
open Bost.Analytic OAI.WeakPureInfiniteness UniformSpace ContinuousLinearMap TopologicalSpace
open scoped TensorProduct InnerProductSpace ComplexOrder


namespace Bost.KK.External.Linking

universe u

variable {B N : Type u} [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra N]
  (M : HilbertModule.{0,u,u} ℂ B)

local notation "U" => Unitization ℂ B
local instance : PartialOrder U := CStarAlgebra.spectralOrder U
local instance : StarOrderedRing U := CStarAlgebra.spectralOrderedRing U

abbrev source := M.unitizedHilbertModule
local notation "E" => (source M)
local notation "Q" => HilbertModule.nonUnitalStandard (B := U)

def carrier : HilbertModule ℂ U := (E).directSum (Q)

abbrev Alg := (carrier M).adjointable

local notation "L" => (Alg M)

def embedB : B →⋆ₙₐ[ℂ] L := (E).linkingCoefficientHom.comp (Unitization.inrNonUnitalStarAlgHom ℂ B)

def embedE : M.V →ₗᵢ[ℂ] L := (E).linkingCreationIsometry

theorem embedE_inner (x y : M.V) : star (embedE M x) * embedE M y = embedB M (M.inner x y) :=
  (E).linkingCreation_star_mul_eq_coefficient x y

theorem embedE_right (x : M.V) (b : B) : embedE M x * embedB M b = embedE M (M.right b x) := by
  have h := (E).linkingCreation_mul_coefficient x (b : U)
  have he : (E).right (b : U) x = M.right b x := by
    change M.unitizedRight (b : U) x = _
    rw [M.unitizedRight_apply,Unitization.fst_inr,Unitization.snd_inr,zero_smul,zero_add]
  rw [he] at h
  exact h

def firstCorner : M.adjointable →⋆ₙₐ[ℂ] L where
  toFun T := (E).firstCornerAdjointable (Q) (M.unitizedAdjointable T)
  map_zero' := Subtype.ext (by
    have h := map_zero ((E).firstCornerOperatorCLM (Q))
    exact h)
  map_add' T S := Subtype.ext (by
    have h := map_add ((E).firstCornerOperatorCLM (Q)) T.val S.val
    exact h)
  map_mul' T S := Subtype.ext (ContinuousLinearMap.ext fun z => ((E).directSumCoordinates (Q)).injective rfl)
  map_smul' r T := Subtype.ext (by
    have h := map_smul ((E).firstCornerOperatorCLM (Q)) r T.val
    exact h)
  map_star' T := by
    apply Subtype.ext
    have h := ((carrier M).isAdjoint_star ((E).firstCornerAdjointable (Q) (M.unitizedAdjointable T))).unique
      ((E).firstCornerOperator_isAdjoint (Q) ((M.isAdjoint_star T) |> fun h =>
        show (E).IsAdjoint T.val (star T).val from fun x y => congrArg (fun b : B => (b : U)) (h x y)))
    exact h.symm

theorem firstCorner_embedE (T : M.adjointable) (x : M.V) :
    firstCorner M T * embedE M x = embedE M (T.val x) := by
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro z
  apply ((E).directSumCoordinates (Q)).injective
  change (T.val ((E).right (((E).directSumCoordinates (Q)) z).2 x), (0 : U)) =
    ((E).right (((E).directSumCoordinates (Q)) z).2 (T.val x),0)
  exact Prod.ext (((E).isAdjoint_star (M.unitizedAdjointable T)).rightLinear _ _) rfl

def baseUnit : (carrier M).V := ((E).directSumCoordinates (Q)).symm (0,1)

theorem baseUnit_inner : (carrier M).inner (baseUnit M) (baseUnit M) = 1 := by
  change (E).inner 0 0 + star (1 : U) * 1 = 1
  rw [HilbertModule.inner_zero_left,star_one,mul_one,zero_add]

theorem embedB_baseUnit (b : B) : (embedB M b).val (baseUnit M) = (carrier M).right (b : U) (baseUnit M) := by
  apply ((E).directSumCoordinates (Q)).injective
  change ((0 : (E).V),(b : U)*1) = ((E).right (b : U) 0,1*(b : U))
  rw [map_zero,one_mul,mul_one]

def hilbertSpaceModule (H : ComplexHilbert.{u}) : HilbertModule ℂ ℂ := Bost.Amenable.hmod H

def hilbertAdjointable (H : ComplexHilbert.{u}) : (H →L[ℂ] H) →⋆ₐ[ℂ] (hilbertSpaceModule H).adjointable where
  toFun T := Bost.Amenable.toAdj T
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl
  map_star' T := Subtype.ext (((hilbertSpaceModule H).isAdjoint_star (Bost.Amenable.toAdj T)).unique
    (Bost.Amenable.isAdjoint_adjoint T)).symm

local instance : PartialOrder ℂ := Complex.partialOrder
local instance : StarOrderedRing ℂ := inferInstance

variable (H : ComplexHilbert.{u}) (π : B →⋆ₙₐ[ℂ] (H →L[ℂ] H))

local notation "D" => (hilbertSpaceModule H)

def repU : U →⋆ₐ[ℂ] (D).adjointable :=
  Unitization.starLift ((hilbertAdjointable H).toNonUnitalStarAlgHom.comp π)

def repUU : Unitization ℂ U →⋆ₙₐ[ℂ] (D).adjointable :=
  (Unitization.starLift (repU H π).toNonUnitalStarAlgHom).toNonUnitalStarAlgHom

theorem repUU_inr (b : U) : repUU H π (b : Unitization ℂ U) = repU H π b :=
  congrArg (fun f : U →⋆ₙₐ[ℂ] (D).adjointable => f b)
    (Unitization.starLift.symm_apply_apply (repU H π).toNonUnitalStarAlgHom)

theorem repU_inr (b : B) : repU H π (b : U) = hilbertAdjointable H (π b) :=
  congrArg (fun f : B →⋆ₙₐ[ℂ] (D).adjointable => f b)
    (Unitization.starLift.symm_apply_apply ((hilbertAdjointable H).toNonUnitalStarAlgHom.comp π))

def inducedModule : HilbertModule ℂ ℂ := tensorModule (carrier M) (D) (repUU H π)

local notation "W" => (inducedModule M H π)

local instance : InnerProductSpace ℂ (W).V := Scalar.innerSpace W

def inducedHilbert : ComplexHilbert.{u} where
  Carrier := (W).V
  innerProductSpace := Scalar.innerSpace W

def inducedRep : L →⋆ₙₐ[ℂ] (inducedHilbert M H π →L[ℂ] inducedHilbert M H π) :=
  Scalar.hilbertRepresentation W (moduleAmp (carrier M) D (repUU H π)).toNonUnitalStarAlgHom

def JCLM : H →L[ℂ] inducedHilbert M H π := moduleCreation (carrier M) D (repUU H π) (baseUnit M)

theorem JCLM_norm (y : H) : ‖JCLM M H π y‖ = ‖y‖ := by
  let y' : (D).V := y
  let x : (W).V := moduleTmul (carrier M) D (repUU H π) (baseUnit M) y'
  change ‖x‖ = ‖y'‖
  apply (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp
  rw [← (W).inner_norm, ← (D).inner_norm]
  have h := moduleTmul_inner (carrier M) D (repUU H π) (baseUnit M) (baseUnit M) y' y'
  change (W).inner x x = _ at h
  rw [h,baseUnit_inner]
  change ‖(D).inner y' ((repUU H π (1 : U)).val y')‖ = _
  rw [repUU_inr,map_one]
  rfl

def J : H →ₗᵢ[ℂ] inducedHilbert M H π := ⟨(JCLM M H π).toLinearMap,JCLM_norm M H π⟩

theorem intertwines (b : B) (y : H) : inducedRep M H π (embedB M b) (J M H π y) = J M H π (π b y) := by
  let y' : (D).V := y
  have h := moduleAmp_tmul (carrier M) D (repUU H π) (embedB M b) (baseUnit M) y'
  have h' := moduleTmul_balance (carrier M) D (repUU H π) (baseUnit M) y' (b : U)
  have h'' : (moduleAmp (carrier M) D (repUU H π) (embedB M b)).val
      (moduleTmul (carrier M) D (repUU H π) (baseUnit M) y') =
      moduleTmul (carrier M) D (repUU H π) (baseUnit M) ((repUU H π ((b : U) : Unitization ℂ U)).val y') := by
    exact h.trans ((congrArg (fun x => moduleTmul (carrier M) D (repUU H π) x y') (embedB_baseUnit M b)).trans h')
  rw [repUU_inr,repU_inr] at h''
  exact h''

def embedCoeff : MinimalTensor B N →⋆ₙₐ[ℂ] MinimalTensor L N :=
  minimalMapBoth (embedB M) (NonUnitalStarAlgHom.id ℂ N)

def induceSpatial (ρ : SpatialRepresentation B N) : SpatialRepresentation L N where
  left := inducedHilbert M ρ.left ρ.leftRep
  right := ρ.right
  leftRep := inducedRep M ρ.left ρ.leftRep
  rightRep := ρ.rightRep

def tensorJ (ρ : SpatialRepresentation B N) : ρ.space →ₗᵢ[ℂ] (induceSpatial M ρ).space :=
  (TensorProduct.mapIsometry (J M ρ.left ρ.leftRep) (LinearIsometry.id : ρ.right →ₗᵢ[ℂ] ρ.right)).completion

theorem mapIsometry_intertwines (H₁ H₂ K : ComplexHilbert.{u}) (I : H₁ →ₗᵢ[ℂ] H₂)
    (S : H₁ →L[ℂ] H₁) (T : H₂ →L[ℂ] H₂) (R : K →L[ℂ] K)
    (h : ∀ x, T (I x) = I (S x)) :
    ((TensorProduct.mapIsometry I (LinearIsometry.id : K →ₗᵢ[ℂ] K)).completion.toContinuousLinearMap).comp
      (TensorProduct.mapL S R).completion =
      (TensorProduct.mapL T R).completion.comp ((TensorProduct.mapIsometry I (LinearIsometry.id : K →ₗᵢ[ℂ] K)).completion.toContinuousLinearMap) := by
  apply ContinuousLinearMap.ext
  intro x
  induction x using Completion.induction_on with
  | hp => exact isClosed_eq (ContinuousLinearMap.continuous _) (ContinuousLinearMap.continuous _)
  | ih x =>
    induction x with
    | tmul y z =>
      simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.completion_apply_coe,TensorProduct.mapL_tmul,
        LinearIsometry.coe_toContinuousLinearMap,LinearIsometry.completion_apply_coe,TensorProduct.mapIsometry_apply,
        TensorProduct.map_tmul,LinearIsometry.coe_toLinearMap,LinearIsometry.id_apply,h]
    | add x y hx hy => rw [Completion.coe_add,map_add,map_add,hx,hy]

theorem tensorJ_intertwines_elementary (ρ : SpatialRepresentation B N) (b : B) (n : N) :
    ((tensorJ M ρ).toContinuousLinearMap).comp ((minimalElementary b n : MinimalTensor B N).val ρ) =
    ((embedCoeff (N := N) M (minimalElementary b n)).val (induceSpatial M ρ)).comp (tensorJ M ρ).toContinuousLinearMap := by
  have he : embedCoeff (N := N) M (minimalElementary b n) = minimalElementary (embedB M b) n :=
    minimalMapBoth_elementary (embedB M) (NonUnitalStarAlgHom.id ℂ N) b n
  let ρ' := induceSpatial M ρ
  have h := mapIsometry_intertwines ρ.left ρ'.left ρ.right (J M ρ.left ρ.leftRep)
    (ρ.leftRep b) (ρ'.leftRep (embedB M b)) (ρ.rightRep n) (intertwines M ρ.left ρ.leftRep b)
  have hh := congrArg (fun z : MinimalTensor L N => (z.val ρ').comp (tensorJ M ρ).toContinuousLinearMap) he
  have heq := h.trans hh.symm
  exact heq

def tensorEval {A D₀ : Type u} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra D₀]
    (ρ : SpatialRepresentation A D₀) : MinimalTensor A D₀ →L[ℂ] (ρ.space →L[ℂ] ρ.space) :=
  ({ toFun := fun z => z.val ρ
     map_add' _ _ := rfl
     map_smul' _ _ := rfl } : MinimalTensor A D₀ →ₗ[ℂ] _).mkContinuous 1 (fun z => by
       rw [one_mul]
       exact lp.norm_apply_le_norm ENNReal.top_ne_zero z.val ρ)

section SpatialIntertwiner

variable {A₀ B₀ C₀ D₀ : Type u} [NonUnitalCStarAlgebra A₀] [NonUnitalCStarAlgebra B₀]
  [NonUnitalCStarAlgebra C₀] [NonUnitalCStarAlgebra D₀]
  (f : A₀ →⋆ₙₐ[ℂ] B₀) (g : C₀ →⋆ₙₐ[ℂ] D₀)
  (ρ : SpatialRepresentation A₀ C₀) (σ : SpatialRepresentation B₀ D₀) (I : ρ.space →ₗᵢ[ℂ] σ.space)

theorem spatialIntertwines
    (helem : ∀ a c, I.toContinuousLinearMap.comp ((minimalElementary a c : MinimalTensor A₀ C₀).val ρ) =
      ((minimalMapBoth f g (minimalElementary a c)).val σ).comp I.toContinuousLinearMap)
    (z : MinimalTensor A₀ C₀) : I.toContinuousLinearMap.comp (z.val ρ) =
      ((minimalMapBoth f g z).val σ).comp I.toContinuousLinearMap := by
  let F : MinimalTensor A₀ C₀ →L[ℂ] (ρ.space →L[ℂ] σ.space) :=
    (ContinuousLinearMap.compL ℂ ρ.space ρ.space σ.space I.toContinuousLinearMap).comp (tensorEval ρ)
  let i : MinimalTensor A₀ C₀ →L[ℂ] MinimalTensor B₀ D₀ :=
    { toLinearMap := (minimalMapBoth f g : MinimalTensor A₀ C₀ →ₗ[ℂ] MinimalTensor B₀ D₀)
      cont := nonUnitalStarHom_continuous (minimalMapBoth f g) }
  let G : MinimalTensor A₀ C₀ →L[ℂ] (ρ.space →L[ℂ] σ.space) :=
    ((ContinuousLinearMap.compL ℂ ρ.space σ.space σ.space).flip I.toContinuousLinearMap).comp ((tensorEval σ).comp i)
  have hS : IsClosed {x | F x = G x} := isClosed_eq F.continuous G.continuous
  have hspan : (Submodule.span ℂ (Set.range fun p : A₀ × C₀ => minimalElementary p.1 p.2) : Set (MinimalTensor A₀ C₀)) ⊆ {x | F x = G x} := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem a ha => obtain ⟨⟨b,n⟩,rfl⟩ := ha; exact helem b n
    | zero => change F 0 = G 0; rw [map_zero,map_zero]
    | add a b _ _ ha hb => change F (a+b) = G (a+b); rw [map_add,map_add,ha,hb]
    | smul r a _ ha => change F (r • a) = G (r • a); rw [map_smul,map_smul,ha]
  exact closure_minimal hspan hS (dense_minimalElementary z)

end SpatialIntertwiner

theorem tensorJ_intertwines (ρ : SpatialRepresentation B N) (z : MinimalTensor B N) :
    ((tensorJ M ρ).toContinuousLinearMap).comp (z.val ρ) =
    ((embedCoeff (N := N) M z).val (induceSpatial M ρ)).comp (tensorJ M ρ).toContinuousLinearMap := by
  have h := spatialIntertwines (embedB M) (NonUnitalStarAlgHom.id ℂ N) ρ (induceSpatial M ρ)
    (tensorJ M ρ) (tensorJ_intertwines_elementary M ρ) z
  exact h

theorem norm_le_of_intertwining_isometry {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] (I : X →ₗᵢ[ℂ] Y) (S : X →L[ℂ] X) (T : Y →L[ℂ] Y)
    (h : I.toContinuousLinearMap.comp S = T.comp I.toContinuousLinearMap) : ‖S‖ ≤ ‖T‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  have hx : I (S x) = T (I x) := DFunLike.congr_fun h x
  rw [← I.norm_map (S x),hx,← I.norm_map x]
  exact T.le_opNorm (I x)

theorem norm_embedCoeff (z : MinimalTensor B N) : ‖embedCoeff (N := N) M z‖ = ‖z‖ := by
  let z' : MinimalTensor L N := embedCoeff M z
  have h₀ : ‖z'‖ ≤ ‖z‖ := NonUnitalStarAlgHom.norm_apply_le (embedCoeff M) z
  change ‖z'‖ = ‖z‖
  apply le_antisymm h₀
  have h (ρ : SpatialRepresentation B N) : ‖z.val ρ‖ ≤ ‖z'‖ := by
    let ρ' := induceSpatial M ρ
    have h₁ := norm_le_of_intertwining_isometry (tensorJ M ρ) (z.val ρ) (z'.val ρ') (tensorJ_intertwines M ρ z)
    exact h₁.trans (lp.norm_apply_le_norm ENNReal.top_ne_zero z'.val ρ')
  exact lp.norm_le_of_forall_le (norm_nonneg z') h

end Bost.KK.External.Linking
