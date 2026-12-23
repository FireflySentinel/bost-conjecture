module

public import Bost.Criterion.Universal.CompactStabilizationAmp
public import Bost.Criterion.Universal.CompactRankSurjectivity

@[expose] public noncomputable section
open scoped Classical InnerProductSpace TensorProduct Topology
open ContinuousLinearMap TopologicalSpace CategoryTheory

namespace Bost.Criterion.Universal.CompactStabilization

open Analytic Statement KK KK.Factorization KK.Uniqueness RealCStar


section GenericInverse
variable {𝕜 : Type} [RCLike 𝕜] {A B : Type*} [NonUnitalRing A] [NonUnitalRing B]
  [Module 𝕜 A] [Module 𝕜 B] [StarRing A] [StarRing B]
  [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B]
  (f : A →⋆ₙₐ[𝕜] B) (hf : Function.Bijective f)

def inverseStarHom : B →⋆ₙₐ[𝕜] A where
  toFun := Function.invFun f
  map_zero' := hf.injective (by rw [Function.rightInverse_invFun hf.surjective,map_zero])
  map_add' x y := hf.injective (by rw [Function.rightInverse_invFun hf.surjective,map_add,Function.rightInverse_invFun hf.surjective,Function.rightInverse_invFun hf.surjective])
  map_mul' x y := hf.injective (by rw [Function.rightInverse_invFun hf.surjective,map_mul,Function.rightInverse_invFun hf.surjective,Function.rightInverse_invFun hf.surjective])
  map_smul' r x := hf.injective (by rw [Function.rightInverse_invFun hf.surjective,map_smul,Function.rightInverse_invFun hf.surjective]; rfl)
  map_star' x := hf.injective (by rw [Function.rightInverse_invFun hf.surjective,map_star,Function.rightInverse_invFun hf.surjective])

end GenericInverse

section EquivariantInverse
universe u₀ v₀
variable {𝕜 : Type} [RCLike 𝕜] {G : Type v₀} [Group G] [TopologicalSpace G]
  {X Y : Obj.{u₀} 𝕜 G} (f : EquivHom X Y) (hf : Function.Bijective f.toHom)

def equivHomInverse : EquivHom Y X where
  toHom := inverseStarHom f.toHom hf
  equivariant g x := hf.injective (by
    change f.toHom (Function.invFun f.toHom (Y.alg.action g x)) =
      f.toHom (X.alg.action g (Function.invFun f.toHom x))
    rw [Function.rightInverse_invFun hf.surjective,f.equivariant,Function.rightInverse_invFun hf.surjective])

def starIsoOfBijective {A B : StarObj.{u₀} 𝕜 G}
    (f : EquivHom (A : Obj.{u₀} 𝕜 G) B) (hf : Function.Bijective f.toHom) : A ≅ B where
  hom := f
  inv := equivHomInverse f hf
  hom_inv_id := EquivHom.ext fun x => Function.leftInverse_invFun hf.injective x
  inv_hom_id := EquivHom.ext fun x => Function.rightInverse_invFun hf.surjective x

end EquivariantInverse


universe u v

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  {X : Obj.{u} 𝕜 G} (E : EquivariantHilbertModule.{u} X.alg.action)
  [E.StronglyContinuous] [SeparableSpace E.hilbert.V]
  (hE : E.hilbert.CountablyGenerated) (V : GHilbertSpace 𝕜 G)


local notation "N" => E.hilbert
local notation "K" => compact E
local notation "L" => compactObj E
local instance : Fact (IsCStar 𝕜 X.alg.carrier) := ⟨X.admissible.2.1⟩
local instance : Fact (IsCStar 𝕜 K) := ⟨compact_isCStar E⟩
local notation "c" => compactCycle E hE
local notation "F" => stabilizationModule V L
local notation "M" => EquivariantHilbertModule.hilbert F
local notation "I" => KasparovCycle.tensorHilbert c M
local notation "T" => KasparovCycle.generalTensorCreation c M
local notation "D" => HilbertTensor.equivariant V E
local notation "P" => EquivariantHilbertModule.hilbert D
local notation "U" => moduleEquiv E hE V
local notation "mt" => tmul (𝕜 := 𝕜) K V.H
local notation "pt" => HilbertTensor.tmul E.hilbert V.H
local notation "aM" => amp E hE V
local notation "R" => HilbertModule.adjointableRankOne M

theorem amp_mem_compact {S : (M).adjointable} (hS : S.val ∈ (M).compactOperators) :
    (aM S).val ∈ (P).compactOperators := by
  let Q := (P).adjointable.toSubmodule.subtypeL.comp (ampCLM E hE V)
  let W := (P).compactOperators.comap Q.toLinearMap
  have hw : IsClosed (W : Set (M).adjointable) := (P).isClosed_compactOperators.preimage Q.continuous
  have hPure (v w : V.H) (a b : K) : R (mt v a) (mt w b) ∈ W := by
    apply adjRankOne_mem_closed_of_dense_map_right M (mt w) (compactRankOne_dense E) W hw (mt v a) _ b
    rintro _ ⟨⟨x,y⟩,rfl⟩
    change (aM (R (mt v a) (mt w (compactRankOne E x y)))).val ∈ (P).compactOperators
    have h := amp_rankOne_pure E hE V v w a x y
    rw [h]
    exact (P).rankOne_mem_compact _ _
  have hd : ∀ x y, R x y ∈ W := by
    apply adjRankOne_mem_closed_of_dense M (dense_span_tmul (𝕜 := 𝕜) K V.H) W hw
    rintro _ ⟨⟨v,a⟩,rfl⟩ _ ⟨⟨w,b⟩,rfl⟩
    exact hPure v w a b
  have h := (M).mapsTo_compact_of_adjointable P Q (fun x y => hd x y) hS
  exact h

def compactAmp : compact F →⋆ₙₐ[𝕜] compact D where
  toFun S := ⟨aM S.val,amp_mem_compact E hE V S.property⟩
  map_zero' := Subtype.ext (map_zero aM)
  map_add' S S' := Subtype.ext (map_add aM S.val S'.val)
  map_mul' S S' := Subtype.ext (map_mul aM S.val S'.val)
  map_smul' r S := Subtype.ext (map_smul aM r S.val)
  map_star' S := Subtype.ext (map_star aM S.val)

local notation "C" => compactAmp E hE V

theorem compactAmp_rankOne (v w : V.H) (a : K) (x y : (N).V) :
    C (compactRankOne F (mt v a) (mt w (compactRankOne E x y))) =
      compactRankOne D (pt v (a.val.val y)) (pt w x) :=
  Subtype.ext (amp_rankOne_pure E hE V v w a x y)

theorem compactAmp_isometry : Isometry C :=
  AddMonoidHomClass.isometry_of_norm C (fun a => amp_norm_eq E hE V a.val)

theorem compactAmp_surjective : Function.Surjective C := by
  apply surjective_of_dense_compactRankOne (X := L) (Y := X) F D C (compactAmp_isometry E hE V)
    (HilbertTensor.dense_span_tmul E.hilbert V.H)
  rintro _ ⟨⟨v,x⟩,rfl⟩ _ ⟨⟨w,y⟩,rfl⟩
  have hw := compactHom_closedRange (X := L) (Y := X) F D C (compactAmp_isometry E hE V)
  let L' : (N).V → compact D := fun z => compactRankOne D (pt v z) (pt w y)
  have hc : Continuous L' :=
    ((continuous_adjRankOne_left P (pt w y)).comp (pt v).continuous).subtype_mk
      (fun z => (P).rankOne_mem_compact (pt v z) (pt w y))
  change L' x ∈ Set.range C
  apply closure_minimal (s := Set.range fun a : K => a.val.val x) _ (hw.preimage hc) (compact_action_dense E x)
  rintro _ ⟨a,rfl⟩
  change compactRankOne D (pt v (a.val.val x)) (pt w y) ∈ Set.range C
  exact ⟨compactRankOne F (mt v a) (mt w (compactRankOne E y x)),compactAmp_rankOne E hE V v w a y x⟩

end Bost.Criterion.Universal.CompactStabilization
