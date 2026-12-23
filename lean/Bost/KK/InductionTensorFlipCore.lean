module

public import Bost.KK.InductionTensorFaithful

@[expose] public noncomputable section

open OAI.WeakPureInfiniteness UniformSpace
open scoped TensorProduct ENNReal
open TopologicalSpace

namespace Bost.KK.External

universe u v

def hilbertTensorFlip (H K : ComplexHilbert.{u}) :
    Completion (H ⊗[ℂ] K) ≃ₗᵢ[ℂ] Completion (K ⊗[ℂ] H) :=
  LinearIsometryEquiv.ofSurjective (TensorProduct.commIsometry ℂ H K).toLinearIsometry.completion
    (fun z => ⟨(TensorProduct.commIsometry ℂ K H).toLinearIsometry.completion z, by
      induction z using Completion.induction_on with
      | hp => exact isClosed_eq (by fun_prop) continuous_id
      | ih z =>
        rw [LinearIsometry.completion_apply_coe,LinearIsometry.completion_apply_coe]
        congr 1
        exact (TensorProduct.commIsometry ℂ K H).symm_apply_apply z⟩)

@[simp] theorem hilbertTensorFlip_apply_coe (H K : ComplexHilbert.{u}) (z : H ⊗[ℂ] K) :
    hilbertTensorFlip H K (z : Completion (H ⊗[ℂ] K)) =
      (TensorProduct.commIsometry ℂ H K z : Completion (K ⊗[ℂ] H)) :=
  LinearIsometry.completion_apply_coe _ z

theorem hilbertTensorFlip_intertwine {H K : ComplexHilbert.{u}}
    (S : H →L[ℂ] H) (T : K →L[ℂ] K) (z : Completion (H ⊗[ℂ] K)) :
    hilbertTensorFlip H K ((TensorProduct.mapL S T).completion z) =
      (TensorProduct.mapL T S).completion (hilbertTensorFlip H K z) := by
  induction z using Completion.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih z =>
    rw [ContinuousLinearMap.completion_apply_coe,hilbertTensorFlip_apply_coe,
      hilbertTensorFlip_apply_coe,ContinuousLinearMap.completion_apply_coe]
    congr 1
    exact (DFunLike.congr_fun (TensorProduct.mapL_comp_commIsometry T S) z).symm

theorem hilbertTensorFlip_conjugate {H K : ComplexHilbert.{u}} (S : H →L[ℂ] H) (T : K →L[ℂ] K) :
    (hilbertTensorFlip H K).conjStarAlgEquiv (TensorProduct.mapL S T).completion =
        (TensorProduct.mapL T S).completion := by
  apply ContinuousLinearMap.ext
  intro z
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,hilbertTensorFlip_intertwine,
    LinearIsometryEquiv.apply_symm_apply]

variable {A B : Type u} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]

def swapRepresentation (π : SpatialRepresentation B A) : SpatialRepresentation A B where
  left := π.right
  right := π.left
  leftRep := π.rightRep
  rightRep := π.leftRep

abbrev flipSpatialOp (π : SpatialRepresentation B A) :
    ((swapRepresentation π).space →L[ℂ] (swapRepresentation π).space) ≃⋆ₐ[ℂ]
      (π.space →L[ℂ] π.space) :=
  (hilbertTensorFlip π.right π.left).conjStarAlgEquiv

def flipSpatialFun (z : SpatialAmbient A B) : SpatialAmbient B A :=
  ⟨fun π => flipSpatialOp π (z (swapRepresentation π)), memℓp_infty ⟨‖z‖,by
    rintro _ ⟨π,rfl⟩
    apply (NonUnitalStarAlgHom.norm_apply_le (flipSpatialOp π).toNonUnitalStarAlgHom _).trans
    exact lp.norm_apply_le_norm ENNReal.top_ne_zero z (swapRepresentation π)⟩⟩

theorem flipSpatialFun_zero : flipSpatialFun (0 : SpatialAmbient A B) = 0 := by
  apply Subtype.ext
  funext π
  exact map_zero (flipSpatialOp π)

theorem flipSpatialFun_add (z w : SpatialAmbient A B) :
    flipSpatialFun (z+w) = flipSpatialFun z+flipSpatialFun w := by
  apply Subtype.ext
  funext π
  exact (flipSpatialOp π).map_add' (z (swapRepresentation π)) (w (swapRepresentation π))

theorem flipSpatialFun_mul (z w : SpatialAmbient A B) :
    flipSpatialFun (z*w) = flipSpatialFun z*flipSpatialFun w := by
  apply Subtype.ext
  funext π
  exact map_mul (flipSpatialOp π) (z (swapRepresentation π)) (w (swapRepresentation π))

theorem flipSpatialFun_star (z : SpatialAmbient A B) :
    flipSpatialFun (star z) = star (flipSpatialFun z) := by
  apply Subtype.ext
  funext π
  exact (flipSpatialOp π).map_star' (z (swapRepresentation π))

theorem flipSpatialFun_smul (r : ℂ) (z : SpatialAmbient A B) :
    flipSpatialFun (r • z) = r • flipSpatialFun z := by
  apply Subtype.ext
  funext π
  exact (flipSpatialOp π).map_smul' r (z (swapRepresentation π))

def flipSpatial : SpatialAmbient A B →⋆ₙₐ[ℂ] SpatialAmbient B A where
  toFun := flipSpatialFun
  map_zero' := flipSpatialFun_zero
  map_add' := flipSpatialFun_add
  map_mul' := flipSpatialFun_mul
  map_star' := flipSpatialFun_star
  map_smul' := flipSpatialFun_smul

theorem flipSpatial_elementary (a : A) (b : B) :
    flipSpatial (spatialElementary a b) = spatialElementary b a := by
  apply Subtype.ext
  funext π
  exact hilbertTensorFlip_conjugate (π.rightRep a) (π.leftRep b)

theorem flipSpatial_mem (z : MinimalTensor A B) :
    flipSpatial z.val ∈ minimalTensorSubalgebra B A := by
  have hz : z.val ∈ closure (Submodule.span ℂ (elementarySet A B) : Set (SpatialAmbient A B)) := by
    rw [← adjoin_elementary_eq_span]
    exact z.property
  let U : Set (SpatialAmbient A B) := flipSpatial ⁻¹' (minimalTensorSubalgebra B A : Set _)
  have hc : IsClosed U := isClosed_closure.preimage (nonUnitalStarHom_continuous flipSpatial)
  have hs : (Submodule.span ℂ (elementarySet A B) : Set (SpatialAmbient A B)) ⊆ U := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨⟨a,b⟩,rfl⟩ := hw
      change flipSpatial (spatialElementary a b) ∈ minimalTensorSubalgebra B A
      rw [flipSpatial_elementary]
      exact spatialElementary_mem _ _
    | zero =>
      change flipSpatial (0 : SpatialAmbient A B) ∈ minimalTensorSubalgebra B A
      rw [map_zero]
      exact zero_mem _
    | add w t _ _ hw ht =>
      change flipSpatial (w+t) ∈ minimalTensorSubalgebra B A
      rw [map_add]
      exact add_mem hw ht
    | smul r w _ hw =>
      change flipSpatial (r • w) ∈ minimalTensorSubalgebra B A
      rw [map_smul]
      exact SMulMemClass.smul_mem _ hw
  exact closure_minimal hs hc hz

def flipMinimal : MinimalTensor A B →⋆ₙₐ[ℂ] MinimalTensor B A :=
  NonUnitalStarAlgHom.codRestrict
    (flipSpatial.comp (NonUnitalStarSubalgebraClass.subtype (minimalTensorSubalgebra A B)))
    (minimalTensorSubalgebra B A) flipSpatial_mem

@[simp] theorem flipMinimal_elementary (a : A) (b : B) :
    flipMinimal (minimalElementary a b) = minimalElementary b a :=
  Subtype.ext (flipSpatial_elementary a b)

theorem flipMinimal_comp :
    (flipMinimal (A := B) (B := A)).comp (flipMinimal (A := A) (B := B)) =
      NonUnitalStarAlgHom.id ℂ (MinimalTensor A B) := by
  apply minimalMap_ext
  intro a b
  simp only [NonUnitalStarAlgHom.comp_apply,flipMinimal_elementary,NonUnitalStarAlgHom.coe_id,id_eq]

theorem flipMinimal_bijective : Function.Bijective (flipMinimal (A := A) (B := B)) := by
  have h₁ : Function.LeftInverse (flipMinimal (A := B) (B := A)) (flipMinimal (A := A) (B := B)) :=
    fun z => DFunLike.congr_fun flipMinimal_comp z
  have h₂ : Function.RightInverse (flipMinimal (A := B) (B := A)) (flipMinimal (A := A) (B := B)) :=
    fun z => DFunLike.congr_fun flipMinimal_comp z
  exact ⟨h₁.injective,h₂.surjective⟩

theorem flipMinimal_natural {A' B' : Type u} [NonUnitalCStarAlgebra A'] [NonUnitalCStarAlgebra B']
    (f : A →⋆ₙₐ[ℂ] A') (g : B →⋆ₙₐ[ℂ] B') (z : MinimalTensor A B) :
    flipMinimal (minimalMapBoth f g z) = minimalMapBoth g f (flipMinimal z) := by
  have h : (flipMinimal (A := A') (B := B')).comp (minimalMapBoth f g) =
      (minimalMapBoth g f).comp (flipMinimal (A := A) (B := B)) := by
    apply minimalMap_ext
    intro a b
    change flipMinimal (minimalMapBoth f g (minimalElementary a b)) =
      minimalMapBoth g f (flipMinimal (minimalElementary a b))
    rw [minimalMapBoth_elementary,flipMinimal_elementary,flipMinimal_elementary,minimalMapBoth_elementary]
  exact DFunLike.congr_fun h z

theorem minimalMapBoth_jointly_injective_left {X : Type*} {D : X → Type u}
    [∀ i, NonUnitalCStarAlgebra (D i)]
    (ev : ∀ i : X, A →⋆ₙₐ[ℂ] D i)
    (hnorm : ∀ a : A, ∀ C : ℝ, 0 ≤ C → (∀ i, ‖ev i a‖ ≤ C) → ‖a‖ ≤ C)
    (z : MinimalTensor A B)
    (hz : ∀ i, minimalMapBoth (ev i) (NonUnitalStarAlgHom.id ℂ B) z = 0) : z = 0 := by
  apply flipMinimal_bijective.1
  rw [map_zero]
  apply minimalMapBoth_jointly_injective_right ev hnorm
  intro i
  rw [← flipMinimal_natural, hz i,map_zero]

variable {G : Type v} [Group G] [TopologicalSpace G]
  (α : Bost.IsometricAction ℂ G A) (β : Bost.IsometricAction ℂ G B)
  [α.PreservesStar] [β.PreservesStar]

omit [TopologicalSpace G] in
theorem flipMinimal_equivariant (g : G) (z : MinimalTensor A B) :
    flipMinimal (minimalAction α β g z) = minimalAction β α g (flipMinimal z) := by
  have h : (flipMinimal (A := A) (B := B)).comp (minimalActionHom α β g) =
      (minimalActionHom β α g).comp (flipMinimal (A := A) (B := B)) := by
    apply minimalMap_ext
    intro a b
    change flipMinimal (minimalAction α β g (minimalElementary a b)) =
      minimalAction β α g (flipMinimal (minimalElementary a b))
    rw [minimalAction_elementary,flipMinimal_elementary,flipMinimal_elementary,minimalAction_elementary]
  exact DFunLike.congr_fun h z

variable [SeparableSpace A] [SeparableSpace B]

def flipTensor : Tensor A B →⋆ₙₐ[ℂ] Tensor B A :=
  shrinkUp.comp (flipMinimal.comp shrinkDown)

theorem flipTensor_bijective : Function.Bijective (flipTensor (A := A) (B := B)) :=
  shrinkEquiv.symm.bijective.comp (flipMinimal_bijective.comp shrinkEquiv.bijective)

omit [TopologicalSpace G] in
theorem flipTensor_equivariant (g : G) (z : Tensor A B) :
    flipTensor (tensorAction α β g z) = tensorAction β α g (flipTensor z) := by
  apply shrinkEquiv.injective
  change shrinkEquiv (shrinkEquiv.symm (flipMinimal
    (shrinkEquiv (shrinkEquiv.symm (minimalAction α β g (shrinkEquiv z)))))) =
      shrinkEquiv (shrinkEquiv.symm (minimalAction β α g
        (shrinkEquiv (shrinkEquiv.symm (flipMinimal (shrinkEquiv z))))))
  simp only [Equiv.apply_symm_apply]
  exact flipMinimal_equivariant α β g (shrinkEquiv z)

end Bost.KK.External
