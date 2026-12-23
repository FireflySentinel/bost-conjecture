module

public import Bost.Analytic.GradedKasparovCycle
public import Bost.Almost.ScalarHilbertFredholm

@[expose] public noncomputable section

open Bost.Analytic ContinuousLinearMap
open scoped InnerProductSpace

namespace Bost.Lafforgue

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G A : Type*} [Group G] [TopologicalSpace G] [NonUnitalCStarAlgebra A]
    {α : IsometricAction ℂ G A} (κ : CoefficientGrading α)
    (U : G → H ≃ₗᵢ[ℂ] H) (hU₁ : ∀ x, U 1 x=x) (hU₂ : ∀ g h x, U (g*h) x=U g (U h x))
    (Γ : H →ₗᵢ[ℂ] H) (hΓsq : ∀ x, Γ (Γ x)=x)
    (hΓG : ∀ g x, Γ (U g x)=U g (Γ x))
    (ρ : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (hρΓ : ∀ a x, Γ (ρ a x)=ρ (κ.grade a) (Γ x))
    (hρU : ∀ g a x, U g (ρ a x)=ρ (α g a) (U g x))
    (F : H →L[ℂ] H) (hFs : IsSelfAdjoint F) (hFΓ : ∀ x, Γ (F x)=-F (Γ x))
    (hComm : ∀ a, IsCompactOperator (↑(F*ρ a-ρ (κ.grade a)*F) : H → H))
    (hSq : ∀ a, IsCompactOperator (↑((F*F-1)*ρ a) : H → H))
    (hEq : ∀ g a, IsCompactOperator (↑((scalarFredholmTranslate U g F-F)*ρ a) : H → H))
    (hCont : ∀ a, Continuous fun g => (scalarFredholmTranslate U g F-F)*ρ a)
    (hAct : α.StronglyContinuous) (hStrong : ∀ x, Continuous fun g => U g x)
    (hCount : (scalarFredholmModule (H:=H)).CountablyGenerated)

def gradedScalarFredholmCycle : GradedKasparovCycle κ
    (CoefficientGrading.trivial (IsometricAction.trivial : IsometricAction ℂ G ℂ)) where
  E := scalarFredholmEquivariantModule U hU₁ hU₂
  countablyGenerated := hCount
  grading := Γ
  grading_square := hΓsq
  grading_right x b := Γ.map_smul b x
  grading_inner x y := Γ.inner_map_map x y
  grading_equivariant := hΓG
  representation := ρ.toNonUnitalAlgHom
  representation_star a x y := by
    change ⟪ρ a x,y⟫_ℂ = ⟪x,ρ (star a) y⟫_ℂ
    rw [map_star,star_eq_adjoint,adjoint_inner_right]
  representation_bound := NonUnitalStarAlgHom.norm_apply_le ρ
  representation_grade := hρΓ
  representation_equivariant g a := by
    apply ContinuousLinearMap.ext
    intro x
    change U g (ρ a (U g⁻¹ x)) = ρ (α g a) x
    rw [hρU,← hU₂,mul_inv_cancel,hU₁]
  operator := scalarAdjointableOperator F
  operator_odd := hFΓ
  compact_commutator a := scalarHilbert_memCompact _ (hComm a)
  compact_square a := scalarHilbert_memCompact _ (hSq a)
  compact_adjoint a := by
    have h := scalarAdjointableOperator_star F
    change (F-(scalarFredholmModule (H:=H)).adjointVal (scalarAdjointableOperator F))*ρ a ∈ _
    rw [h,hFs.star_eq,sub_self,zero_mul]
    exact Submodule.zero_mem _
  compact_equivariance g a := scalarHilbert_memCompact _ (hEq g a)
  continuous_domain := hAct
  continuous_codomain := ⟨fun _ => continuous_const⟩
  continuous_module := ⟨hStrong⟩
  continuous_equivariance_defect := hCont

def gradedScalarFredholmCycleGroupInvariant
    (hFGroup : ∀ g, scalarFredholmTranslate U g F=F) :
    GradedKasparovCycle κ (CoefficientGrading.trivial (IsometricAction.trivial : IsometricAction ℂ G ℂ)) :=
  gradedScalarFredholmCycle κ U hU₁ hU₂ Γ hΓsq hΓG ρ hρΓ hρU F hFs hFΓ hComm hSq
    (fun g a => by rw [hFGroup g,sub_self,zero_mul]; exact isCompactOperator_zero)
    (fun a => by simp only [hFGroup,sub_self,zero_mul]; exact continuous_const) hAct hStrong hCount

end Bost.Lafforgue
