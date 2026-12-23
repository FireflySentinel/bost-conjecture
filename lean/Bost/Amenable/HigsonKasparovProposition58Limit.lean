module

public import Bost.Amenable.HigsonKasparovProposition58

@[expose] public noncomputable section

open Set Filter Topology ContinuousLinearMap
open scoped InnerProductSpace ZeroAtInfty

namespace Bost.Amenable.HigsonKasparov

open Deformation TensorHilbert FockSpace ContinuousField

attribute [local instance] suspendedDeformationOrder suspendedDeformationStarOrder
  suspendedOperatorOrder suspendedOperatorStarOrder

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H] {G : Type*} [Group G] {h : CompactWeight H}
  {A : AffineData H G}

def movedField (hA : h.Adapted A) (g : G) (P : FiniteAffineStage H) (a : Time) :
    C₀(ℝ,ℂ) →⋆ₙₐ[ℂ] C₀(ℝ,Fock (finiteAffineMove A g P).val.directionᗮ →L[ℂ]
      Fock (finiteAffineMove A g P).val.directionᗮ) :=
  ((movedWeight hA g P).perturb (Real.sqrt a) a).oddTransform.fieldHom

def movedEigenBasis (A : AffineData H G) (g : G) (h : CompactWeight H) (P : FiniteAffineStage H)
    (a : Time) (s : ℝ) : HilbertBasis (normalData h P (positiveTime a)).EigenIndex ℂ
      (Fock (finiteAffineMove A g P).val.directionᗮ) :=
  ⟨(secondQuantizationEquiv (normalIsometry A g P)).symm.trans
    ((normalData h P (positiveTime a)).eigenBasis s).repr⟩

omit [TopologicalSpace.SeparableSpace H] in
theorem movedEigenBasis_apply (g : G) (P : FiniteAffineStage H) (a : Time) (s : ℝ)
    (j : (normalData h P (positiveTime a)).EigenIndex) :
    movedEigenBasis A g h P a s j=secondQuantizationEquiv (normalIsometry A g P)
      ((normalData h P (positiveTime a)).eigenBasis s j) := by
  classical
  rw [← HilbertBasis.repr_symm_single]
  change secondQuantizationEquiv (normalIsometry A g P)
    (((normalData h P (positiveTime a)).eigenBasis s).repr.symm (lp.single 2 j 1))=_
  rw [HilbertBasis.repr_symm_single]

omit [TopologicalSpace.SeparableSpace H] in
theorem movedField_eigen (hA : h.Adapted A) (g : G) (P : FiniteAffineStage H) (a : Time) (s : ℝ)
    (f : C₀(ℝ,ℂ)) (j : (normalData h P (positiveTime a)).EigenIndex) :
    movedField hA g P a f s (movedEigenBasis A g h P a s j)=
      f ((normalData h P (positiveTime a)).eigenValue s j) • movedEigenBasis A g h P a s j := by
  rw [movedEigenBasis_apply,movedField,
    fieldHom_transport (normalData h P (positiveTime a))
      ((movedWeight hA g P).perturb (Real.sqrt a) a) (normalIsometry A g P)
      (fun i => movedWeight_basis hA g P i) (fun _ => rfl),
    (normalData h P (positiveTime a)).fieldHom_eigenBasis,map_smul]

def movedSpectral (hA : h.Adapted A) (g : G) (P : FiniteAffineStage H) (a : Time) :=
  spectralField (spinRep (finiteAffineMove A g P) (positiveTime a)) (movedField hA g P a)
    (movedEigenBasis A g h P a) (fun s => (normalData h P (positiveTime a)).eigenValue s)
    (movedField_eigen hA g P a)

def matrixPositiveHom (P : FiniteAffineStage H) (a : Time) :=
  (matrixOperatorEquiv (I:=StageMatrixIndex (finiteAffineDim H P))
    (V:=Deformation.L2 (RealVec (finiteAffineDim H P)))).toStarAlgHom.toNonUnitalStarAlgHom.comp
      (CStarMatrix.mapₙₐ (evaluationTime (E:=RealVec (finiteAffineDim H P)) a))

omit [CompleteSpace H] [TopologicalSpace.SeparableSpace H] in
theorem stagePositive_coefficient (P : FiniteAffineStage H) (a : Time) (g : C₀(ℝ,ℂ))
    (b : CStarMatrix (StageMatrixIndex (finiteAffineDim H P))
      (StageMatrixIndex (finiteAffineDim H P))
      (DeformationAlgebra (RealVec (finiteAffineDim H P)))) :
    stagePositive P a (Bost.Analytic.scalarCoefficientSection (𝕜:=ℂ) g b)=
      Bost.Analytic.scalarCoefficientSection (𝕜:=ℂ) g (matrixPositiveHom P a b) :=
  ZeroAtInftyContinuousMap.ext fun s => map_smul (matrixPositiveHom P a) (g s) b

theorem tendsto_perturb_time {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    [CompleteSpace K] [TopologicalSpace.SeparableSpace K] {D : Submodule ℝ K} {h₁ h₂ : D →ₗ[ℝ] K}
    {ι κ : Type*} (E₁ : Diagonalization D h₁ ι) (E₂ : Diagonalization D h₂ κ)
    (hp : ∀ i,0 ≤ E₁.weight i) (t : K →L[ℝ] K) (ht : IsSelfAdjoint t)
    (hd : ∀ x : D,h₂ x=h₁ x+t x) (f : C₀(ℝ,ℂ)) :
    Tendsto (fun a : Time => ‖(E₁.perturb (Real.sqrt a) a).oddTransform.fieldHom f-
      (E₂.perturb (Real.sqrt a) a).oddTransform.fieldHom f‖) zeroFilter (𝓝 0) := by
  obtain ⟨F,hF⟩ : ∃ F : ℝ → ℝ,∀ r,F r=‖(E₁.perturb (Real.sqrt r) r).oddTransform.fieldHom f-
      (E₂.perturb (Real.sqrt r) r).oddTransform.fieldHom f‖ := ⟨_,fun _ => rfl⟩
  have h₃ : Tendsto (fun α : {α : ℝ // 0<α} => F α.val) (comap Subtype.val (𝓝 0)) (𝓝 0) :=
    (Diagonalization.tendsto_fieldHom_perturbation E₁ E₂ hp t ht hd (fun α => Real.sqrt α.val)
      (fun α => Real.sqrt_pos.mpr α.property) f).congr fun α => (hF α.val).symm
  have h₄ : Tendsto (fun a : Time => (⟨a.val,a.property.1⟩ : {α : ℝ // 0<α})) zeroFilter
      (comap Subtype.val (𝓝 (0:ℝ))) :=
    tendsto_comap_iff.mpr (show Tendsto (fun a : Time => (a:ℝ)) zeroFilter (𝓝 0) from
      tendsto_comap)
  have h₅ : Tendsto (fun a : Time => F a.val) zeroFilter (𝓝 0) := h₃.comp h₄
  exact h₅.congr fun a => hF a.val

theorem tendsto_movedField (hA : h.Adapted A) (g : G) (P : FiniteAffineStage H) (f : C₀(ℝ,ℂ)) :
    Tendsto (fun a : Time => ‖movedField hA g P a f-
      (normalData h (finiteAffineMove A g P) (positiveTime a)).oddTransform.fieldHom f‖)
      zeroFilter (𝓝 0) :=
  Exists.elim (movedWeight_perturbation hA g P) fun t ht =>
    tendsto_perturb_time (movedWeight hA g P) (normalWeight h (finiteAffineMove A g P))
      (normalWeight_nonneg h P) t ht.1 ht.2 f

end Bost.Amenable.HigsonKasparov
