module

public import Bost.Amenable.HigsonKasparovEigenField
public import Bost.Amenable.HigsonKasparovCovariant

@[expose] public noncomputable section

open Set ContinuousLinearMap
open scoped InnerProductSpace ZeroAtInfty

namespace Bost.Amenable.HigsonKasparov

open FockSpace

universe u u' v

variable {H : Type u} {H' : Type u'} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] [CompleteSpace H] [CompleteSpace H']
  {D : Submodule ℝ H} {D' : Submodule ℝ H'} {h : D →ₗ[ℝ] H} {h' : D' →ₗ[ℝ] H'} {ι : Type v}

omit [CompleteSpace H] in
theorem eigen_preimage (E : Diagonalization D h ι) (x : ℝ) (j : E.EigenIndex) :
    ∃ u : Fock H,E.root u=(E.eigenVector x j : Fock H) ∧
      E.oddTransform.shifted x u=(E.eigenValue x j : ℂ) • E.oddTransform.root u := by
  let v := E.eigenVector x j
  let s : ℂ := (E.scale j.1 : ℂ)
  have hs : s ≠ 0 := Complex.ofReal_ne_zero.mpr (E.scale_pos j.1).ne'
  let u : Fock H := (s⁻¹ • v : E.block j.1)
  have hr : E.root u=(v:Fock H) := by
    rw [Diagonalization.root,Diagonalization.blockDiagonal_block]
    change ((s • (s⁻¹ • v) : E.block j.1) : Fock H)=_
    rw [smul_inv_smul₀ hs]
  have ht : E.transform u=(E.blockOperator j.1 v : Fock H) := by
    rw [Diagonalization.transform,Diagonalization.blockDiagonal_block]
    change ((s • E.blockOperator j.1 (s⁻¹ • v) : E.block j.1) : Fock H)=_
    rw [map_smul,smul_inv_smul₀ hs]
  refine ⟨u,hr,?_⟩
  change E.transform u+(x:ℂ) • parity H (E.root u)=(E.eigenValue x j : ℂ) • E.root u
  rw [hr,ht]
  exact congrArg Subtype.val (E.shiftedBlock_eigenVector x j)

omit [CompleteSpace H] [CompleteSpace H'] in
theorem fieldHom_transport (E : Diagonalization D h ι) (F : Diagonalization D' h' ι)
    (U : H ≃ₗᵢ[ℝ] H') (hb : ∀ i,F.basis i=U (E.basis i)) (hw : ∀ i,F.weight i=E.weight i)
    (f : C₀(ℝ,ℂ)) (x : ℝ) (a : Fock H) :
    F.oddTransform.fieldHom f x (secondQuantizationEquiv U a)=
      secondQuantizationEquiv U (E.oddTransform.fieldHom f x a) := by
  let Γ := (secondQuantizationEquiv U).toLinearIsometry.toContinuousLinearMap
  have hv (p : Mode ι) : F.basisVector p=secondQuantizationEquiv U (E.basisVector p) := by
    have h : (F.basis : ι → H')=fun i => U (E.basis i) := funext hb
    rw [Diagonalization.basisVector,Diagonalization.basisVector,
      secondQuantizationEquiv_monomial,h]
    rfl
  have ha (p : Mode ι) : F.action p=secondQuantizationEquiv U (E.action p) := by
    simp only [Diagonalization.action,hv,hw,map_smul,map_add,map_sum]
  have hs (ν : Multiset ι) : F.scale ν=E.scale ν := by
    have he : F.energy ν=E.energy ν := by
      unfold Diagonalization.energy
      simp only [hw]
    rw [Diagonalization.scale,Diagonalization.scale,he]
  have hT : F.transform.comp Γ=Γ.comp E.transform := by
    refine ContinuousLinearMap.ext_on E.dense_basisVector ?_
    rintro _ ⟨p,rfl⟩
    change F.transform (secondQuantizationEquiv U (E.basisVector p))=
      secondQuantizationEquiv U (E.transform (E.basisVector p))
    rw [← hv,F.transform_basisVector,E.transform_basisVector,map_smul,ha,hs]
  have hR : F.root.comp Γ=Γ.comp E.root := by
    refine ContinuousLinearMap.ext_on E.dense_basisVector ?_
    rintro _ ⟨p,rfl⟩
    change F.root (secondQuantizationEquiv U (E.basisVector p))=
      secondQuantizationEquiv U (E.root (E.basisVector p))
    rw [← hv,F.root_basisVector,E.root_basisVector,map_smul,← hv,hs]
  have h : (F.oddTransform.fieldHom f x).comp Γ=Γ.comp (E.oddTransform.fieldHom f x) := by
    have hd : Dense (Submodule.span ℂ (range fun j : E.EigenIndex =>
        (E.eigenVector x j : Fock H)) : Set (Fock H)) := by
      have he : (fun j : E.EigenIndex => (E.eigenVector x j : Fock H))=E.eigenBasis x :=
        funext fun j => (E.eigenBasis_apply x j).symm
      rw [he]
      exact Submodule.dense_iff_topologicalClosure_eq_top.mpr (E.eigenBasis x).dense_span
    refine ContinuousLinearMap.ext_on hd ?_
    rintro _ ⟨j,rfl⟩
    obtain ⟨u,hr,hsh⟩ := eigen_preimage E x j
    have hr' : F.oddTransform.root (secondQuantizationEquiv U u)=
        secondQuantizationEquiv U (E.eigenVector x j : Fock H) := by
      change F.root (secondQuantizationEquiv U u)=_
      rw [← hr]
      exact DFunLike.congr_fun hR u
    have hsh' : F.oddTransform.shifted x (secondQuantizationEquiv U u)=
        (E.eigenValue x j : ℂ) • F.oddTransform.root (secondQuantizationEquiv U u) := by
      change F.transform (secondQuantizationEquiv U u)+
        (x:ℂ) • parity H' (F.root (secondQuantizationEquiv U u))=
        (E.eigenValue x j : ℂ) • F.root (secondQuantizationEquiv U u)
      have h₁ : F.transform (secondQuantizationEquiv U u)=
          secondQuantizationEquiv U (E.transform u) := DFunLike.congr_fun hT u
      have h₂ : F.root (secondQuantizationEquiv U u)=
          secondQuantizationEquiv U (E.root u) := DFunLike.congr_fun hR u
      have h₃ : parity H' (secondQuantizationEquiv U (E.root u))=
          secondQuantizationEquiv U (parity H (E.root u)) :=
        (parity_secondQuantization U (E.root u)).symm
      have h₄ : E.transform u+(x:ℂ) • parity H (E.root u)=
          (E.eigenValue x j : ℂ) • E.root u := hsh
      have h₅ := congrArg (secondQuantizationEquiv U) h₄
      rw [map_add,map_smul,map_smul] at h₅
      rw [h₁,h₂,h₃]
      exact h₅
    have hF := F.oddTransform.fieldAt_eigen x (E.eigenValue x j) _ hsh' f
    rw [hr'] at hF
    have hE := E.oddTransform.fieldAt_eigen x (E.eigenValue x j) u hsh f
    change E.oddTransform.fieldAt x f (E.root u)=f (E.eigenValue x j) • E.root u at hE
    rw [hr] at hE
    change F.oddTransform.fieldAt x f (secondQuantizationEquiv U (E.eigenVector x j : Fock H))=
      secondQuantizationEquiv U (E.oddTransform.fieldAt x f (E.eigenVector x j : Fock H))
    rw [hF,hE,map_smul]
  exact DFunLike.congr_fun h a

end Bost.Amenable.HigsonKasparov
