module

public import Bost.Amenable.HigsonKasparovBasicField
public import Bost.Amenable.HigsonKasparovBasicUnitary

@[expose] public noncomputable section

open Set Filter Topology ContinuousLinearMap TopologicalSpace
open scoped InnerProductSpace ZeroAtInfty

namespace Bost.Amenable.HigsonKasparov

open FockSpace TensorHilbert Deformation

theorem complement_ext {M N F E V ι : Type*} [NormedAddCommGroup M] [InnerProductSpace ℝ M]
    [NormedAddCommGroup N] [InnerProductSpace ℝ N] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℂ V]
    (W : Fock M ≃ₗᵢ[ℂ] TensorFock N F) (e : HilbertBasis ι ℂ (Fock N))
    (L R : TensorFock M E →L[ℂ] V)
    (key : ∀ (j : ι) (d : Fock F) (v : Fock E),
      L (TensorHilbert.pure (W.symm (TensorHilbert.pure (e j) d)) v)=
        R (TensorHilbert.pure (W.symm (TensorHilbert.pure (e j) d)) v)) : L=R := by
  refine ext_pure fun ξ v => ?_
  have h : (L.comp (Schrodinger.pureLeft v)).comp
        W.symm.toLinearIsometry.toContinuousLinearMap=
      (R.comp (Schrodinger.pureLeft v)).comp W.symm.toLinearIsometry.toContinuousLinearMap :=
    ext_leg e fun j d => key j d v
  have h' := DFunLike.congr_fun h (W ξ)
  change L (TensorHilbert.pure (W.symm (W ξ)) v)=R (TensorHilbert.pure (W.symm (W ξ)) v) at h'
  rwa [W.symm_apply_apply] at h'

theorem complementIsometry_secondQuantization {M N F : Type*} [NormedAddCommGroup M]
    [InnerProductSpace ℝ M] [NormedAddCommGroup N] [InnerProductSpace ℝ N]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (ρ : WithLp 2 (N × F) ≃ₗᵢ[ℝ] M)
    (η : Fock (WithLp 2 (N × F))) :
    complementIsometry ρ (secondQuantizationEquiv ρ η)=twist N F (split η) :=
  congrArg (fun z => twist N F (split z))
    ((secondQuantizationEquiv ρ).symm_apply_apply η)

namespace CompactWeight

section Spectral

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  (h : CompactWeight H) (V W : Submodule ℝ H) [FiniteDimensional ℝ V]
  [FiniteDimensional ℝ W] (hVW : V ≤ W) (hW : Vᗮ ⊓ W ≤ h.domain) {n : ℕ}
  (U : RealVec n ≃ₗᵢ[ℝ] ↥(Vᗮ ⊓ W))

def blockSpectral (n : ℕ) (a : ℝ) : C₀(ℝ,ℂ) →⋆ₙₐ[ℂ]
    C₀(ℝ,TensorFock Wᗮ (RealVec n) →L[ℂ] TensorFock Wᗮ (RealVec n)) :=
  (spectralField
    (NonUnitalStarAlgHom.id ℂ (Fock (RealVec n) →L[ℂ] Fock (RealVec n)))
    ((h.compress W).diagonalization.perturb (Real.sqrt a) a).oddTransform.fieldHom
    (fun x => ((h.compress W).diagonalization.perturb (Real.sqrt a) a).eigenBasis x)
    (fun x => ((h.compress W).diagonalization.perturb (Real.sqrt a) a).eigenValue x)
    fun x g j => ((h.compress W).diagonalization.perturb (Real.sqrt a) a).fieldHom_eigenBasis
      x g j).comp (stageDirac n a).oddTransform.fieldHom

omit [FiniteDimensional ℝ V] in
theorem blockSpectral_pure (a : ℝ) (g : C₀(ℝ,ℂ)) (x : ℝ)
    (j : ((h.compress W).diagonalization.perturb (Real.sqrt a) a).EigenIndex)
    (d : Fock (RealVec n)) :
    blockSpectral h W n a g x (TensorHilbert.pure
        (((h.compress W).diagonalization.perturb (Real.sqrt a) a).eigenBasis x j) d)=
      TensorHilbert.pure
        (((h.compress W).diagonalization.perturb (Real.sqrt a) a).eigenBasis x j)
        ((stageDirac n a).oddTransform.fieldHom g
          (((h.compress W).diagonalization.perturb (Real.sqrt a) a).eigenValue x j) d) :=
  spectralOp_pure _ _ _ ((stageDirac n a).oddTransform.fieldHom g) j d

omit [FiniteDimensional ℝ V] in
theorem blockSpectral_even (a : ℝ) (x : ℝ) :
    blockSpectral h W n a gaussianEvenGenerator x=
      tensorOp (((h.compress W).diagonalization.perturb (Real.sqrt a)
          a).oddTransform.fieldHom gaussianEvenGenerator x)
        ((stageDirac n a).oddTransform.fieldHom gaussianEvenGenerator 0) := by
  refine ext_leg (((h.compress W).diagonalization.perturb (Real.sqrt a) a).eigenBasis x)
    fun j d => ?_
  refine (blockSpectral_pure h W a gaussianEvenGenerator x j d).trans ?_
  rw [tensorOp_pure,Diagonalization.fieldHom_eigenBasis,fieldHom_even_shift (stageDirac n a)
      (((h.compress W).diagonalization.perturb (Real.sqrt a) a).eigenValue x j),
    _root_.smul_apply,pure_smul_left,pure_smul_right]

omit [FiniteDimensional ℝ V] in
theorem blockSpectral_odd (a : ℝ) (x : ℝ) :
    blockSpectral h W n a gaussianOddGenerator x=
      tensorOp (((h.compress W).diagonalization.perturb (Real.sqrt a)
            a).oddTransform.fieldHom gaussianOddGenerator x)
          (parity (RealVec n)*(stageDirac n a).oddTransform.fieldHom gaussianEvenGenerator 0)+
        tensorOp (((h.compress W).diagonalization.perturb (Real.sqrt a)
            a).oddTransform.fieldHom gaussianEvenGenerator x)
          ((stageDirac n a).oddTransform.fieldHom gaussianOddGenerator 0) := by
  refine ext_leg (((h.compress W).diagonalization.perturb (Real.sqrt a) a).eigenBasis x)
    fun j d => ?_
  refine (blockSpectral_pure h W a gaussianOddGenerator x j d).trans ?_
  rw [_root_.add_apply,tensorOp_pure,tensorOp_pure,Diagonalization.fieldHom_eigenBasis,
    Diagonalization.fieldHom_eigenBasis,fieldHom_odd_shift (stageDirac n a)
      (((h.compress W).diagonalization.perturb (Real.sqrt a) a).eigenValue x j),
    _root_.add_apply,_root_.smul_apply,_root_.smul_apply]
  simp only [pure_add_right,pure_smul_left,pure_smul_right]
  exact add_comm _ _

omit [FiniteDimensional ℝ V] in
theorem twist_split_sum_even (a : ℝ) (x : ℝ) (η : Fock (WithLp 2 (Wᗮ × RealVec n))) :
    twist Wᗮ (RealVec n) (split
        (((((h.compress W).diagonalization.perturb (Real.sqrt a) a).directSum
          ((zeroUnit n).perturb (Real.sqrt a) a))).oddTransform.fieldHom
            gaussianEvenGenerator x η))=
      tensorOp (((h.compress W).diagonalization.perturb (Real.sqrt a)
          a).oddTransform.fieldHom gaussianEvenGenerator x)
        ((stageDirac n a).oddTransform.fieldHom gaussianEvenGenerator 0)
        (twist Wᗮ (RealVec n) (split η)) := by
  rw [Diagonalization.split_fieldHom_even_left,fieldHom_zeroUnit]
  exact DFunLike.congr_fun (twistOp_tensorOp _ _
    (parity_fieldHom_even ((h.compress W).diagonalization.perturb (Real.sqrt a) a) x)
    (parity_fieldHom_even (stageDirac n a) 0)) (split η)

omit [FiniteDimensional ℝ V] in
theorem twist_split_sum_odd (a : ℝ) (x : ℝ) (η : Fock (WithLp 2 (Wᗮ × RealVec n))) :
    twist Wᗮ (RealVec n) (split
        (((((h.compress W).diagonalization.perturb (Real.sqrt a) a).directSum
          ((zeroUnit n).perturb (Real.sqrt a) a))).oddTransform.fieldHom
            gaussianOddGenerator x η))=
      (tensorOp (((h.compress W).diagonalization.perturb (Real.sqrt a)
            a).oddTransform.fieldHom gaussianOddGenerator x)
          (parity (RealVec n)*(stageDirac n a).oddTransform.fieldHom gaussianEvenGenerator 0)+
        tensorOp (((h.compress W).diagonalization.perturb (Real.sqrt a)
            a).oddTransform.fieldHom gaussianEvenGenerator x)
          ((stageDirac n a).oddTransform.fieldHom gaussianOddGenerator 0))
        (twist Wᗮ (RealVec n) (split η)) := by
  have h₁ := Diagonalization.twist_split_fieldHom_odd
    ((h.compress W).diagonalization.perturb (Real.sqrt a) a)
    ((zeroUnit n).perturb (Real.sqrt a) a) x η
  rw [fieldHom_zeroUnit,fieldHom_zeroUnit] at h₁
  exact h₁

theorem complementIsometry_sum_of (a : ℝ) (f : C₀(ℝ,ℂ)) (x : ℝ)
    (T : TensorFock Wᗮ (RealVec n) →L[ℂ] TensorFock Wᗮ (RealVec n))
    (h₁ : ∀ η : Fock (WithLp 2 (Wᗮ × RealVec n)),twist Wᗮ (RealVec n) (split
        (((((h.compress W).diagonalization.perturb (Real.sqrt a) a).directSum
          ((zeroUnit n).perturb (Real.sqrt a) a))).oddTransform.fieldHom f x η))=
      T (twist Wᗮ (RealVec n) (split η)))
    (ξ : Fock Vᗮ) :
    complementIsometry (sumSplitting V W hVW U)
        (((h.sumDiagonalization V W hVW hW U).perturb (Real.sqrt a) a).oddTransform.fieldHom
          f x ξ)=
      T (complementIsometry (sumSplitting V W hVW U) ξ) := by
  obtain ⟨η,rfl⟩ : ∃ η,secondQuantizationEquiv (sumSplitting V W hVW U) η=ξ :=
    ⟨(secondQuantizationEquiv (sumSplitting V W hVW U)).symm ξ,
      LinearIsometryEquiv.apply_symm_apply _ _⟩
  rw [h.sumDiagonalization_field V W hVW hW U,complementIsometry_secondQuantization,
    complementIsometry_secondQuantization]
  exact h₁ η

def sumConjugate (a : ℝ) : C₀(ℝ,ℂ) →⋆ₙₐ[ℂ]
    C₀(ℝ,TensorFock Wᗮ (RealVec n) →L[ℂ] TensorFock Wᗮ (RealVec n)) :=
  (mapDeformationC0 (complementIsometry
      (sumSplitting V W hVW U)).conjStarAlgEquiv.toStarAlgHom.toNonUnitalStarAlgHom).comp
    ((h.sumDiagonalization V W hVW hW U).perturb (Real.sqrt a) a).oddTransform.fieldHom

theorem sumConjugate_eq_of (a : ℝ) (f : C₀(ℝ,ℂ)) (x : ℝ)
    (T : TensorFock Wᗮ (RealVec n) →L[ℂ] TensorFock Wᗮ (RealVec n))
    (h₁ : ∀ η : Fock (WithLp 2 (Wᗮ × RealVec n)),twist Wᗮ (RealVec n) (split
        (((((h.compress W).diagonalization.perturb (Real.sqrt a) a).directSum
          ((zeroUnit n).perturb (Real.sqrt a) a))).oddTransform.fieldHom f x η))=
      T (twist Wᗮ (RealVec n) (split η))) :
    sumConjugate h V W hVW hW U a f x=T := by
  refine ContinuousLinearMap.ext fun z => ?_
  refine (h.complementIsometry_sum_of V W hVW hW U a f x T h₁
    ((complementIsometry (sumSplitting V W hVW U)).symm z)).trans ?_
  rw [LinearIsometryEquiv.apply_symm_apply]

theorem sumConjugate_eq_blockSpectral (a : ℝ) :
    sumConjugate h V W hVW hW U a=blockSpectral h W n a := by
  refine gaussian_hom_ext _ _ (ZeroAtInftyContinuousMap.ext fun x => ?_)
    (ZeroAtInftyContinuousMap.ext fun x => ?_)
  · exact (h.sumConjugate_eq_of V W hVW hW U a _ x _
      (h.twist_split_sum_even W a x)).trans (h.blockSpectral_even W a x).symm
  · exact (h.sumConjugate_eq_of V W hVW hW U a _ x _
      (h.twist_split_sum_odd W a x)).trans (h.blockSpectral_odd W a x).symm

theorem complementIsometry_sumField (a : ℝ) (g : C₀(ℝ,ℂ)) (x : ℝ) (ξ : Fock Vᗮ) :
    complementIsometry (sumSplitting V W hVW U)
        (((h.sumDiagonalization V W hVW hW U).perturb (Real.sqrt a) a).oddTransform.fieldHom
          g x ξ)=
      blockSpectral h W n a g x (complementIsometry (sumSplitting V W hVW U) ξ) := by
  have he := DFunLike.congr_fun (h.sumConjugate_eq_blockSpectral V W hVW hW U a) g
  have hx := congrArg (fun s => s x (complementIsometry (sumSplitting V W hVW U) ξ)) he
  change complementIsometry (sumSplitting V W hVW U)
      (((h.sumDiagonalization V W hVW hW U).perturb (Real.sqrt a) a).oddTransform.fieldHom g x
        ((complementIsometry (sumSplitting V W hVW U)).symm
          (complementIsometry (sumSplitting V W hVW U) ξ)))=_ at hx
  rwa [LinearIsometryEquiv.symm_apply_apply] at hx

end Spectral

end CompactWeight

end Bost.Amenable.HigsonKasparov
