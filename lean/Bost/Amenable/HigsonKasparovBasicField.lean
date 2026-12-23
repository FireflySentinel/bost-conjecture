module

public import Bost.Amenable.HigsonKasparovBasicBlock
public import Bost.Amenable.HigsonKasparovDirectSumField
public import Bost.Amenable.HigsonKasparovCompressWeight
public import Bost.Amenable.HigsonKasparovDeformationPositive

@[expose] public noncomputable section

open Set Filter Topology ContinuousLinearMap TopologicalSpace
open scoped InnerProductSpace ZeroAtInfty

namespace Bost.Amenable.HigsonKasparov

open FockSpace TensorHilbert Deformation

section Gaussian

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {D : Submodule ℝ H} {h : D →ₗ[ℝ] H} {ι : Type*} (E : Diagonalization D h ι)

theorem gaussianEvenGenerator_value (t : ℝ) :
    gaussianEvenGenerator t=(Real.exp (-(t^2)) : ℂ) := by
  change (Real.exp (-(1*‖t‖^2)) : ℂ)=_
  rw [one_mul,Real.norm_eq_abs,sq_abs]

theorem exp_split_time (a t : ℝ) :
    (Real.exp (-(a+t^2)) : ℂ)=gaussianEvenGenerator t*(Real.exp (-(a+0^2)) : ℂ) := by
  rw [gaussianEvenGenerator_value,← Complex.ofReal_mul,← Real.exp_add]
  congr 2
  ring

theorem fieldHom_even_shift (t : ℝ) :
    E.oddTransform.fieldHom gaussianEvenGenerator t=
      gaussianEvenGenerator t • E.oddTransform.fieldHom gaussianEvenGenerator 0 := by
  refine ContinuousLinearMap.ext_on E.dense_basisVector ?_
  rintro _ ⟨p,rfl⟩
  rw [_root_.smul_apply,Diagonalization.fieldHom_even_basisVector,
    Diagonalization.fieldHom_even_basisVector,smul_smul,exp_split_time]

theorem fieldHom_odd_shift (t : ℝ) :
    E.oddTransform.fieldHom gaussianOddGenerator t=
      gaussianEvenGenerator t • E.oddTransform.fieldHom gaussianOddGenerator 0+
        gaussianOddGenerator t •
          (parity H*E.oddTransform.fieldHom gaussianEvenGenerator 0) := by
  refine ContinuousLinearMap.ext_on E.dense_basisVector ?_
  rintro _ ⟨p,rfl⟩
  have h₁ : (parity H*E.oddTransform.fieldHom gaussianEvenGenerator 0 : Fock H →L[ℂ] Fock H)
      (E.basisVector p)=(Real.exp (-(E.energy (Diagonalization.count p)+0^2)) : ℂ) •
        ((-1:ℂ)^p.fermions • E.basisVector p) := by
    rw [mul_apply_eq_comp,Diagonalization.fieldHom_even_basisVector,map_smul,
      E.parity_basisVector]
  rw [_root_.add_apply,_root_.smul_apply,_root_.smul_apply,h₁,
    Diagonalization.fieldHom_odd_basisVector,Diagonalization.fieldHom_odd_basisVector,
    Complex.ofReal_zero,zero_smul,add_zero,gaussianOddGenerator_apply,exp_split_time]
  module

theorem parity_fieldHom_even (x : ℝ) :
    parity H*E.oddTransform.fieldHom gaussianEvenGenerator x=
      E.oddTransform.fieldHom gaussianEvenGenerator x*parity H := by
  refine ContinuousLinearMap.ext_on E.dense_basisVector ?_
  rintro _ ⟨p,rfl⟩
  rw [mul_apply_eq_comp,mul_apply_eq_comp,Diagonalization.fieldHom_even_basisVector,map_smul,
    E.parity_basisVector,map_smul,Diagonalization.fieldHom_even_basisVector,smul_comm]

end Gaussian

def zeroUnit (n : ℕ) : Diagonalization (⊤ : Submodule ℝ (RealVec n))
    (0 : (⊤ : Submodule ℝ (RealVec n)) →ₗ[ℝ] RealVec n) (Fin n) where
  basis := (EuclideanSpace.basisFun (Fin n) ℝ).toHilbertBasis
  weight _ := 0
  mem _ := trivial
  eigen _ := by rw [LinearMap.zero_apply,zero_smul]
  symmetric x y := by rw [LinearMap.zero_apply,LinearMap.zero_apply,inner_zero_left,inner_zero_right]

theorem fieldHom_zeroUnit (n : ℕ) (a : ℝ) (f : C₀(ℝ,ℂ)) (x : ℝ) :
    ((zeroUnit n).perturb (Real.sqrt a) a).oddTransform.fieldHom f x=
      (stageDirac n a).oddTransform.fieldHom f x := by
  refine ContinuousLinearMap.ext fun ξ => ?_
  have hw : (stageDirac n a).weight=((zeroUnit n).perturb (Real.sqrt a) a).weight := by
    funext i
    change Real.sqrt a=Real.sqrt a*(1+a*0)
    rw [mul_zero,add_zero,mul_one]
  have h := Diagonalization.fieldHom_transport ((zeroUnit n).perturb (Real.sqrt a) a)
    (stageDirac n a) (LinearIsometryEquiv.refl ℝ (RealVec n)) (fun _ => rfl) hw f x ξ
  have h₁ (z : Fock (RealVec n)) :
      secondQuantizationEquiv (LinearIsometryEquiv.refl ℝ (RealVec n)) z=z :=
    secondQuantization_id z
  rw [h₁,h₁] at h
  exact h.symm

namespace CompactWeight

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  (h : CompactWeight H) (V W : Submodule ℝ H) [FiniteDimensional ℝ V]
  [FiniteDimensional ℝ W] (hVW : V ≤ W) (hW : Vᗮ ⊓ W ≤ h.domain) {n : ℕ}
  (U : RealVec n ≃ₗᵢ[ℝ] ↥(Vᗮ ⊓ W))

def sumSplitting : WithLp 2 (Wᗮ × RealVec n) ≃ₗᵢ[ℝ] Vᗮ :=
  (sumEquiv (LinearIsometryEquiv.refl ℝ Wᗮ) U).trans (orthogonalSplit V W hVW).symm

omit [CompleteSpace H] [FiniteDimensional ℝ V] in
theorem coe_sumSplitting (u : Wᗮ) (d : RealVec n) :
    (sumSplitting V W hVW U (WithLp.toLp 2 (u,d)) : H)=(u:H)+(U d : H) := rfl

def sumBasis : HilbertBasis ((h.compress W).Index ⊕ Fin n) ℝ Vᗮ :=
  ⟨(sumSplitting V W hVW U).symm.trans
    ((h.compress W).diagonalization.directSum (zeroUnit n)).basis.repr⟩

omit [FiniteDimensional ℝ V] in
theorem sumBasis_apply (i : (h.compress W).Index ⊕ Fin n) :
    h.sumBasis V W hVW U i=sumSplitting V W hVW U
      (((h.compress W).diagonalization.directSum (zeroUnit n)).basis i) := by
  classical
  rw [← HilbertBasis.repr_symm_single]
  change sumSplitting V W hVW U (((h.compress W).diagonalization.directSum
    (zeroUnit n)).basis.repr.symm (lp.single 2 i 1))=_
  rw [HilbertBasis.repr_symm_single]

omit [FiniteDimensional ℝ V] in
theorem coe_sumBasis_inl (i : (h.compress W).Index) :
    (h.sumBasis V W hVW U (Sum.inl i) : H)=((h.compress W).basis i : H) := by
  rw [sumBasis_apply,Diagonalization.directSum_basis]
  change (sumSplitting V W hVW U (WithLp.toLp 2 ((h.compress W).basis i,0)) : H)=_
  rw [coe_sumSplitting,map_zero,ZeroMemClass.coe_zero,add_zero]

omit [FiniteDimensional ℝ V] in
theorem coe_sumBasis_inr (i : Fin n) : (h.sumBasis V W hVW U (Sum.inr i) : H) ∈ Vᗮ ⊓ W := by
  rw [sumBasis_apply,Diagonalization.directSum_basis]
  change (sumSplitting V W hVW U (WithLp.toLp 2 (0,(zeroUnit n).basis i)) : H) ∈ _
  rw [coe_sumSplitting,ZeroMemClass.coe_zero,zero_add]
  exact SetLike.coe_mem _

def sumDiagonalization : Diagonalization (h.compress V).domain (h.compressedSumWeight V W hW)
    ((h.compress W).Index ⊕ Fin n) where
  basis := h.sumBasis V W hVW U
  weight := Sum.elim (h.compress W).energy fun _ => 0
  mem i := by
    refine (h.mem_compress_domain V _).mpr ?_
    rcases i with i | i
    · rw [coe_sumBasis_inl]
      exact (h.mem_compress_domain W _).mp ((h.compress W).diagonalization.mem i)
    · exact hW (h.coe_sumBasis_inr V W hVW U i)
  eigen i := by
    have key (x : (h.compress V).domain) (hx : (x:Vᗮ)=h.sumBasis V W hVW U i) :
        h.compressedSumWeight V W hW x=
          Sum.elim (h.compress W).energy (fun _ => 0) i • (x:Vᗮ) := by
      rcases i with i | i
      · let u : (h.compress W).domain :=
          ⟨(h.compress W).basis i,(h.compress W).diagonalization.mem i⟩
        have hu : ((x:Vᗮ):H)=((u:Wᗮ):H) := by
          rw [hx]
          exact h.coe_sumBasis_inl V W hVW U i
        have he : (h.compress W).weight u=(h.compress W).energy i • (u:Wᗮ) :=
          (h.compress W).diagonalization.eigen i
        refine Subtype.ext ?_
        rw [h.compressedSumWeight_left V W hVW hW x u hu,he]
        change (h.compress W).energy i • ((u:Wᗮ):H)=(h.compress W).energy i • ((x:Vᗮ):H)
        rw [hu]
      · have hm : ((x:Vᗮ):H) ∈ Vᗮ ⊓ W := by
          rw [hx]
          exact h.coe_sumBasis_inr V W hVW U i
        rw [h.compressedSumWeight_right V W hW x hm]
        exact (zero_smul ℝ (x:Vᗮ)).symm
    exact key _ rfl
  symmetric x y := by
    change ⟪(h.compress V).weight x-h.compressError V W hW x,(y:Vᗮ)⟫_ℝ=
      ⟪(x:Vᗮ),(h.compress V).weight y-h.compressError V W hW y⟫_ℝ
    rw [inner_sub_left,inner_sub_right,(h.compress V).weight_symmetric,
      h.inner_compressError]

theorem sumDiagonalization_weight_nonneg (i : (h.compress W).Index ⊕ Fin n) :
    0 ≤ (h.sumDiagonalization V W hVW hW U).weight i := by
  rcases i with i | i
  · exact (h.compress W).energy_nonneg i
  · exact le_rfl

theorem sumDiagonalization_field (r a : ℝ) (f : C₀(ℝ,ℂ)) (x : ℝ)
    (ξ : Fock (WithLp 2 (Wᗮ × RealVec n))) :
    ((h.sumDiagonalization V W hVW hW U).perturb r a).oddTransform.fieldHom f x
        (secondQuantizationEquiv (sumSplitting V W hVW U) ξ)=
      secondQuantizationEquiv (sumSplitting V W hVW U)
        ((((h.compress W).diagonalization.perturb r a).directSum
          ((zeroUnit n).perturb r a)).oddTransform.fieldHom f x ξ) := by
  rw [← Diagonalization.fieldHom_perturb_directSum]
  exact Diagonalization.fieldHom_transport
    (((h.compress W).diagonalization.directSum (zeroUnit n)).perturb r a)
    ((h.sumDiagonalization V W hVW hW U).perturb r a) (sumSplitting V W hVW U)
    (h.sumBasis_apply V W hVW U) rfl f x ξ

end CompactWeight

end Bost.Amenable.HigsonKasparov
