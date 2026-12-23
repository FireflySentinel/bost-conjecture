module

public import Bost.Amenable.HigsonKasparovDeformationPositiveMehler
public import Bost.Amenable.HigsonKasparovBottSectionZero
public import Bost.Amenable.HigsonKasparovBottMap
public import Bost.Amenable.HigsonKasparovEigenField
public import Bost.Amenable.HigsonKasparovSchrodingerRotation

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology ContinuousLinearMap Bost.Amenable
open scoped InnerProductSpace ZeroAtInfty

namespace Bost.Amenable.HigsonKasparov

open Deformation FockSpace

variable {m : ℕ}

def unitDirac (m : ℕ) : Diagonalization (⊤ : Submodule ℝ (RealVec m))
    (⊤ : Submodule ℝ (RealVec m)).subtype (Fin m) where
  basis := (EuclideanSpace.basisFun (Fin m) ℝ).toHilbertBasis
  weight _ := 1
  mem _ := trivial
  eigen _ := (one_smul ℝ _).symm
  symmetric _ _ := rfl

def stageDirac (m : ℕ) (a : ℝ) : Diagonalization (⊤ : Submodule ℝ (RealVec m))
    (Real.sqrt a • (⊤ : Submodule ℝ (RealVec m)).subtype) (Fin m) where
  basis := (EuclideanSpace.basisFun (Fin m) ℝ).toHilbertBasis
  weight _ := Real.sqrt a
  mem _ := trivial
  eigen _ := rfl
  symmetric x y := by
    change ⟪Real.sqrt a • (x:RealVec m),(y:RealVec m)⟫_ℝ=⟪(x:RealVec m),Real.sqrt a • (y:RealVec m)⟫_ℝ
    rw [real_inner_smul_left,real_inner_smul_right]

theorem unitDirac_basis (i : Fin m) : (unitDirac m).basis i=Schrodinger.unit i :=
  congrFun (EuclideanSpace.basisFun (Fin m) ℝ).coe_toHilbertBasis i |>.trans
    (EuclideanSpace.basisFun_apply (Fin m) ℝ i)

def fockMode (p : Schrodinger.Index m) : Mode (Fin m) :=
  ⟨∑ i,p.1 i,p.2.card,Schrodinger.modes p.1,p.2.orderEmbOfFin rfl⟩

theorem stageDirac_basisVector (a : ℝ) (q : Mode (Fin m)) :
    (stageDirac m a).basisVector q=(unitDirac m).basisVector q := rfl

theorem fockVector_eq_basisVector (p : Schrodinger.Index m) :
    Schrodinger.fockVector p=(((Schrodinger.weightFactorial p.1)⁻¹ : ℝ) : ℂ) •
      (unitDirac m).basisVector (fockMode p) := by
  have h : ((unitDirac m).basis : Fin m → RealVec m)=Schrodinger.unit := funext unitDirac_basis
  rw [Diagonalization.basisVector,h]
  rfl

theorem stageDirac_action (a : ℝ) (q : Mode (Fin m)) :
    (stageDirac m a).action q=(Real.sqrt a : ℂ) • image ⊤
      (LinearMap.id ∘ₗ (⊤ : Submodule ℝ (RealVec m)).subtype) ((unitDirac m).basisMode q) := by
  have h : (stageDirac m a).action q=(Real.sqrt a : ℂ) • (unitDirac m).action q := by
    change (Real.sqrt 2 : ℂ) • (∑ j,(Real.sqrt a : ℂ) • (unitDirac m).basisVector (lowMode q j)+
        ∑ j : Fin q.fermions,((-1:ℂ)^(j:ℕ)*(Real.sqrt a : ℂ)) •
          (unitDirac m).basisVector (raiseMode q j))=
      (Real.sqrt a : ℂ) • ((Real.sqrt 2 : ℂ) •
        (∑ j,((1:ℝ) : ℂ) • (unitDirac m).basisVector (lowMode q j)+
        ∑ j : Fin q.fermions,((-1:ℂ)^(j:ℕ)*((1:ℝ) : ℂ)) •
          (unitDirac m).basisVector (raiseMode q j)))
    rw [smul_comm (Real.sqrt a : ℂ),smul_add (Real.sqrt a : ℂ),Finset.smul_sum,Finset.smul_sum]
    refine congrArg _ (congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ => ?_)
      (Finset.sum_congr rfl fun j _ => ?_))
    · rw [Complex.ofReal_one,one_smul]
    · rw [Complex.ofReal_one,mul_one,smul_smul,mul_comm]
  rw [h,LinearMap.id_comp,(unitDirac m).image_basisMode]

theorem stageDirac_energy {a : ℝ} (ha : 0≤a) (p : Schrodinger.Index m) :
    (stageDirac m a).energy (Diagonalization.count (fockMode p))=
      2*a*((∑ i,p.1 i : ℕ)+(p.2.card : ℕ)) := by
  have hc : Multiset.card (Diagonalization.count (fockMode p))=(∑ i,p.1 i)+p.2.card := by
    change Multiset.card (∑ i,{(fockMode p).boson i}+∑ j,{(fockMode p).fermion j})=_
    rw [Multiset.card_add,Multiset.card_sum,Multiset.card_sum]
    simp only [Multiset.card_singleton,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      smul_eq_mul,mul_one]
    rfl
  change 2*((Diagonalization.count (fockMode p)).map fun _ => (Real.sqrt a)^2).sum=_
  rw [Multiset.map_const',Multiset.sum_replicate,hc,Real.sq_sqrt ha,nsmul_eq_mul,Nat.cast_add]
  ring

universe u v

theorem fieldHom_block {H : Type u} {ι : Type v} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {D : Submodule ℝ H} {h : D →ₗ[ℝ] H} (E : Diagonalization D h ι) (x : ℝ)
    (ν : Multiset ι) (f : C₀(ℝ,ℂ)) (T : E.block ν →ₗ[ℂ] Fock H)
    (hT : ∀ j : Fin (Module.finrank ℂ (E.block ν)),
      f (E.eigenValue x ⟨ν,j⟩) • (E.eigenVector x ⟨ν,j⟩ : Fock H)=T (E.eigenVector x ⟨ν,j⟩))
    (v : E.block ν) : E.oddTransform.fieldHom f x (v : Fock H)=T v := by
  let b := (E.shiftedBlock_symmetric x ν).eigenvectorBasis (n:=Module.finrank ℂ (E.block ν)) rfl
  have he : (E.oddTransform.fieldHom f x).toLinearMap ∘ₗ (E.block ν).subtype=T := by
    refine b.toBasis.ext fun j => ?_
    rw [b.coe_toBasis]
    have h₁ := E.fieldHom_eigenBasis x f ⟨ν,j⟩
    rw [E.eigenBasis_apply] at h₁
    exact h₁.trans (hT j)
  exact LinearMap.congr_fun he v

theorem fieldHom_block_even {H : Type u} {ι : Type v} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {D : Submodule ℝ H} {h : D →ₗ[ℝ] H}
    (E : Diagonalization D h ι) (x : ℝ) (ν : Multiset ι) (v : E.block ν) :
    E.oddTransform.fieldHom gaussianEvenGenerator x (v : Fock H)=
      (Real.exp (-(E.energy ν+x^2)) : ℂ) • (v : Fock H) := by
  refine fieldHom_block E x ν _ ((Real.exp (-(E.energy ν+x^2)) : ℂ) • (E.block ν).subtype)
    (fun j => ?_) v
  have he : gaussianEvenGenerator (E.eigenValue x ⟨ν,j⟩)=
      (Real.exp (-(E.energy ν+x^2)) : ℂ) := by
    change (Real.exp (-(1*‖E.eigenValue x ⟨ν,j⟩‖^2)) : ℂ)=_
    rw [one_mul,Real.norm_eq_abs,sq_abs,E.eigenValue_sq]
  rw [he]
  rfl

theorem fieldHom_block_odd {H : Type u} {ι : Type v} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {D : Submodule ℝ H} {h : D →ₗ[ℝ] H}
    (E : Diagonalization D h ι) (x : ℝ) (ν : Multiset ι) (v : E.block ν) :
    E.oddTransform.fieldHom gaussianOddGenerator x (v : Fock H)=
      (Real.exp (-(E.energy ν+x^2)) : ℂ) • (E.shiftedBlock x ν v : Fock H) := by
  refine fieldHom_block E x ν _ ((Real.exp (-(E.energy ν+x^2)) : ℂ) •
    ((E.block ν).subtype ∘ₗ (E.shiftedBlock x ν).toLinearMap)) (fun j => ?_) v
  have he : gaussianOddGenerator (E.eigenValue x ⟨ν,j⟩)=
      (Real.exp (-(E.energy ν+x^2)) : ℂ)*(E.eigenValue x ⟨ν,j⟩ : ℂ) := by
    rw [gaussianOddGenerator_apply,mul_comm]
    congr 1
    change (Real.exp (-(1*‖E.eigenValue x ⟨ν,j⟩‖^2)) : ℂ)=_
    rw [one_mul,Real.norm_eq_abs,sq_abs,E.eigenValue_sq]
  rw [he,mul_smul]
  change _=(Real.exp (-(E.energy ν+x^2)) : ℂ) •
    (E.shiftedBlock x ν (E.eigenVector x ⟨ν,j⟩) : Fock H)
  rw [E.shiftedBlock_eigenVector x ⟨ν,j⟩]
  rfl

theorem spinOperatorEquiv_symm_entry (T : SpinOps m) (i j : StageMatrixIndex m) :
    (spinOperatorEquiv m).symm T i j=T (eK j) i := by
  have h (M : CStarMatrix (StageMatrixIndex m) (StageMatrixIndex m) ℂ) :
      spinOperatorEquiv m M (eK j) i=M i j := by
    change (Matrix.toEuclideanCLM (𝕜:=ℂ) (CStarMatrix.ofMatrixStarAlgEquiv.symm M)
      (EuclideanSpace.single j 1)).ofLp i=M i j
    rw [Matrix.ofLp_toEuclideanCLM,PiLp.ofLp_single,Matrix.mulVec_single_one]
    rfl
  rw [← h ((spinOperatorEquiv m).symm T),StarAlgEquiv.apply_symm_apply]

local instance positiveDeformationOrder (m : ℕ) : PartialOrder (DeformationAlgebra (RealVec m)) :=
  CStarAlgebra.spectralOrder _

local instance positiveDeformationStarOrder (m : ℕ) :
    StarOrderedRing (DeformationAlgebra (RealVec m)) :=
  CStarAlgebra.spectralOrderedRing _

theorem suspendedMatrixOperator_component {I A V : Type*}
    [Fintype I] [DecidableEq I] [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    [PartialOrder (V →L[ℂ] V)] [StarOrderedRing (V →L[ℂ] V)] (ev : A →⋆ₙₐ[ℂ] (V →L[ℂ] V))
    (x : C₀(ℝ,CStarMatrix I I A)) (s : ℝ) (K i : I) (h : V) :
    (suspendedMatrixOperator ev x s (WithLp.toLp 2 (Pi.single K h))) i=ev (x s i K) h := by
  change (Bost.KK.BottDirac.opMatrix (𝕜:=ℂ) fun i j => ev (x s i j))
    (WithLp.toLp 2 (Pi.single K h)) i=_
  rw [Bost.KK.BottDirac.opMatrix_apply,Finset.sum_eq_single K]
  · change ev (x s i K) ((Pi.single K h : I → V) K)=_
    rw [Pi.single_eq_same]
  · intro j _ hj
    change ev (x s i j) ((Pi.single K h : I → V) j)=0
    rw [Pi.single_eq_of_ne hj,map_zero]
  · intro hK
    exact absurd (Finset.mem_univ K) hK

def stagePositiveOperator (a : Time)
    (x : SuspendedMatrixDeformation (StageMatrixIndex m) (RealVec m)) (s : ℝ) :
    HS m m →L[ℂ] HS m m :=
  deformationStagePositive m a x s

theorem stagePositiveOperator_component (a : Time)
    (x : SuspendedMatrixDeformation (StageMatrixIndex m) (RealVec m)) (s : ℝ)
    (K i : StageMatrixIndex m) (h : Bost.Amenable.L2 m) :
    (stagePositiveOperator a x s (WithLp.toLp 2 (Pi.single K h))) i=
      evaluationTime a (x s i K) h :=
  suspendedMatrixOperator_component (evaluationTime (E:=RealVec m) a) x s K i h

theorem schrodingerAt_fockVector_component (a : Time) (p : Schrodinger.Index m)
    (i : StageMatrixIndex m) :
    (Schrodinger.schrodingerAt m a a.property.1 (Schrodinger.fockVector p)) i=
      if i=p.2 then dilatedHermite a p.1 else 0 := by
  change Schrodinger.dilation (Real.sqrt (a:ℝ))⁻¹ (dilationScale_ne_zero a)
    ((Schrodinger.schrodinger m (Schrodinger.fockVector p)) i)=_
  rw [Schrodinger.schrodinger_fockVector,Schrodinger.targetVector_apply]
  split_ifs
  · rfl
  · rw [map_zero]

theorem schrodingerAt_fockVector (a : Time) (p : Schrodinger.Index m) :
    Schrodinger.schrodingerAt m a a.property.1 (Schrodinger.fockVector p)=
      WithLp.toLp 2 (Pi.single p.2 (dilatedHermite a p.1)) := by
  refine PiLp.ext fun i => ?_
  rw [schrodingerAt_fockVector_component]
  change _=(Pi.single p.2 (dilatedHermite a p.1) : StageMatrixIndex m → Bost.Amenable.L2 m) i
  rw [Pi.single_apply]

theorem ext_schrodingerAt (a : Time) (A B : HS m m →L[ℂ] HS m m)
    (h : ∀ p : Schrodinger.Index m,
      A (Schrodinger.schrodingerAt m a a.property.1 (Schrodinger.fockVector p))=
      B (Schrodinger.schrodingerAt m a a.property.1 (Schrodinger.fockVector p))) : A=B := by
  let U := Schrodinger.schrodingerAt m a a.property.1
  let T := U.toContinuousLinearEquiv.toContinuousLinearMap
  have he : A.comp T=B.comp T := by
    refine ContinuousLinearMap.ext_on Schrodinger.dense_span_fockVector ?_
    rintro _ ⟨p,rfl⟩
    exact h p
  refine ContinuousLinearMap.ext fun v => ?_
  have hv := DFunLike.congr_fun he (U.symm v)
  change A (U (U.symm v))=B (U (U.symm v)) at hv
  rwa [U.apply_symm_apply] at hv

theorem eval_weightedMehler_dilatedHermite (a : Time) (k : ℝ) (n : Fin m → ℕ) :
    evaluationTime a (weightedMehlerElement (E:=RealVec m) k) (dilatedHermite a n)=
      (Real.exp (k*(a:ℝ))*mehlerEigenvalue a n : ℂ) • dilatedHermite a n := by
  rw [weightedMehlerElement_positive]
  change heatTimeWeight k a • mehlerSandwich (heatWidth (a:ℝ)) (heatDecay (a:ℝ)) (heatWidth_pos a)
    (heatDecay_mem a) (dilatedHermite a n)=_
  rw [mehlerSandwich_dilatedHermite,smul_smul]
  rfl

theorem heat_weight_eigenvalue (a : Time) (n : Fin m → ℕ) (K : StageMatrixIndex m) :
    Real.exp (((m:ℝ)-2*K.card)*(a:ℝ))*mehlerEigenvalue a n=
      Real.exp (-(2*(a:ℝ)*((∑ i,n i : ℕ)+(K.card : ℕ)))) := by
  rw [mehlerEigenvalue,heatDecay,← Real.exp_nat_mul,← Real.exp_add,← Real.exp_add]
  congr 1
  ring

theorem stage_exp (a : Time) (p : Schrodinger.Index m) (s : ℝ) :
    (Real.exp (-((stageDirac m a).energy (Diagonalization.count (fockMode p))+s^2)) : ℂ)=
      gaussianEvenGenerator s*
        (Real.exp (-(2*(a:ℝ)*((∑ i,p.1 i : ℕ)+(p.2.card : ℕ)))) : ℂ) := by
  change _=(Real.exp (-(1*‖s‖^2)) : ℂ)*_
  rw [← Complex.ofReal_mul,← Real.exp_add,stageDirac_energy a.property.1.le,one_mul,
    Real.norm_eq_abs,sq_abs]
  congr 2
  ring

theorem fockVector_mem_block (a : ℝ) (p : Schrodinger.Index m) :
    Schrodinger.fockVector p ∈ (stageDirac m a).block (Diagonalization.count (fockMode p)) := by
  rw [fockVector_eq_basisVector,← stageDirac_basisVector a]
  exact Submodule.smul_mem _ _ ((stageDirac m a).basisVector_mem (fockMode p))

theorem scalarCoefficientSection_entry {I A : Type*} [Fintype I] [DecidableEq I]
    [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] (g : C₀(ℝ,ℂ))
    (M : CStarMatrix I I A) (s : ℝ) (i K : I) :
    Bost.Analytic.scalarCoefficientSection g M s i K=g s • M i K :=
  rfl

theorem suspendedSpinHeat_entry (s : ℝ) (i K : StageMatrixIndex m) :
    suspendedSpinHeat m s i K=gaussianEvenGenerator s •
      if i=K then weightedMehlerElement (E:=RealVec m) ((m:ℝ)-2*i.card) else 0 := by
  rw [suspendedSpinHeat,scalarCoefficientSection_entry]
  exact congrArg (gaussianEvenGenerator s • ·) (Matrix.diagonal_apply _ i K)

theorem deformationStagePositive_suspendedSpinHeat (a : Time) (s : ℝ) :
    stagePositiveOperator a (suspendedSpinHeat m) s=
      (Schrodinger.schrodingerAt m a a.property.1).conjStarAlgEquiv
        ((stageDirac m a).oddTransform.fieldHom gaussianEvenGenerator s) := by
  refine ext_schrodingerAt a _ _ fun p => ?_
  let U := Schrodinger.schrodingerAt m a a.property.1
  have hr : U.conjStarAlgEquiv ((stageDirac m a).oddTransform.fieldHom gaussianEvenGenerator s)
      (U (Schrodinger.fockVector p))=
      (gaussianEvenGenerator s*
        (Real.exp (-(2*(a:ℝ)*((∑ i,p.1 i : ℕ)+(p.2.card : ℕ)))) : ℂ)) •
          U (Schrodinger.fockVector p) := by
    change U ((stageDirac m a).oddTransform.fieldHom gaussianEvenGenerator s
      (U.symm (U (Schrodinger.fockVector p))))=_
    have h := fieldHom_block_even (stageDirac m a) s (Diagonalization.count (fockMode p))
      ⟨Schrodinger.fockVector p,fockVector_mem_block a p⟩
    rw [U.symm_apply_apply]
    refine (congrArg U h).trans ?_
    rw [map_smul,stage_exp]
  refine Eq.trans ?_ hr.symm
  change stagePositiveOperator a (suspendedSpinHeat m) s (U (Schrodinger.fockVector p))=_
  rw [schrodingerAt_fockVector]
  refine PiLp.ext fun i => ?_
  rw [stagePositiveOperator_component,suspendedSpinHeat_entry]
  change _=(gaussianEvenGenerator s*
      (Real.exp (-(2*(a:ℝ)*((∑ i,p.1 i : ℕ)+(p.2.card : ℕ)))) : ℂ)) •
        (Pi.single p.2 (dilatedHermite a p.1) : StageMatrixIndex m → Bost.Amenable.L2 m) i
  rw [map_smul,smul_apply]
  by_cases hi : i=p.2
  · subst hi
    rw [ite_eq_left rfl,Pi.single_eq_same,eval_weightedMehler_dilatedHermite,smul_smul,
      ← Complex.ofReal_mul,heat_weight_eigenvalue]
  · rw [ite_eq_right hi,Pi.single_eq_of_ne hi,map_zero,zero_apply,smul_zero,smul_zero]

theorem complexPosition_momentum_unit (k : Fin m) :
    complexPosition (EuclideanSpace.single k (1:ℝ)) 0=
      Complex.I • Schrodinger.cplx (Schrodinger.unit k) := by
  refine PiLp.ext fun j => ?_
  change (⟨(0 : RealVec m) j,(EuclideanSpace.single k (1:ℝ)) j⟩ : ℂ)=
    Complex.I*⟨(EuclideanSpace.single k (1:ℝ)) j,(0 : RealVec m) j⟩
  apply Complex.ext <;> simp

theorem spinPosition_entry (k : Fin m) (i K : StageMatrixIndex m) :
    spinPositionCoordinate m k i K=
      (crv (Schrodinger.cplx (Schrodinger.unit k)) (eK K)+
        anv (Schrodinger.cplx (Schrodinger.unit k)) (eK K)) i := by
  rw [spinPositionCoordinate,spinOperatorEquiv_symm_entry]
  rfl

theorem spinMomentum_entry (k : Fin m) (i K : StageMatrixIndex m) :
    (-Complex.I)*spinMomentumCoordinate m k i K=
      (crv (Schrodinger.cplx (Schrodinger.unit k)) (eK K)-
        anv (Schrodinger.cplx (Schrodinger.unit k)) (eK K)) i := by
  have ha (v : Vec m) : anv (Complex.I • v)=(-Complex.I) • anv v := by
    simp only [anv,PiLp.smul_apply,smul_eq_mul,map_mul,Complex.conj_I,Finset.smul_sum,smul_smul]
  have h : clOp (complexPosition (EuclideanSpace.single k (1:ℝ)) 0) (eK K)=
      Complex.I • (crv (Schrodinger.cplx (Schrodinger.unit k)) (eK K)-
        anv (Schrodinger.cplx (Schrodinger.unit k)) (eK K)) := by
    change crv (complexPosition (EuclideanSpace.single k (1:ℝ)) 0) (eK K)+
      anv (complexPosition (EuclideanSpace.single k (1:ℝ)) 0) (eK K)=_
    rw [complexPosition_momentum_unit,map_smul,ha,LinearMap.smul_apply,LinearMap.smul_apply,
      neg_smul,smul_sub,sub_eq_add_neg]
  rw [spinMomentumCoordinate,spinOperatorEquiv_symm_entry,h,PiLp.smul_apply,smul_eq_mul,
    ← mul_assoc,neg_mul,Complex.I_mul_I,neg_neg,one_mul]

theorem spinParity_entry (i K : StageMatrixIndex m) :
    (spinOperatorEquiv m).symm (spinParity m) i K=if i=K then (-1:ℂ)^K.card else 0 := by
  have h : spinParity m (eK K)=(-1:ℂ)^K.card • eK K := by
    change par m (eK K)=_
    rw [← fb_apply,par,Module.Basis.constr_basis,fb_apply]
  rw [spinOperatorEquiv_symm_entry,h,PiLp.smul_apply,eK,PiLp.single_apply,smul_eq_mul]
  split_ifs
  · rw [mul_one]
  · rw [mul_zero]

theorem diracDiff_scalar (α : ℝ) (H : RealVec m → ℂ) (hH : Differentiable ℝ H)
    (e : Bost.Amenable.Fock m) (x : RealVec m) (i : StageMatrixIndex m) :
    Schrodinger.diracDiff LinearMap.id α (fun y => H y • e) x i=
      ∑ k,(((x k : ℝ) : ℂ)*H x*
          (crv (Schrodinger.cplx (Schrodinger.unit k)) e+
            anv (Schrodinger.cplx (Schrodinger.unit k)) e) i+
        (α:ℂ)*fderiv ℝ H x (Schrodinger.unit k)*
          (crv (Schrodinger.cplx (Schrodinger.unit k)) e-
            anv (Schrodinger.cplx (Schrodinger.unit k)) e) i) := by
  rw [Schrodinger.diracDiff,WithLp.ofLp_sum,Finset.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hd : fderiv ℝ (fun y => H y • e) x (Schrodinger.unit k)=
      fderiv ℝ H x (Schrodinger.unit k) • e := by
    rw [fderiv_smul_const (hH x)]
    rfl
  rw [hd,LinearMap.id_apply]
  simp only [map_smul]
  simp only [PiLp.add_apply,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul]
  ring

theorem differentiable_hermiteRepresentative (a : Time) (n : Fin m → ℕ) :
    Differentiable ℝ (hermiteRepresentative a n) := by
  have h : Differentiable ℝ (hermD n) := (Schrodinger.contDiff_hermD n).differentiable (by simp)
  exact (Complex.ofRealCLM.differentiable.comp
    (h.comp (differentiable_id.const_smul (Real.sqrt (a:ℝ))⁻¹))).const_mul _

theorem schrodingerAt_action_ae (a : Time) (p : Schrodinger.Index m) (i : StageMatrixIndex m) :
    ⇑((Schrodinger.schrodingerAt m a a.property.1 ((stageDirac m a).action (fockMode p))) i)
      =ᵐ[volume] fun x => (Schrodinger.weightFactorial p.1 : ℂ)*
        ∑ k,(((x k : ℝ) : ℂ)*hermiteRepresentative a p.1 x*
            (crv (Schrodinger.cplx (Schrodinger.unit k)) (eK p.2)+
              anv (Schrodinger.cplx (Schrodinger.unit k)) (eK p.2)) i+
          ((a:ℝ):ℂ)*fderiv ℝ (hermiteRepresentative a p.1) x (Schrodinger.unit k)*
            (crv (Schrodinger.cplx (Schrodinger.unit k)) (eK p.2)-
              anv (Schrodinger.cplx (Schrodinger.unit k)) (eK p.2)) i) := by
  have h := Schrodinger.schrodingerAt_dirac a.property.1
    (LinearMap.id : RealVec m →ₗ[ℝ] RealVec m) (fun _ _ => rfl)
    ((unitDirac m).basisMode (fockMode p)) i
  have hG : (fun y : RealVec m => ((Real.sqrt (|(Real.sqrt (a:ℝ))⁻¹|^m) : ℝ) : ℂ) •
        ((Schrodinger.bosonFn (fun j => (((unitDirac m).basisMode (fockMode p)).boson j : RealVec m))
          ((Real.sqrt (a:ℝ))⁻¹ • y) : ℂ) •
          Schrodinger.fermionVector
            fun j => (((unitDirac m).basisMode (fockMode p)).fermion j : RealVec m)))=
      fun y => (Schrodinger.weightFactorial p.1 : ℂ) •
        (hermiteRepresentative a p.1 y • eK p.2) := by
    have hb : (fun j => (((unitDirac m).basisMode (fockMode p)).boson j : RealVec m))=
        Schrodinger.unit ∘ Schrodinger.modes p.1 := funext fun j => unitDirac_basis _
    have hf : (fun j => (((unitDirac m).basisMode (fockMode p)).fermion j : RealVec m))=
        Schrodinger.unit ∘ p.2.orderEmbOfFin rfl := funext fun j => unitDirac_basis _
    have hw : Real.sqrt (∏ b,(Schrodinger.occupation (Schrodinger.modes p.1) b).factorial : ℕ)=
        Schrodinger.weightFactorial p.1 := by
      rw [Schrodinger.occupation_modes,Schrodinger.weightFactorial]
    have hv : Schrodinger.fermionVector (Schrodinger.unit ∘ p.2.orderEmbOfFin rfl)=eK p.2 := by
      rw [Schrodinger.fermionVector_strictMono _ (p.2.orderEmbOfFin rfl).strictMono,
        Finset.image_orderEmbOfFin_univ]
    funext y
    change ((Real.sqrt (|(Real.sqrt (a:ℝ))⁻¹|^m) : ℝ) : ℂ) •
        ((Schrodinger.bosonFn (fun j : Fin (∑ i,p.1 i) =>
          (unitDirac m).basis (Schrodinger.modes p.1 j)) ((Real.sqrt (a:ℝ))⁻¹ • y) : ℂ) •
          Schrodinger.fermionVector
            fun j : Fin p.2.card => (unitDirac m).basis (p.2.orderEmbOfFin rfl j))=_
    rw [show (fun j : Fin (∑ i,p.1 i) => (unitDirac m).basis (Schrodinger.modes p.1 j))=
        Schrodinger.unit ∘ Schrodinger.modes p.1 from hb,
      show (fun j : Fin p.2.card => (unitDirac m).basis (p.2.orderEmbOfFin rfl j))=
        Schrodinger.unit ∘ p.2.orderEmbOfFin rfl from hf,
      Schrodinger.bosonFn_unit,hv,Pi.smul_apply,hw,Schrodinger.occupation_modes,smul_eq_mul,
      smul_smul,smul_smul,hermiteRepresentative,dilationConstant,Complex.ofReal_mul]
    exact congrArg (fun c : ℂ => c • eK p.2) (by ring)
  rw [hG] at h
  rw [stageDirac_action]
  filter_upwards [h] with x hx
  rw [hx,Schrodinger.diracDiff_const_smul,PiLp.smul_apply,smul_eq_mul,
    diracDiff_scalar _ _ (differentiable_hermiteRepresentative a p.1)]

end Bost.Amenable.HigsonKasparov
