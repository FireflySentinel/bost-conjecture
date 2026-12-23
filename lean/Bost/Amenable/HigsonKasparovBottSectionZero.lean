module

public import Bost.Amenable.HigsonKasparovGaussianSpinOdd
public import Bost.Amenable.HigsonKasparovGaussianGenerators

@[expose] public noncomputable section

open Filter Set Topology MeasureTheory ContinuousLinearMap Bost.Analytic
open scoped ZeroAtInfty BoundedContinuousFunction InnerProductSpace

namespace Bost.Amenable.HigsonKasparov

open Deformation

variable {m : ℕ}

local instance bottSectionOrder (m : ℕ) : PartialOrder (DeformationAlgebra (RealVec m)) :=
  CStarAlgebra.spectralOrder _

local instance bottSectionStarOrder (m : ℕ) : StarOrderedRing (DeformationAlgebra (RealVec m)) :=
  CStarAlgebra.spectralOrderedRing _

theorem deformationStageZero_apply
    (z : SuspendedMatrixDeformation (StageMatrixIndex m) (RealVec m)) (x : StageSpace m) :
    deformationStageZero m z x=spinOperatorEquiv m (CStarMatrix.ofMatrix fun i j =>
      evaluationZero (z x.1 i j) (x.2.2,(2*Real.pi)⁻¹ • x.2.1)) := rfl

theorem deformationStageZero_eq_of_entries
    (z : SuspendedMatrixDeformation (StageMatrixIndex m) (RealVec m)) (x : StageSpace m)
    (M : CStarMatrix (StageMatrixIndex m) (StageMatrixIndex m) ℂ)
    (h : ∀ i j,(z x.1 i j).val.1 (x.2.2,(2*Real.pi)⁻¹ • x.2.1)=M i j) :
    deformationStageZero m z x=spinOperatorEquiv m M := by
  refine (deformationStageZero_apply z x).trans (congrArg (spinOperatorEquiv m) ?_)
  exact CStarMatrix.ext h

def zeroAt (p : RealVec m × RealVec m) : DeformationAlgebra (RealVec m) →+ ℂ where
  toFun a := a.val.1 p
  map_zero' := rfl
  map_add' _ _ := rfl

theorem zeroAt_apply (p : RealVec m × RealVec m) (a : DeformationAlgebra (RealVec m)) :
    zeroAt p a=a.val.1 p := rfl

def phaseGaussian (x : StageSpace m) : ℂ := (Real.exp (-(‖x.2.1‖^2+‖x.2.2‖^2)) : ℂ)

theorem positionGaussian_square (x : StageSpace m) :
    positionGaussian x.2.2*positionGaussian x.2.2=(Real.exp (-‖x.2.2‖^2) : ℂ) := by
  change (Real.exp (-(1/2*‖x.2.2‖^2)) : ℂ)*(Real.exp (-(1/2*‖x.2.2‖^2)) : ℂ)=_
  rw [← Complex.ofReal_mul,← Real.exp_add]
  congr 2
  ring

theorem norm_scaled_momentum (v : RealVec m) :
    4*Real.pi^2*‖(2*Real.pi)⁻¹ • v‖^2=‖v‖^2 := by
  rw [norm_smul,Real.norm_of_nonneg (by positivity),mul_pow]
  field_simp [Real.pi_ne_zero]
  ring

theorem momentumGaussian_scaled (x : StageSpace m) :
    momentumGaussian ((2*Real.pi)⁻¹ • x.2.1)=(Real.exp (-‖x.2.1‖^2) : ℂ) := by
  change (Real.exp (-(4*Real.pi^2*‖(2*Real.pi)⁻¹ • x.2.1‖^2)) : ℂ)=_
  rw [norm_scaled_momentum]

theorem phaseGaussian_split (x : StageSpace m) :
    phaseGaussian x=(Real.exp (-‖x.2.2‖^2) : ℂ)*(Real.exp (-‖x.2.1‖^2) : ℂ) := by
  rw [phaseGaussian,← Complex.ofReal_mul,← Real.exp_add,neg_add_rev]

theorem mehlerSection_zero_apply (x : StageSpace m) :
    (mehlerSection (E:=RealVec m)).1 (x.2.2,(2*Real.pi)⁻¹ • x.2.1)=phaseGaussian x := by
  change positionGaussian x.2.2*positionGaussian x.2.2*
    momentumGaussian ((2*Real.pi)⁻¹ • x.2.1)=_
  rw [positionGaussian_square,momentumGaussian_scaled,phaseGaussian_split]

theorem mehlerPositionLinearElement_zero_apply (k : Fin m) (x : StageSpace m) :
    (mehlerPositionLinearElement (PiLp.proj (𝕜:=ℝ) 2 (fun _ : Fin m => ℝ) k)).val.1
      (x.2.2,(2*Real.pi)⁻¹ • x.2.1)=(x.2.2 k : ℂ)*phaseGaussian x := by
  change mehlerPositionLinearSymbol (PiLp.proj (𝕜:=ℝ) 2 (fun _ : Fin m => ℝ) k) x.2.2*
    positionGaussian x.2.2*momentumGaussian ((2*Real.pi)⁻¹ • x.2.1)=_
  have h : mehlerPositionLinearSymbol (PiLp.proj (𝕜:=ℝ) 2 (fun _ : Fin m => ℝ) k) x.2.2=
      (x.2.2 k : ℂ)*positionGaussian x.2.2 := by
    rw [mehlerPositionLinearSymbol,linearGaussianC0_apply,Complex.ofReal_mul]
    rfl
  rw [h,mul_assoc (x.2.2 k : ℂ),mul_assoc (x.2.2 k : ℂ),positionGaussian_square,
    momentumGaussian_scaled,phaseGaussian_split]

theorem mehlerDirectionalElement_zero_apply (k : Fin m) (x : StageSpace m) :
    (mehlerDirectionalElement (EuclideanSpace.single k (1:ℝ))).val.1
      (x.2.2,(2*Real.pi)⁻¹ • x.2.1)=Complex.I*((x.2.1 k : ℂ)*phaseGaussian x) := by
  change evaluationZero (mehlerDirectionalElement (EuclideanSpace.single k (1:ℝ)))
    (x.2.2,(2*Real.pi)⁻¹ • x.2.1)=_
  rw [mehlerDirectionalElement_zero]
  have h : momentumFunctional (EuclideanSpace.single k (1:ℝ)) ((2*Real.pi)⁻¹ • x.2.1)=x.2.1 k := by
    change (2*Real.pi)*⟪EuclideanSpace.single k (1:ℝ),(2*Real.pi)⁻¹ • x.2.1⟫_ℝ=x.2.1 k
    rw [real_inner_smul_right,EuclideanSpace.inner_single_left,map_one,one_mul,← mul_assoc,
      mul_inv_cancel₀ (by positivity : (2*Real.pi:ℝ)≠0),one_mul]
  have hl : mehlerMomentumLinearSymbol (momentumFunctional (EuclideanSpace.single k (1:ℝ)))
      ((2*Real.pi)⁻¹ • x.2.1)=(x.2.1 k : ℂ)*(Real.exp (-‖x.2.1‖^2) : ℂ) := by
    rw [mehlerMomentumLinearSymbol,linearGaussianC0_apply,norm_scaled_momentum,h,
      Complex.ofReal_mul]
  change Complex.I*(positionGaussian x.2.2*positionGaussian x.2.2*
    mehlerMomentumLinearSymbol (momentumFunctional (EuclideanSpace.single k (1:ℝ)))
      ((2*Real.pi)⁻¹ • x.2.1))=_
  rw [positionGaussian_square,hl,phaseGaussian_split]
  ring

theorem suspendedSpinHeat_value (s : ℝ) (i j : StageMatrixIndex m) (p : RealVec m × RealVec m) :
    zeroAt p (suspendedSpinHeat m s i j)=
      gaussianEvenGenerator s*zeroAt p (spinHeatMatrix m i j) := rfl

theorem apply_diagonal_entry {ι D : Type*} [DecidableEq ι] [Zero D] (φ : D → ℂ) (h0 : φ 0=0)
    (f : ι → D) (G : ℂ) (h : ∀ i,φ (f i)=G) (i j : ι) :
    φ (Matrix.diagonal f i j)=G*(1 : Matrix ι ι ℂ) i j := by
  by_cases hij : i=j
  · subst j
    rw [Matrix.diagonal_apply_eq,h,Matrix.one_apply_eq,mul_one]
  · rw [Matrix.diagonal_apply_ne _ hij,Matrix.one_apply_ne hij,h0,mul_zero]

theorem apply_sum_of_add {ι D : Type*} [AddCommMonoid D] (φ : D → ℂ) (h0 : φ 0=0)
    (h : ∀ a b,φ (a+b)=φ a+φ b) (F : ι → D) (t : Finset ι) : φ (∑ k ∈ t,F k)=∑ k ∈ t,φ (F k) :=
  map_sum (⟨⟨φ,h0⟩,h⟩ : D →+ ℂ) F t

theorem zeroAt_weightedMehler (k : ℝ) (x : StageSpace m) :
    zeroAt (x.2.2,(2*Real.pi)⁻¹ • x.2.1) (weightedMehlerElement k)=phaseGaussian x :=
  mehlerSection_zero_apply x

theorem suspendedSpinHeat_zero_entries (i j : StageMatrixIndex m) (x : StageSpace m) :
    zeroAt (x.2.2,(2*Real.pi)⁻¹ • x.2.1) (suspendedSpinHeat m x.1 i j)=
      gaussianEvenGenerator x.1*phaseGaussian x*
        (1 : Matrix (StageMatrixIndex m) (StageMatrixIndex m) ℂ) i j := by
  have h := apply_diagonal_entry (D:=DeformationAlgebra (RealVec m))
    (fun a => a.val.1 (x.2.2,(2*Real.pi)⁻¹ • x.2.1)) rfl
    (fun i : StageMatrixIndex m => weightedMehlerElement ((m:ℝ)-2*i.card)) (phaseGaussian x)
    (fun i => zeroAt_weightedMehler ((m:ℝ)-2*i.card) x) i j
  refine (suspendedSpinHeat_value x.1 i j _).trans ?_
  refine Eq.trans ?_ (mul_assoc _ _ _).symm
  exact congrArg (gaussianEvenGenerator x.1*·) h

theorem deformationStageZero_suspendedSpinHeat_apply (x : StageSpace m) :
    deformationStageZero m (suspendedSpinHeat m) x=
      algebraMap ℂ (SpinOps m) (gaussianEvenGenerator x.1*phaseGaussian x) := by
  refine (deformationStageZero_eq_of_entries (suspendedSpinHeat m) x
    ((gaussianEvenGenerator x.1*phaseGaussian x) •
      CStarMatrix.ofMatrix (1 : Matrix (StageMatrixIndex m) (StageMatrixIndex m) ℂ))
    fun i j => suspendedSpinHeat_zero_entries i j x).trans ?_
  rw [map_smul,show CStarMatrix.ofMatrix (1 : Matrix (StageMatrixIndex m) (StageMatrixIndex m) ℂ)=1
    from rfl,map_one]
  exact (Algebra.algebraMap_eq_smul_one _).symm

theorem bottFunction_gaussianEven_apply (x : StageSpace m) :
    bottFunction gaussianEvenGenerator x=
      algebraMap ℂ (SpinOps m) (gaussianEvenGenerator x.1*phaseGaussian x) := by
  have h : bottSpectralEval x (gaussianEvenGenerator (bottRadius x),
      gaussianEvenGenerator (-bottRadius x))=(Real.exp (-bottRadius x^2) : ℂ) • 1 :=
    spectralPair_gaussianEvenGenerator (bottRadius x) (bottOp x) (isSelfAdjoint_bottOp x)
      (bottOp_sq x)
  have hg : gaussianEvenGenerator x.1*phaseGaussian x=(Real.exp (-bottRadius x^2) : ℂ) := by
    change (Real.exp (-(1*‖x.1‖^2)) : ℂ)*phaseGaussian x=_
    rw [phaseGaussian,← Complex.ofReal_mul,← Real.exp_add,bottRadius_sq,one_mul,Real.norm_eq_abs,
      sq_abs]
    congr 2
    ring
  rw [bottFunction_apply,h,hg,Algebra.algebraMap_eq_smul_one]

theorem deformationStageZero_suspendedSpinHeat :
    deformationStageZero m (suspendedSpinHeat m)=bottFunction gaussianEvenGenerator :=
  ZeroAtInftyContinuousMap.ext fun x =>
    (deformationStageZero_suspendedSpinHeat_apply x).trans (bottFunction_gaussianEven_apply x).symm

theorem spinHeatOddCoordinate_value (k : Fin m) (i j : StageMatrixIndex m)
    (p : RealVec m × RealVec m) :
    zeroAt p (spinHeatOddCoordinate m k i j)=
      spinPositionCoordinate m k i j*zeroAt p
        (mehlerPositionLinearElement (PiLp.proj (𝕜:=ℝ) 2 (fun _ : Fin m => ℝ) k))+
      ((-Complex.I)*spinMomentumCoordinate m k i j)*
        zeroAt p (mehlerDirectionalElement (EuclideanSpace.single k (1:ℝ))) := rfl

theorem zeroAt_mehlerPositionLinear (k : Fin m) (x : StageSpace m) :
    zeroAt (x.2.2,(2*Real.pi)⁻¹ • x.2.1)
      (mehlerPositionLinearElement (PiLp.proj (𝕜:=ℝ) 2 (fun _ : Fin m => ℝ) k))=
      (x.2.2 k : ℂ)*phaseGaussian x :=
  mehlerPositionLinearElement_zero_apply k x

theorem zeroAt_mehlerDirectional (k : Fin m) (x : StageSpace m) :
    zeroAt (x.2.2,(2*Real.pi)⁻¹ • x.2.1) (mehlerDirectionalElement (EuclideanSpace.single k (1:ℝ)))=
      Complex.I*((x.2.1 k : ℂ)*phaseGaussian x) :=
  mehlerDirectionalElement_zero_apply k x

theorem spinHeatOddCoordinate_zero_apply (k : Fin m) (i j : StageMatrixIndex m) (x : StageSpace m) :
    zeroAt (x.2.2,(2*Real.pi)⁻¹ • x.2.1) (spinHeatOddCoordinate m k i j)=
      ((x.2.2 k : ℂ)*spinPositionCoordinate m k i j+
        (x.2.1 k : ℂ)*spinMomentumCoordinate m k i j)*phaseGaussian x := by
  rw [spinHeatOddCoordinate_value,zeroAt_mehlerPositionLinear,zeroAt_mehlerDirectional]
  linear_combination -(spinMomentumCoordinate m k i j*(x.2.1 k : ℂ)*phaseGaussian x)*Complex.I_sq

theorem sum_spinCoordinates (x : StageSpace m) :
    (∑ k : Fin m,((x.2.2 k : ℂ) • clOp (complexPosition 0 (EuclideanSpace.single k (1:ℝ)))+
      (x.2.1 k : ℂ) • clOp (complexPosition (EuclideanSpace.single k (1:ℝ)) 0)))=
      clOp (complexPosition x.2.1 x.2.2) := by
  have h : complexPosition x.2.1 x.2.2=∑ k : Fin m,
      (x.2.2 k • complexPosition 0 (EuclideanSpace.single k (1:ℝ))+
        x.2.1 k • complexPosition (EuclideanSpace.single k (1:ℝ)) 0) := by
    refine PiLp.ext fun j => ?_
    have hs (n : ℕ) (f : Fin n → Vec m) : (∑ k,f k) j=∑ k,f k j := by
      rw [WithLp.ofLp_sum,Finset.sum_apply]
    rw [hs]
    have hterm (k : Fin m) : (x.2.2 k • complexPosition 0 (EuclideanSpace.single k (1:ℝ))+
        x.2.1 k • complexPosition (EuclideanSpace.single k (1:ℝ)) 0) j=
        if j=k then (⟨x.2.2 j,x.2.1 j⟩ : ℂ) else 0 := by
      change (x.2.2 k : ℝ) • (⟨(EuclideanSpace.single k (1:ℝ)) j,(0 : RealVec m) j⟩ : ℂ)+
        (x.2.1 k : ℝ) • (⟨(0 : RealVec m) j,(EuclideanSpace.single k (1:ℝ)) j⟩ : ℂ)=_
      rw [PiLp.single_apply]
      split_ifs with hjk
      · subst k
        apply Complex.ext <;> simp
      · apply Complex.ext <;> simp
    simp only [hterm,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
    rfl
  change _=clOpRealLinear m (complexPosition x.2.1 x.2.2)
  rw [h,map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_add,map_smul,map_smul]
  exact congrArg₂ (· + ·) (ContinuousLinearMap.ext fun _ => Complex.coe_smul _ _)
    (ContinuousLinearMap.ext fun _ => Complex.coe_smul _ _)

theorem suspendedSpinOddHeat_value (s : ℝ) (i j : StageMatrixIndex m)
    (p : RealVec m × RealVec m) :
    zeroAt p (suspendedSpinOddHeat m s i j)=
      gaussianOddGenerator s*((spinOperatorEquiv m).symm (spinParity m) i j*
        zeroAt p (weightedMehlerElement ((m:ℝ)-2*j.card)))+
      gaussianEvenGenerator s*zeroAt p (∑ k : Fin m,weightedDeformationElement
        (spinHeatOddCoordinate m k i j) ((m:ℝ)-2*j.card)) := rfl

def spinOddZeroMatrix (x : StageSpace m) :
    CStarMatrix (StageMatrixIndex m) (StageMatrixIndex m) ℂ :=
  (gaussianOddGenerator x.1*phaseGaussian x) • (spinOperatorEquiv m).symm (spinParity m)+
    (gaussianEvenGenerator x.1*phaseGaussian x) • ∑ k : Fin m,
      ((x.2.2 k : ℂ) • spinPositionCoordinate m k+(x.2.1 k : ℂ) • spinMomentumCoordinate m k)

theorem sum_spinMatrix_apply (x : StageSpace m) (i j : StageMatrixIndex m) :
    (∑ k : Fin m,((x.2.2 k : ℂ) • spinPositionCoordinate m k+
      (x.2.1 k : ℂ) • spinMomentumCoordinate m k)) i j=
      ∑ k : Fin m,((x.2.2 k : ℂ)*spinPositionCoordinate m k i j+
        (x.2.1 k : ℂ)*spinMomentumCoordinate m k i j) := by
  let e : CStarMatrix (StageMatrixIndex m) (StageMatrixIndex m) ℂ →+ ℂ :=
    ⟨⟨fun M => M i j,rfl⟩,fun _ _ => rfl⟩
  change e (∑ k : Fin m,((x.2.2 k : ℂ) • spinPositionCoordinate m k+
    (x.2.1 k : ℂ) • spinMomentumCoordinate m k))=_
  rw [map_sum]
  rfl

theorem suspendedSpinOddHeat_zero_entries (i j : StageMatrixIndex m) (x : StageSpace m) :
    zeroAt (x.2.2,(2*Real.pi)⁻¹ • x.2.1) (suspendedSpinOddHeat m x.1 i j)=
      spinOddZeroMatrix x i j := by
  have hodd (k : Fin m) : zeroAt (x.2.2,(2*Real.pi)⁻¹ • x.2.1)
      (weightedDeformationElement (spinHeatOddCoordinate m k i j) ((m:ℝ)-2*j.card))=
      ((x.2.2 k : ℂ)*spinPositionCoordinate m k i j+
        (x.2.1 k : ℂ)*spinMomentumCoordinate m k i j)*phaseGaussian x :=
    spinHeatOddCoordinate_zero_apply k i j x
  refine (suspendedSpinOddHeat_value x.1 i j _).trans ?_
  have hsum : zeroAt (x.2.2,(2*Real.pi)⁻¹ • x.2.1) (∑ k : Fin m,weightedDeformationElement
      (spinHeatOddCoordinate m k i j) ((m:ℝ)-2*j.card))=
      ∑ k : Fin m,((x.2.2 k : ℂ)*spinPositionCoordinate m k i j+
        (x.2.1 k : ℂ)*spinMomentumCoordinate m k i j)*phaseGaussian x := by
    have h := apply_sum_of_add (D:=DeformationAlgebra (RealVec m))
      (fun a => a.val.1 (x.2.2,(2*Real.pi)⁻¹ • x.2.1)) rfl (fun _ _ => rfl)
      (fun k : Fin m => weightedDeformationElement (spinHeatOddCoordinate m k i j)
        ((m:ℝ)-2*j.card)) Finset.univ
    exact h.trans (Finset.sum_congr rfl fun k _ => hodd k)
  rw [hsum,zeroAt_weightedMehler]
  rw [← Finset.sum_mul,← sum_spinMatrix_apply]
  change _=(gaussianOddGenerator x.1*phaseGaussian x)*(spinOperatorEquiv m).symm (spinParity m) i j+
    (gaussianEvenGenerator x.1*phaseGaussian x)*(∑ k : Fin m,
      ((x.2.2 k : ℂ) • spinPositionCoordinate m k+(x.2.1 k : ℂ) • spinMomentumCoordinate m k)) i j
  ring

theorem spinOperatorEquiv_spinOddZeroMatrix (x : StageSpace m) :
    spinOperatorEquiv m (spinOddZeroMatrix x)=
      (gaussianOddGenerator x.1*phaseGaussian x) • spinParity m+
        (gaussianEvenGenerator x.1*phaseGaussian x) • clOp (complexPosition x.2.1 x.2.2) := by
  have hk : spinOperatorEquiv m (∑ k : Fin m,
      ((x.2.2 k : ℂ) • spinPositionCoordinate m k+(x.2.1 k : ℂ) • spinMomentumCoordinate m k))=
      clOp (complexPosition x.2.1 x.2.2) := by
    rw [map_sum,← sum_spinCoordinates]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_add,map_smul,map_smul,spinPositionCoordinate,spinMomentumCoordinate,
      StarAlgEquiv.apply_symm_apply,StarAlgEquiv.apply_symm_apply]
  rw [spinOddZeroMatrix,map_add,map_smul,map_smul,StarAlgEquiv.apply_symm_apply,hk]

theorem bottFunction_gaussianOdd_apply (x : StageSpace m) :
    bottFunction gaussianOddGenerator x=
      (gaussianOddGenerator x.1*phaseGaussian x) • spinParity m+
        (gaussianEvenGenerator x.1*phaseGaussian x) • clOp (complexPosition x.2.1 x.2.2) := by
  have hb : bottSpectralEval x (gaussianOddGenerator (bottRadius x),
      gaussianOddGenerator (-bottRadius x))=(Real.exp (-bottRadius x^2) : ℂ) • bottOp x :=
    spectralPair_gaussianOddGenerator (bottRadius x) (bottOp x) (isSelfAdjoint_bottOp x)
      (bottOp_sq x)
  have hg : gaussianEvenGenerator x.1*phaseGaussian x=(Real.exp (-bottRadius x^2) : ℂ) := by
    change (Real.exp (-(1*‖x.1‖^2)) : ℂ)*phaseGaussian x=_
    rw [phaseGaussian,← Complex.ofReal_mul,← Real.exp_add,bottRadius_sq,one_mul,Real.norm_eq_abs,
      sq_abs]
    congr 2
    ring
  have ho : gaussianOddGenerator x.1*phaseGaussian x=
      (Real.exp (-bottRadius x^2) : ℂ)*(x.1 : ℂ) := by
    rw [gaussianOddGenerator_apply,mul_assoc,hg,mul_comm]
  rw [bottFunction_apply,hb,hg,ho,bottOp,smul_add,smul_smul]

theorem deformationStageZero_suspendedSpinOddHeat :
    deformationStageZero m (suspendedSpinOddHeat m)=bottFunction gaussianOddGenerator :=
  ZeroAtInftyContinuousMap.ext fun x =>
    ((deformationStageZero_eq_of_entries (suspendedSpinOddHeat m) x (spinOddZeroMatrix x)
      fun i j => suspendedSpinOddHeat_zero_entries i j x).trans
        (spinOperatorEquiv_spinOddZeroMatrix x)).trans (bottFunction_gaussianOdd_apply x).symm

theorem exists_lift_of_generators {K B : Type*} [NonUnitalCStarAlgebra K] [NonUnitalCStarAlgebra B]
    (Ψ : K →⋆ₙₐ[ℂ] B) (hΨ : Function.Injective Ψ) (Φ : C₀(ℝ,ℂ) →⋆ₙₐ[ℂ] B)
    (he : Φ gaussianEvenGenerator ∈ range Ψ) (ho : Φ gaussianOddGenerator ∈ range Ψ) :
    ∃ φ : C₀(ℝ,ℂ) →⋆ₙₐ[ℂ] K,∀ f,Ψ (φ f)=Φ f := by
  have h (f : C₀(ℝ,ℂ)) : Φ f ∈ range Ψ :=
    gaussianFunctionalCalculus_mem Φ (NonUnitalStarAlgHom.range Ψ)
      (OAI.WeakPureInfiniteness.nonUnitalStarHom_isClosed_range Ψ) he ho f
  choose φ hφ using h
  exact ⟨{ toFun := φ
           map_zero' := hΨ (by rw [hφ,map_zero,map_zero])
           map_add' := fun f g => hΨ (by rw [map_add Ψ,hφ,hφ,hφ,map_add])
           map_mul' := fun f g => hΨ (by rw [map_mul Ψ,hφ,hφ,hφ,map_mul])
           map_smul' := fun c f => hΨ (by
             change Ψ (φ (c • f))=Ψ (c • φ f)
             rw [map_smul Ψ,hφ,hφ,map_smul])
           map_star' := fun f => hΨ (by rw [map_star Ψ,hφ,hφ,map_star]) },hφ⟩

def boundedFamilyHom {X K W : Type*} [TopologicalSpace X] [DiscreteTopology X]
    [NonUnitalCStarAlgebra K] [NonUnitalCStarAlgebra W] (p : X → K →⋆ₙₐ[ℂ] W) :
    K →⋆ₙₐ[ℂ] (X →ᵇ W) where
  toFun k := BoundedContinuousFunction.ofNormedAddCommGroup (fun x => p x k)
    continuous_of_discreteTopology ‖k‖ fun x => NonUnitalStarAlgHom.norm_apply_le (p x) k
  map_zero' := BoundedContinuousFunction.ext fun x => map_zero (p x)
  map_add' a b := BoundedContinuousFunction.ext fun x => map_add (p x) a b
  map_mul' a b := BoundedContinuousFunction.ext fun x => map_mul (p x) a b
  map_smul' c a := BoundedContinuousFunction.ext fun x => map_smul (p x) c a
  map_star' a := BoundedContinuousFunction.ext fun x => map_star (p x) a

theorem exists_lift_of_values {X K Z W : Type*} [TopologicalSpace X] [DiscreteTopology X]
    [NonUnitalCStarAlgebra K] [NonUnitalCStarAlgebra Z] [NonUnitalCStarAlgebra W]
    (z : K →⋆ₙₐ[ℂ] Z) (p : X → K →⋆ₙₐ[ℂ] W) (hinj : ∀ k,z k=0 → (∀ x,p x k=0) → k=0)
    (bz : C₀(ℝ,ℂ) →⋆ₙₐ[ℂ] Z) (bp : X → C₀(ℝ,ℂ) →⋆ₙₐ[ℂ] W) (a b : K)
    (haz : z a=bz gaussianEvenGenerator) (hap : ∀ x,p x a=bp x gaussianEvenGenerator)
    (hbz : z b=bz gaussianOddGenerator) (hbp : ∀ x,p x b=bp x gaussianOddGenerator) :
    ∃ φ : C₀(ℝ,ℂ) →⋆ₙₐ[ℂ] K,(∀ f,z (φ f)=bz f) ∧ ∀ x f,p x (φ f)=bp x f := by
  let Ψ : K →⋆ₙₐ[ℂ] Z × (X →ᵇ W) := z.prod (boundedFamilyHom p)
  let Φ : C₀(ℝ,ℂ) →⋆ₙₐ[ℂ] Z × (X →ᵇ W) := bz.prod (boundedFamilyHom bp)
  have hΨ : Function.Injective Ψ := by
    refine (injective_iff_map_eq_zero Ψ).mpr fun k hk => hinj k (congrArg Prod.fst hk) fun x => ?_
    exact congrArg (fun q : Z × (X →ᵇ W) => q.2 x) hk
  obtain ⟨φ,hφ⟩ := exists_lift_of_generators Ψ hΨ Φ
    ⟨a,Prod.ext haz (BoundedContinuousFunction.ext hap)⟩
    ⟨b,Prod.ext hbz (BoundedContinuousFunction.ext hbp)⟩
  exact ⟨φ,fun f => congrArg Prod.fst (hφ f),
    fun x f => congrArg (fun q : Z × (X →ᵇ W) => q.2 x) (hφ f)⟩

end Bost.Amenable.HigsonKasparov
