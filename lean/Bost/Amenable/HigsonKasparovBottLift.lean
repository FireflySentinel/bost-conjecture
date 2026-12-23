module

public import Bost.Amenable.HigsonKasparovDeformationPositive
public import Bost.Amenable.HigsonKasparovGaussianSpinOdd

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology ContinuousLinearMap Bost.Amenable
open scoped InnerProductSpace ZeroAtInfty

namespace Bost.Amenable.HigsonKasparov

open Deformation FockSpace

variable {m : ℕ}

noncomputable local instance bottLiftAddCommMonoid (m : ℕ) :
    AddCommMonoid (DeformationAlgebra (RealVec m)) :=
  (deformationCStar (E:=RealVec m)).toNonUnitalNormedRing.toNonUnitalRing.toNonUnitalNonAssocRing.toNonUnitalNonAssocSemiring.toAddCommMonoid

local instance bottLiftDeformationOrder (m : ℕ) : PartialOrder (DeformationAlgebra (RealVec m)) :=
  CStarAlgebra.spectralOrder _

local instance bottLiftDeformationStarOrder (m : ℕ) :
    StarOrderedRing (DeformationAlgebra (RealVec m)) :=
  CStarAlgebra.spectralOrderedRing _

theorem coeFn_finsetSum_ae {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (f : ι → Lp ℂ 2 μ) (g : ι → α → ℂ) (h : ∀ i,⇑(f i)=ᵐ[μ] g i) (t : Finset ι) :
    ⇑(∑ i ∈ t,f i)=ᵐ[μ] fun x => ∑ i ∈ t,g i x := by
  induction t using Finset.cons_induction with
  | empty =>
    rw [Finset.sum_empty]
    filter_upwards [Lp.coeFn_zero ℂ 2 μ] with x hx
    rw [hx,Finset.sum_empty]
    rfl
  | cons a t ha ih =>
    rw [Finset.sum_cons]
    filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ t,f i),h a,ih] with x h₁ h₂ h₃
    rw [h₁,Pi.add_apply,h₂,h₃,Finset.sum_cons]

theorem suspendedSpinOddHeat_entry_value (a : Time) (s : ℝ) (i K : StageMatrixIndex m)
    (h : Bost.Amenable.L2 m) :
    (suspendedSpinOddHeat m s i K).val.2 a h=
      gaussianOddGenerator s • ((spinOperatorEquiv m).symm (spinParity m) i K •
        (weightedMehlerElement (E:=RealVec m) ((m:ℝ)-2*K.card)).val.2 a h)+
      gaussianEvenGenerator s • (∑ k : Fin m,weightedDeformationElement
        (spinHeatOddCoordinate m k i K) ((m:ℝ)-2*K.card)).val.2 a h :=
  rfl

theorem spinHeatOddCoordinate_value_positive (a : Time) (i K : StageMatrixIndex m) (k : Fin m)
    (h : Bost.Amenable.L2 m) :
    (spinHeatOddCoordinate m k i K).val.2 a h=
      spinPositionCoordinate m k i K •
        (mehlerPositionLinearElement (PiLp.proj (𝕜:=ℝ) 2 (fun _ : Fin m => ℝ) k)).val.2 a h+
      ((-Complex.I)*spinMomentumCoordinate m k i K) •
        (mehlerDirectionalElement (EuclideanSpace.single k (1:ℝ))).val.2 a h :=
  rfl

theorem deformation_sum_value {ι : Type*} (a : Time) (t : Finset ι)
    (f : ι → DeformationAlgebra (RealVec m)) (h : Bost.Amenable.L2 m) :
    (∑ k ∈ t,f k).val.2 a h=∑ k ∈ t,(f k).val.2 a h :=
  map_sum (⟨⟨fun x : DeformationAlgebra (RealVec m) => x.val.2 a h,rfl⟩,fun _ _ => rfl⟩ :
    DeformationAlgebra (RealVec m) →+ Bost.Amenable.L2 m) f t

theorem eval_suspendedSpinOddHeat (a : Time) (s : ℝ) (i K : StageMatrixIndex m)
    (h : Bost.Amenable.L2 m) :
    evaluationTime a (suspendedSpinOddHeat m s i K) h=
      gaussianOddGenerator s • ((spinOperatorEquiv m).symm (spinParity m) i K •
        evaluationTime a (weightedMehlerElement (E:=RealVec m) ((m:ℝ)-2*K.card)) h)+
      gaussianEvenGenerator s • ∑ k : Fin m,heatTimeWeight ((m:ℝ)-2*K.card) a •
        (spinPositionCoordinate m k i K • evaluationTime a
          (mehlerPositionLinearElement (PiLp.proj (𝕜:=ℝ) 2 (fun _ : Fin m => ℝ) k)) h+
        ((-Complex.I)*spinMomentumCoordinate m k i K) •
          evaluationTime a (mehlerDirectionalElement (EuclideanSpace.single k (1:ℝ))) h) := by
  refine (suspendedSpinOddHeat_entry_value a s i K h).trans
    (congrArg (fun y : Bost.Amenable.L2 m => gaussianOddGenerator s •
      ((spinOperatorEquiv m).symm (spinParity m) i K •
        (weightedMehlerElement (E:=RealVec m) ((m:ℝ)-2*K.card)).val.2 a h)+
      gaussianEvenGenerator s • y) ?_)
  refine (deformation_sum_value a _ _ h).trans (Finset.sum_congr rfl fun k _ => ?_)
  exact (congrArg (fun T : Operators (RealVec m) => T h)
    (weightedDeformationElement_positive (spinHeatOddCoordinate m k i K)
      ((m:ℝ)-2*K.card) a)).trans
    (congrArg (fun y : Bost.Amenable.L2 m => heatTimeWeight ((m:ℝ)-2*K.card) a • y)
      (spinHeatOddCoordinate_value_positive a i K k h))

theorem eval_suspendedSpinOddHeat_ae (a : Time) (s : ℝ) (n : Fin m → ℕ)
    (i K : StageMatrixIndex m) :
    ⇑(evaluationTime a (suspendedSpinOddHeat m s i K) (dilatedHermite a n))=ᵐ[volume] fun z =>
      gaussianEvenGenerator s*(Real.exp (-(2*(a:ℝ)*((∑ i,n i : ℕ)+(K.card : ℕ)))) : ℂ)*
        ((s:ℂ)*(if i=K then (-1:ℂ)^K.card else 0)*hermiteRepresentative a n z+
          ∑ k,(((z k : ℝ) : ℂ)*hermiteRepresentative a n z*
              (crv (Schrodinger.cplx (Schrodinger.unit k)) (eK K)+
                anv (Schrodinger.cplx (Schrodinger.unit k)) (eK K)) i+
            ((a:ℝ):ℂ)*fderiv ℝ (hermiteRepresentative a n) z (Schrodinger.unit k)*
              (crv (Schrodinger.cplx (Schrodinger.unit k)) (eK K)-
                anv (Schrodinger.cplx (Schrodinger.unit k)) (eK K)) i)) := by
  let h := dilatedHermite a n
  let M := mehlerSandwich (E:=RealVec m) (heatWidth (a:ℝ)) (heatDecay (a:ℝ)) (heatWidth_pos a)
    (heatDecay_mem a)
  let w := heatTimeWeight ((m:ℝ)-2*K.card) a
  let lam : ℂ := (mehlerEigenvalue a n : ℂ)
  have hw : w*lam=(Real.exp (-(2*(a:ℝ)*((∑ i,n i : ℕ)+(K.card : ℕ)))) : ℂ) := by
    change (Real.exp (((m:ℝ)-2*K.card)*(a:ℝ)) : ℂ)*(mehlerEigenvalue a n : ℂ)=_
    rw [← Complex.ofReal_mul,heat_weight_eigenvalue]
  have hM : M h=lam • h := mehlerSandwich_dilatedHermite a n
  have he : evaluationTime a (weightedMehlerElement (E:=RealVec m) ((m:ℝ)-2*K.card)) h=
      (w*lam) • h := by
    exact eval_weightedMehler_dilatedHermite a _ n
  have hMh : ⇑(M h)=ᵐ[volume] fun z => lam*hermiteRepresentative a n z := by
    rw [hM]
    filter_upwards [Lp.coeFn_smul lam h,dilatedHermite_ae a n] with z h₁ h₂
    rw [h₁,Pi.smul_apply,h₂,smul_eq_mul]
  let P (k : Fin m) := evaluationTime a
    (mehlerPositionLinearElement (PiLp.proj (𝕜:=ℝ) 2 (fun _ : Fin m => ℝ) k)) h
  let D (k : Fin m) := evaluationTime a
    (mehlerDirectionalElement (EuclideanSpace.single k (1:ℝ))) h
  have hP (k : Fin m) : ⇑(P k)=ᵐ[volume] fun z =>
      ((z k : ℝ) : ℂ)*(lam*hermiteRepresentative a n z) := by
    filter_upwards [positionValue_ae a (PiLp.proj (𝕜:=ℝ) 2 (fun _ : Fin m => ℝ) k) h,hMh]
      with z h₁ h₂
    rw [h₁,h₂]
    rfl
  have hD (k : Fin m) : ⇑(D k)=ᵐ[volume] fun z =>
      ((a:ℝ):ℂ)*(lam*fderiv ℝ (hermiteRepresentative a n) z (Schrodinger.unit k)) :=
    directionValue_ae a (EuclideanSpace.single k (1:ℝ)) n
  have hk (k : Fin m) : ⇑(w • (spinPositionCoordinate m k i K • P k+
      ((-Complex.I)*spinMomentumCoordinate m k i K) • D k))=ᵐ[volume] fun z =>
      (w*lam)*(((z k : ℝ) : ℂ)*hermiteRepresentative a n z*
          (crv (Schrodinger.cplx (Schrodinger.unit k)) (eK K)+
            anv (Schrodinger.cplx (Schrodinger.unit k)) (eK K)) i+
        ((a:ℝ):ℂ)*fderiv ℝ (hermiteRepresentative a n) z (Schrodinger.unit k)*
          (crv (Schrodinger.cplx (Schrodinger.unit k)) (eK K)-
            anv (Schrodinger.cplx (Schrodinger.unit k)) (eK K)) i) := by
    rw [spinPosition_entry,spinMomentum_entry]
    filter_upwards [Lp.coeFn_smul w ((crv (Schrodinger.cplx (Schrodinger.unit k)) (eK K)+
          anv (Schrodinger.cplx (Schrodinger.unit k)) (eK K)) i • P k+
        (crv (Schrodinger.cplx (Schrodinger.unit k)) (eK K)-
          anv (Schrodinger.cplx (Schrodinger.unit k)) (eK K)) i • D k),
      Lp.coeFn_add ((crv (Schrodinger.cplx (Schrodinger.unit k)) (eK K)+
          anv (Schrodinger.cplx (Schrodinger.unit k)) (eK K)) i • P k)
        ((crv (Schrodinger.cplx (Schrodinger.unit k)) (eK K)-
          anv (Schrodinger.cplx (Schrodinger.unit k)) (eK K)) i • D k),
      Lp.coeFn_smul ((crv (Schrodinger.cplx (Schrodinger.unit k)) (eK K)+
          anv (Schrodinger.cplx (Schrodinger.unit k)) (eK K)) i) (P k),
      Lp.coeFn_smul ((crv (Schrodinger.cplx (Schrodinger.unit k)) (eK K)-
          anv (Schrodinger.cplx (Schrodinger.unit k)) (eK K)) i) (D k),hP k,hD k]
      with z h₁ h₂ h₃ h₄ h₅ h₆
    rw [h₁,Pi.smul_apply,h₂,Pi.add_apply,h₃,h₄,Pi.smul_apply,Pi.smul_apply,h₅,h₆]
    simp only [smul_eq_mul]
    ring
  have hsum := coeFn_finsetSum_ae _ _ hk Finset.univ
  rw [eval_suspendedSpinOddHeat,he,spinParity_entry,gaussianOddGenerator_apply]
  change ⇑((((s:ℂ)*gaussianEvenGenerator s) • ((if i=K then (-1:ℂ)^K.card else 0) •
      ((w*lam) • h))+gaussianEvenGenerator s • ∑ k,w •
        (spinPositionCoordinate m k i K • P k+
          ((-Complex.I)*spinMomentumCoordinate m k i K) • D k)) : Bost.Amenable.L2 m)=ᵐ[volume] _
  filter_upwards [Lp.coeFn_add (((s:ℂ)*gaussianEvenGenerator s) •
      ((if i=K then (-1:ℂ)^K.card else 0) • ((w*lam) • h)))
      (gaussianEvenGenerator s • ∑ k,w • (spinPositionCoordinate m k i K • P k+
        ((-Complex.I)*spinMomentumCoordinate m k i K) • D k)),
    Lp.coeFn_smul ((s:ℂ)*gaussianEvenGenerator s)
      ((if i=K then (-1:ℂ)^K.card else 0) • ((w*lam) • h)),
    Lp.coeFn_smul (if i=K then (-1:ℂ)^K.card else 0) ((w*lam) • h),Lp.coeFn_smul (w*lam) h,
    Lp.coeFn_smul (gaussianEvenGenerator s) (∑ k,w • (spinPositionCoordinate m k i K • P k+
      ((-Complex.I)*spinMomentumCoordinate m k i K) • D k)),
    dilatedHermite_ae a n,hsum] with z h₁ h₂ h₃ h₄ h₅ h₆ h₇
  rw [h₁,Pi.add_apply,h₂,h₅,Pi.smul_apply,Pi.smul_apply,h₃,Pi.smul_apply,h₄,Pi.smul_apply,h₆,h₇,
    ← Finset.mul_sum,hw]
  simp only [smul_eq_mul]
  ring

theorem shifted_fockVector (a : ℝ) (s : ℝ) (p : Schrodinger.Index m) :
    (((stageDirac m a).shiftedBlock s (Diagonalization.count (fockMode p))
        ⟨Schrodinger.fockVector p,fockVector_mem_block a p⟩) : Fock (RealVec m))=
      (((Schrodinger.weightFactorial p.1)⁻¹ : ℝ) : ℂ) • (stageDirac m a).action (fockMode p)+
        ((s:ℂ)*(-1:ℂ)^p.2.card) • Schrodinger.fockVector p := by
  let E := stageDirac m a
  let b : E.block (Diagonalization.count (fockMode p)) :=
    ⟨E.basisVector (fockMode p),E.basisVector_mem (fockMode p)⟩
  have hv : (⟨Schrodinger.fockVector p,fockVector_mem_block a p⟩ :
      E.block (Diagonalization.count (fockMode p)))=
      (((Schrodinger.weightFactorial p.1)⁻¹ : ℝ) : ℂ) • b :=
    Subtype.ext (fockVector_eq_basisVector p)
  have hb : (E.blockOperator _ b : Fock (RealVec m))=E.action (fockMode p) :=
    E.blockOperator_basisVector (fockMode p)
  have hp : parity (RealVec m) (Schrodinger.fockVector p)=
      (-1:ℂ)^p.2.card • Schrodinger.fockVector p := by
    have h : parity (RealVec m) (E.basisVector (fockMode p))=
        (-1:ℂ)^p.2.card • E.basisVector (fockMode p) := E.parity_basisVector (fockMode p)
    rw [fockVector_eq_basisVector,← stageDirac_basisVector a,map_smul,h,smul_comm]
  change (E.blockOperator _ ⟨Schrodinger.fockVector p,fockVector_mem_block a p⟩ :
      Fock (RealVec m))+(s:ℂ) • parity (RealVec m) (Schrodinger.fockVector p)=_
  rw [hp,hv,map_smul,Submodule.coe_smul,hb,smul_smul]

theorem deformationStagePositive_suspendedSpinOddHeat (a : Time) (s : ℝ) :
    stagePositiveOperator a (suspendedSpinOddHeat m) s=
      (Schrodinger.schrodingerAt m a a.property.1).conjStarAlgEquiv
        ((stageDirac m a).oddTransform.fieldHom gaussianOddGenerator s) := by
  refine ext_schrodingerAt a _ _ fun p => ?_
  let U := Schrodinger.schrodingerAt m a a.property.1
  let c : ℂ := gaussianEvenGenerator s*
    (Real.exp (-(2*(a:ℝ)*((∑ i,p.1 i : ℕ)+(p.2.card : ℕ)))) : ℂ)
  let d : ℂ := (((Schrodinger.weightFactorial p.1)⁻¹ : ℝ) : ℂ)
  let e : ℂ := (s:ℂ)*(-1:ℂ)^p.2.card
  have hr : U.conjStarAlgEquiv ((stageDirac m a).oddTransform.fieldHom gaussianOddGenerator s)
      (U (Schrodinger.fockVector p))=
      c • (d • U ((stageDirac m a).action (fockMode p))+e • U (Schrodinger.fockVector p)) := by
    change U ((stageDirac m a).oddTransform.fieldHom gaussianOddGenerator s
      (U.symm (U (Schrodinger.fockVector p))))=_
    have h := fieldHom_block_odd (stageDirac m a) s (Diagonalization.count (fockMode p))
      ⟨Schrodinger.fockVector p,fockVector_mem_block a p⟩
    rw [U.symm_apply_apply]
    refine (congrArg U h).trans ?_
    rw [map_smul,stage_exp,shifted_fockVector,map_add,map_smul,map_smul]
  refine Eq.trans ?_ hr.symm
  change stagePositiveOperator a (suspendedSpinOddHeat m) s (U (Schrodinger.fockVector p))=_
  have hv : U (Schrodinger.fockVector p)=
      WithLp.toLp 2 (Pi.single p.2 (dilatedHermite a p.1)) := schrodingerAt_fockVector a p
  refine PiLp.ext fun i => ?_
  have hl : (stagePositiveOperator a (suspendedSpinOddHeat m) s (U (Schrodinger.fockVector p))) i=
      evaluationTime a (suspendedSpinOddHeat m s i p.2) (dilatedHermite a p.1) := by
    exact (congrArg (fun y : HS m m => stagePositiveOperator a (suspendedSpinOddHeat m) s y i)
      hv).trans (stagePositiveOperator_component a _ s p.2 i _)
  have hu : U (Schrodinger.fockVector p) i=if i=p.2 then dilatedHermite a p.1 else 0 :=
    schrodingerAt_fockVector_component a p i
  rw [hl,PiLp.smul_apply,PiLp.add_apply,PiLp.smul_apply,PiLp.smul_apply,hu]
  refine Lp.ext ?_
  have hq : ⇑(if i=p.2 then dilatedHermite a p.1 else 0 : Bost.Amenable.L2 m)=ᵐ[volume]
      fun z => if i=p.2 then hermiteRepresentative a p.1 z else 0 := by
    split_ifs
    · exact dilatedHermite_ae a p.1
    · exact Lp.coeFn_zero ℂ 2 volume
  let A : Bost.Amenable.L2 m := (U ((stageDirac m a).action (fockMode p))) i
  let B : Bost.Amenable.L2 m := if i=p.2 then dilatedHermite a p.1 else 0
  change ⇑(evaluationTime a (suspendedSpinOddHeat m s i p.2) (dilatedHermite a p.1))=ᵐ[volume]
    ⇑(c • (d • A+e • B))
  filter_upwards [eval_suspendedSpinOddHeat_ae a s p.1 i p.2,
    schrodingerAt_action_ae a p i,hq,Lp.coeFn_smul c (d • A+e • B),
    Lp.coeFn_add (d • A) (e • B),Lp.coeFn_smul d A,Lp.coeFn_smul e B]
    with z h₁ h₂ h₃ h₄ h₅ h₆ h₇
  change (A : RealVec m → ℂ) z=_ at h₂
  change (B : RealVec m → ℂ) z=_ at h₃
  rw [h₁,h₄,Pi.smul_apply,h₅,Pi.add_apply,h₆,h₇,Pi.smul_apply,Pi.smul_apply,h₂,h₃]
  have hw : (Schrodinger.weightFactorial p.1 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Schrodinger.weightFactorial_ne_zero p.1)
  have hd : d=(Schrodinger.weightFactorial p.1 : ℂ)⁻¹ := Complex.ofReal_inv _
  simp only [smul_eq_mul]
  rw [hd,inv_mul_cancel_left₀ hw]
  change c*_=c*_
  refine congrArg (c*·) ?_
  rw [add_comm]
  refine congrArg _ ?_
  change (s:ℂ)*(if i=p.2 then (-1:ℂ)^p.2.card else 0)*hermiteRepresentative a p.1 z=
    ((s:ℂ)*(-1:ℂ)^p.2.card)*(if i=p.2 then hermiteRepresentative a p.1 z else 0)
  split_ifs
  · rfl
  · rw [mul_zero,zero_mul,mul_zero]

def c0EvalHom {Y B : Type*} [TopologicalSpace Y] [NonUnitalCStarAlgebra B] (s : Y) :
    C₀(Y,B) →⋆ₙₐ[ℂ] B where
  toFun f := f s
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_smul' _ _ := rfl
  map_star' _ := rfl

theorem suspendedMatrix_entry_eq_zero {I A V : Type*} [Fintype I] [DecidableEq I]
    [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] {_ : PartialOrder (V →L[ℂ] V)}
    {_ : StarOrderedRing (V →L[ℂ] V)} (ev : A →⋆ₙₐ[ℂ] (V →L[ℂ] V))
    (k : C₀(ℝ,CStarMatrix I I A)) (s : ℝ) (h : suspendedMatrixOperator ev k s=0) (i j : I) :
    ev (k s i j)=0 :=
  ContinuousLinearMap.ext fun v =>
    (suspendedMatrixOperator_component ev k s j i v).symm.trans
      (congrArg (fun T : Bost.KK.BottDirac.Amp I V →L[ℂ] Bost.KK.BottDirac.Amp I V =>
        T (WithLp.toLp 2 (Pi.single j v)) i) h)

theorem exists_suspendedMatrix_lift {I A V F Z : Type*} [Fintype I] [DecidableEq I]
    [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] {_ : PartialOrder (V →L[ℂ] V)}
    {_ : StarOrderedRing (V →L[ℂ] V)} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] [NonUnitalCStarAlgebra Z] (z : C₀(ℝ,CStarMatrix I I A) →⋆ₙₐ[ℂ] Z)
    (ev : Time → A →⋆ₙₐ[ℂ] (V →L[ℂ] V)) (U : Time → F ≃ₗᵢ[ℂ] Bost.KK.BottDirac.Amp I V)
    (Φ : Time → C₀(ℝ,ℂ) →⋆ₙₐ[ℂ] C₀(ℝ,F →L[ℂ] F)) (bz : C₀(ℝ,ℂ) →⋆ₙₐ[ℂ] Z)
    (x y : C₀(ℝ,CStarMatrix I I A))
    (hzx : z x=bz gaussianEvenGenerator) (hzy : z y=bz gaussianOddGenerator)
    (hpx : ∀ a s,suspendedMatrixOperator (ev a) x s=
      (U a).conjStarAlgEquiv (Φ a gaussianEvenGenerator s))
    (hpy : ∀ a s,suspendedMatrixOperator (ev a) y s=
      (U a).conjStarAlgEquiv (Φ a gaussianOddGenerator s))
    (hsep : ∀ k,z k=0 → (∀ a s,suspendedMatrixOperator (ev a) k s=0) → k=0) :
    ∃ φ : C₀(ℝ,ℂ) →⋆ₙₐ[ℂ] C₀(ℝ,CStarMatrix I I A),(∀ f,z (φ f)=bz f) ∧
      ∀ a f s,suspendedMatrixOperator (ev a) (φ f) s=(U a).conjStarAlgEquiv (Φ a f s) := by
  let : TopologicalSpace (Time × ℝ) := ⊥
  have : DiscreteTopology (Time × ℝ) := ⟨rfl⟩
  obtain ⟨φ,h₀,h₁⟩ := exists_lift_of_values (X:=Time × ℝ) z
    (fun q => (c0EvalHom q.2).comp (suspendedMatrixOperator (ev q.1)))
    (fun k hk h => hsep k hk fun a s => h (a,s)) bz
    (fun q => (U q.1).conjStarAlgEquiv.toStarAlgHom.toNonUnitalStarAlgHom.comp
      ((c0EvalHom q.2).comp (Φ q.1))) x y hzx (fun q => hpx q.1 q.2) hzy (fun q => hpy q.1 q.2)
  exact ⟨φ,h₀,fun a f s => h₁ (a,s) f⟩

theorem deformationStageZero_entry_eq_zero
    (k : SuspendedMatrixDeformation (StageMatrixIndex m) (RealVec m))
    (hz : deformationStageZero m k=0) (s : ℝ) (i j : StageMatrixIndex m) :
    (k s i j).val.1=0 := by
  refine ZeroAtInftyContinuousMap.ext fun q => ?_
  have h : spinOperatorEquiv m (CStarMatrix.ofMatrix fun i j =>
      (k s i j).val.1 (q.1,(2*Real.pi)⁻¹ • ((2*Real.pi) • q.2)))=0 :=
    (deformationStageZero_apply k (s,((2*Real.pi) • q.2,q.1))).symm.trans
      (DFunLike.congr_fun hz (s,((2*Real.pi) • q.2,q.1)))
  have h₁ : (CStarMatrix.ofMatrix fun i j =>
      (k s i j).val.1 (q.1,(2*Real.pi)⁻¹ • ((2*Real.pi) • q.2)) :
        CStarMatrix (StageMatrixIndex m) (StageMatrixIndex m) ℂ)=0 :=
    (spinOperatorEquiv m).injective (h.trans (map_zero (spinOperatorEquiv m)).symm)
  have h₂ := congrArg (fun M : CStarMatrix (StageMatrixIndex m) (StageMatrixIndex m) ℂ => M i j) h₁
  have hq : ((2*Real.pi)⁻¹ • ((2*Real.pi) • q.2 : RealVec m))=q.2 :=
    inv_smul_smul₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero) q.2
  change (k s i j).val.1 (q.1,(2*Real.pi)⁻¹ • ((2*Real.pi) • q.2))=(0:ℂ) at h₂
  rw [hq] at h₂
  exact h₂

theorem eq_zero_of_stage_values
    (k : SuspendedMatrixDeformation (StageMatrixIndex m) (RealVec m))
    (hz : deformationStageZero m k=0) (hp : ∀ (a : Time) (s : ℝ),stagePositiveOperator a k s=0) :
    k=0 := by
  refine ZeroAtInftyContinuousMap.ext fun s => CStarMatrix.ext fun i j => ?_
  refine Subtype.ext (Prod.ext (deformationStageZero_entry_eq_zero k hz s i j) ?_)
  exact BoundedContinuousFunction.ext fun a =>
    suspendedMatrix_entry_eq_zero (evaluationTime (E:=RealVec m) a) k s (hp a s) i j

theorem exists_bottLift (m : ℕ) :
    ∃ φ : C₀(ℝ,ℂ) →⋆ₙₐ[ℂ] SuspendedMatrixDeformation (StageMatrixIndex m) (RealVec m),
      (∀ f,deformationStageZero m (φ f)=bottFunction f) ∧
      ∀ (a : Time) (f : C₀(ℝ,ℂ)) (s : ℝ),stagePositiveOperator a (φ f) s=
        (Schrodinger.schrodingerAt m a a.property.1).conjStarAlgEquiv
          ((stageDirac m a).oddTransform.fieldHom f s) :=
  exists_suspendedMatrix_lift (deformationStageZero m)
    (fun a => evaluationTime (E:=RealVec m) a)
    (fun a => Schrodinger.schrodingerAt m a a.property.1)
    (fun a => (stageDirac m a).oddTransform.fieldHom) (finiteBottMap m) (suspendedSpinHeat m)
    (suspendedSpinOddHeat m) (deformationStageZero_suspendedSpinHeat (m:=m))
    (deformationStageZero_suspendedSpinOddHeat (m:=m))
    (fun a s => deformationStagePositive_suspendedSpinHeat a s)
    (fun a s => deformationStagePositive_suspendedSpinOddHeat a s)
    (fun k hk h => eq_zero_of_stage_values k hk h)

def bottLift (m : ℕ) :
    C₀(ℝ,ℂ) →⋆ₙₐ[ℂ] SuspendedMatrixDeformation (StageMatrixIndex m) (RealVec m) :=
  (exists_bottLift m).choose

theorem deformationStageZero_bottLift (f : C₀(ℝ,ℂ)) :
    deformationStageZero m (bottLift m f)=bottFunction f :=
  (exists_bottLift m).choose_spec.1 f

theorem stagePositiveOperator_bottLift (a : Time) (f : C₀(ℝ,ℂ)) (s : ℝ) :
    stagePositiveOperator a (bottLift m f) s=
      (Schrodinger.schrodingerAt m a a.property.1).conjStarAlgEquiv
        ((stageDirac m a).oddTransform.fieldHom f s) :=
  (exists_bottLift m).choose_spec.2 a f s

end Bost.Amenable.HigsonKasparov
