module
public import Bost.KK.BottConnectionInput
public import Bost.KK.BottWeakConnectionBase
@[expose] public section
noncomputable section
open MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace ENNReal Matrix.Norms.L2Operator ContDiff BoundedContinuousFunction
namespace Bost.KK.BottConnection
open BottDirac BottOscillator BottClifford Amenable
variable (𝕜 : Type) [RCLike 𝕜]
set_option backward.isDefEq.respectTransparency false

def correctionOperator (w : EuclideanSpace 𝕜 Spin) (f : Euc →ᵇ 𝕜) (hf : HasCompactSupport f)
    (hs : ContDiff ℝ ∞ f) (ε : 𝕜) : HS 𝕜 →L[𝕜] ActualSpace 𝕜 :=
  (∑ i : Fin 8, inject 𝕜 (spinMatrixOp 𝕜 (C 𝕜 i) w) (positionBCF 𝕜 f hf i)) +
    (-ε) • ∑ i : Fin 8, (inject 𝕜 w (derivativeBCF 𝕜 f hf hs i)).comp
      (tensorMat 𝕜 (BottClifford.D 𝕜 i) 1)

def correctionValue (w : EuclideanSpace 𝕜 Spin) (f : Euc →ᵇ 𝕜) (hf : HasCompactSupport f)
    (hs : ContDiff ℝ ∞ f) (ε : 𝕜) (u : SpinSC 𝕜) (x : Euc) : SpinSpace 𝕜 :=
  (∑ i : Fin 8, inputValue 𝕜 (spinMatrixOp 𝕜 (C 𝕜 i) w) (positionBCF 𝕜 f hf i) u x) +
    (-ε) • ∑ i : Fin 8, spinTensor 𝕜 (derivativeBCF 𝕜 f hf hs i x •
      spinMatrixOp 𝕜 (BottClifford.D 𝕜 i) (spinValue 𝕜 u x)) w

def spinSCMatrix (B : BottClifford.Mat 𝕜) (u : SpinSC 𝕜) : SpinSC 𝕜 :=
  fun j => ∑ k : Spin, B j k • u k

theorem tensorMat_one_spinEmbed (B : BottClifford.Mat 𝕜) (u : SpinSC 𝕜) :
    tensorMat 𝕜 B 1 (spinEmbed 𝕜 u) = spinEmbed 𝕜 (spinSCMatrix 𝕜 B u) := by
  apply PiLp.ext
  intro j
  simp only [tensorMat_apply,one_apply_eq_self,spinEmbed_apply,spinSCMatrix]
  have h := map_sum (SchwartzMap.toLpCLM 𝕜 𝕜 2 volume) (fun k : Spin => B j k • u k) Finset.univ
  simp only [map_smul] at h
  exact h.symm

theorem spinValue_matrix (B : BottClifford.Mat 𝕜) (u : SpinSC 𝕜) (x : Euc) :
    spinValue 𝕜 (spinSCMatrix 𝕜 B u) x = spinMatrixOp 𝕜 B (spinValue 𝕜 u x) := by
  apply PiLp.ext
  intro j
  simp only [spinValue_apply,spinSCMatrix,spinMatrixOp_apply,sum_apply,smul_apply,smul_eq_mul]

theorem inputValue_ae (w : EuclideanSpace 𝕜 Spin) (f : Euc →ᵇ 𝕜) (u : SpinSC 𝕜) (j : SpinPair) :
    ⇑(inject 𝕜 w f (spinEmbed 𝕜 u) j) =ᵐ[volume] fun x => inputValue 𝕜 w f u x j :=
  (inject_spinEmbed_ae 𝕜 w f u j).trans (ae_of_all _ fun x => (inputValue_apply 𝕜 w f u x j).symm)

theorem correctionOperator_ae (w : EuclideanSpace 𝕜 Spin) (f : Euc →ᵇ 𝕜) (hf : HasCompactSupport f)
    (hs : ContDiff ℝ ∞ f) (ε : 𝕜) (u : SpinSC 𝕜) (j : SpinPair) :
    ⇑(correctionOperator 𝕜 w f hf hs ε (spinEmbed 𝕜 u) j) =ᵐ[volume]
      fun x => correctionValue 𝕜 w f hf hs ε u x j := by
  let a (i : Fin 8) := inject 𝕜 (spinMatrixOp 𝕜 (C 𝕜 i) w) (positionBCF 𝕜 f hf i) (spinEmbed 𝕜 u) j
  let b (i : Fin 8) := inject 𝕜 w (derivativeBCF 𝕜 f hf hs i)
    (tensorMat 𝕜 (BottClifford.D 𝕜 i) 1 (spinEmbed 𝕜 u)) j
  have ha : ⇑(∑ i,a i) =ᵐ[volume] fun x =>
      ∑ i : Fin 8, inputValue 𝕜 (spinMatrixOp 𝕜 (C 𝕜 i) w) (positionBCF 𝕜 f hf i) u x j :=
    (Lp.coeFn_finsetSum _ _).trans (eventuallyEq_sum fun i _ => inputValue_ae 𝕜 _ _ u j)
  have hb : ⇑(∑ i,b i) =ᵐ[volume] fun x =>
      ∑ i : Fin 8, spinTensor 𝕜 (derivativeBCF 𝕜 f hf hs i x •
        spinMatrixOp 𝕜 (BottClifford.D 𝕜 i) (spinValue 𝕜 u x)) w j := by
    apply (Lp.coeFn_finsetSum _ _).trans
    rw [show (fun x => ∑ i : Fin 8, spinTensor 𝕜 (derivativeBCF 𝕜 f hf hs i x •
      spinMatrixOp 𝕜 (BottClifford.D 𝕜 i) (spinValue 𝕜 u x)) w j) =
      ∑ i : Fin 8, fun x => spinTensor 𝕜 (derivativeBCF 𝕜 f hf hs i x •
        spinMatrixOp 𝕜 (BottClifford.D 𝕜 i) (spinValue 𝕜 u x)) w j from by funext x; simp only [Finset.sum_apply]]
    apply eventuallyEq_sum
    intro i _
    change ⇑(b i) =ᵐ[volume] _
    dsimp only [b]
    rw [tensorMat_one_spinEmbed]
    refine (inputValue_ae 𝕜 w (derivativeBCF 𝕜 f hf hs i) (spinSCMatrix 𝕜 (BottClifford.D 𝕜 i) u) j).trans
      (ae_of_all _ fun x => ?_)
    change inputValue 𝕜 w (derivativeBCF 𝕜 f hf hs i) (spinSCMatrix 𝕜 (BottClifford.D 𝕜 i) u) x j = _
    simp only [inputValue,spinTensorCLM_apply,spinValue_matrix]
  have he : correctionOperator 𝕜 w f hf hs ε (spinEmbed 𝕜 u) j = ((∑ i,a i) + (-ε) • (∑ i,b i)) := by
    simp only [correctionOperator,a,b,add_apply,smul_apply,sum_apply,comp_apply,
      WithLp.ofLp_sum,Finset.sum_apply,WithLp.ofLp_add,Pi.add_apply,WithLp.ofLp_smul,Pi.smul_apply]
  rw [he]
  filter_upwards [Lp.coeFn_add (∑ i,a i) ((-ε) • (∑ i,b i)),Lp.coeFn_smul (-ε) (∑ i,b i),ha,hb] with x h h' ha' hb'
  rw [h,Pi.add_apply,h',Pi.smul_apply,ha',hb']
  simp only [correctionValue,WithLp.ofLp_add,Pi.add_apply,WithLp.ofLp_smul,Pi.smul_apply,WithLp.ofLp_sum,Finset.sum_apply]

theorem inputPointB (w : EuclideanSpace 𝕜 Spin) (f : Euc →ᵇ 𝕜) (hf : HasCompactSupport f)
    (hs : ContDiff ℝ ∞ f) (ε : 𝕜) (hw : betaGamma 𝕜 w=ε • w) (u : SpinSC 𝕜) (x : Euc) :
    potential 𝕜 x (inputValue 𝕜 w f u x) +
      ∑ i : Fin 8, Yop 𝕜 i (inputPartial 𝕜 w f (derivativeBCF 𝕜 f hf hs i) u i x) =
      correctionValue 𝕜 w f hf hs ε u x + (-ε) • inputValue 𝕜 w f (spinDeriv 𝕜 u) x := by
  have hp : potential 𝕜 x (inputValue 𝕜 w f u x) =
      ∑ i : Fin 8, inputValue 𝕜 (spinMatrixOp 𝕜 (C 𝕜 i) w) (positionBCF 𝕜 f hf i) u x := by
    rw [potential]
    apply Finset.sum_congr rfl
    intro i _
    rw [Xop_inputValue,RCLike.real_smul_eq_coe_smul (K:=𝕜)]
    change (x i:𝕜) • spinTensorCLM 𝕜 _ (f x • spinValue 𝕜 u x) =
      spinTensorCLM 𝕜 _ (((x i:𝕜)*f x) • spinValue 𝕜 u x)
    rw [← map_smul,smul_smul]
  have hd : (∑ i : Fin 8, Yop 𝕜 i (inputValue 𝕜 w f (spinPartial 𝕜 i u) x)) =
      (-ε) • inputValue 𝕜 w f (spinDeriv 𝕜 u) x := by
    simp_rw [Yop_inputValue 𝕜 w f _ x _ ε hw]
    rw [← Finset.smul_sum,← map_sum,← Finset.smul_sum,← spinValue_deriv]
    rfl
  have hdf : (∑ i : Fin 8, Yop 𝕜 i (inputValue 𝕜 w (derivativeBCF 𝕜 f hf hs i) u x)) =
      (-ε) • ∑ i : Fin 8, spinTensor 𝕜 (derivativeBCF 𝕜 f hf hs i x •
        spinMatrixOp 𝕜 (BottClifford.D 𝕜 i) (spinValue 𝕜 u x)) w := by
    simp_rw [Yop_inputValue 𝕜 w _ u x _ ε hw,← Finset.smul_sum,spinTensorCLM_apply]
  rw [hp]
  simp only [inputPartial,map_add,Finset.sum_add_distrib,hd,hdf,correctionValue]
  abel

end Bost.KK.BottConnection
