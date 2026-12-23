module
public import Bost.KK.BottConnection
public import Bost.KK.BottDirac.SpinorResolvent
public import Bost.KK.BottDirac.Approx
@[expose] public section
noncomputable section
open scoped InnerProductSpace BoundedContinuousFunction Matrix.Norms.L2Operator ContDiff
open ContinuousLinearMap Set
namespace Bost.KK.BottConnection
open BottDirac BottOscillator BottClifford
variable (𝕜 : Type) [RCLike 𝕜]
set_option backward.isDefEq.respectTransparency false

theorem inject_norm_le (v : EuclideanSpace 𝕜 Spin) (f : Euc →ᵇ 𝕜) :
    ‖inject 𝕜 v f‖ ≤ ‖v‖*‖f‖ := by
  apply opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  intro x
  have hf : ‖rep 𝕜 f x‖ ≤ ‖f‖*‖x‖ :=
    ((rep 𝕜 f).le_opNorm x).trans
      (mul_le_mul_of_nonneg_right ((tensorMat_one_norm 𝕜 _).trans (mulOp_norm f)) (norm_nonneg _))
  have he : ‖inject 𝕜 v f x‖^2 = ‖v‖^2*‖rep 𝕜 f x‖^2 := by
    rw [norm_sq_eq_re_inner (𝕜:=𝕜),inject_inner,inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K]
    rw [← RCLike.ofReal_pow,← RCLike.ofReal_pow,← RCLike.ofReal_mul,RCLike.ofReal_re]
  apply le_of_sq_le_sq _ (by positivity)
  rw [he]
  have hh := pow_le_pow_left₀ (norm_nonneg _) hf 2
  simpa only [mul_pow,mul_assoc] using mul_le_mul_of_nonneg_left hh (sq_nonneg ‖v‖)

def injectCLM (v : EuclideanSpace 𝕜 Spin) : (Euc →ᵇ 𝕜) →L[𝕜] (HS 𝕜 →L[𝕜] ActualSpace 𝕜) :=
  ({toFun := inject 𝕜 v
    map_add' f g := by
      ext1 x; apply PiLp.ext; intro i
      simp only [inject_apply,add_apply,PiLp.add_apply]
      change v i.2 • mulOpCLM (f+g) (x i.1) = _
      rw [map_add,add_apply,smul_add]
      rfl
    map_smul' c f := by
      ext1 x; apply PiLp.ext; intro i
      simp only [inject_apply,smul_apply,PiLp.smul_apply]
      change v i.2 • mulOpCLM (c • f) (x i.1) = _
      rw [map_smul,smul_apply,smul_smul,smul_smul,mul_comm]
      rfl} :
      (Euc →ᵇ 𝕜) →ₗ[𝕜] (HS 𝕜 →L[𝕜] ActualSpace 𝕜)).mkContinuous ‖v‖ (inject_norm_le 𝕜 v)

theorem inject_add_v (v w : EuclideanSpace 𝕜 Spin) (f : Euc →ᵇ 𝕜) :
    inject 𝕜 (v+w) f = inject 𝕜 v f + inject 𝕜 w f := by
  ext1 x; apply PiLp.ext; intro i
  simp only [inject_apply,add_apply,PiLp.add_apply,add_smul]

theorem inject_smul_v (c : 𝕜) (v : EuclideanSpace 𝕜 Spin) (f : Euc →ᵇ 𝕜) :
    inject 𝕜 (c • v) f = c • inject 𝕜 v f := by
  ext1 x; apply PiLp.ext; intro i
  simp only [inject_apply,smul_apply,PiLp.smul_apply,smul_smul,smul_eq_mul]

def betaGamma : EuclideanSpace 𝕜 Spin →L[𝕜] EuclideanSpace 𝕜 Spin :=
  (Matrix.toEuclideanCLM (𝕜:=𝕜) (n:=Spin)).toStarAlgHom (BottMatrix.parity 𝕜)

theorem betaGamma_sq : betaGamma 𝕜 * betaGamma 𝕜 = 1 := by
  rw [betaGamma,← map_mul,BottMatrix.parity_square,map_one]

def connectionDifference (v : EuclideanSpace 𝕜 Spin) (f : Euc →ᵇ 𝕜) :
    HS 𝕜 →L[𝕜] ActualSpace 𝕜 :=
  (inject 𝕜 v f).comp (-BottDirac.F 𝕜) - (actualTransform 𝕜).comp (inject 𝕜 (betaGamma 𝕜 v) f)

theorem connectionDifference_add (v w : EuclideanSpace 𝕜 Spin) (f : Euc →ᵇ 𝕜) :
    connectionDifference 𝕜 (v+w) f = connectionDifference 𝕜 v f + connectionDifference 𝕜 w f := by
  simp only [connectionDifference,map_add,inject_add_v,add_comp,comp_add]
  abel

def connectionDifferenceCLM (v : EuclideanSpace 𝕜 Spin) :
    (Euc →ᵇ 𝕜) →L[𝕜] (HS 𝕜 →L[𝕜] ActualSpace 𝕜) :=
  ((compL 𝕜 (HS 𝕜) (HS 𝕜) (ActualSpace 𝕜)).flip (-BottDirac.F 𝕜)).comp (injectCLM 𝕜 v) -
    (compL 𝕜 (HS 𝕜) (ActualSpace 𝕜) (ActualSpace 𝕜) (actualTransform 𝕜)).comp (injectCLM 𝕜 (betaGamma 𝕜 v))

theorem connectionDifference_continuous (v : EuclideanSpace 𝕜 Spin) : Continuous (connectionDifference 𝕜 v) :=
  (connectionDifferenceCLM 𝕜 v).continuous

theorem compact_smooth_of_homogeneous
    (h : ∀ (v : EuclideanSpace 𝕜 Spin) (f : Euc →ᵇ 𝕜), HasCompactSupport f → ContDiff ℝ ∞ f →
      (betaGamma 𝕜 v = v ∨ betaGamma 𝕜 v = -v) → IsCompactOperator (connectionDifference 𝕜 v f))
    (v : EuclideanSpace 𝕜 Spin) (f : Euc →ᵇ 𝕜) (hf : HasCompactSupport f) (hf' : ContDiff ℝ ∞ f) :
    IsCompactOperator (connectionDifference 𝕜 v f) := by
  let p := (2:𝕜)⁻¹ • (v+betaGamma 𝕜 v)
  let q := (2:𝕜)⁻¹ • (v-betaGamma 𝕜 v)
  have he : betaGamma 𝕜 (betaGamma 𝕜 v) = v := DFunLike.congr_fun (betaGamma_sq 𝕜) v
  have hp : betaGamma 𝕜 p=p := by
    dsimp only [p]
    rw [map_smul,map_add,he,add_comm]
  have hq : betaGamma 𝕜 q=-q := by
    dsimp only [q]
    rw [map_smul,map_sub,he,← smul_neg,neg_sub]
  have hv : v=p+q := by
    dsimp only [p,q]
    rw [← smul_add,show v+betaGamma 𝕜 v+(v-betaGamma 𝕜 v) = (2:𝕜) • v by rw [two_smul]; abel,
      smul_smul,inv_mul_cancel₀ (by norm_num : (2:𝕜) ≠ 0),one_smul]
  rw [hv,connectionDifference_add]
  exact (h p f hf hf' (Or.inl hp)).add (h q f hf hf' (Or.inr hq))

theorem compact_all_of_homogeneous
    (h : ∀ (v : EuclideanSpace 𝕜 Spin) (f : Euc →ᵇ 𝕜), HasCompactSupport f → ContDiff ℝ ∞ f →
      (betaGamma 𝕜 v = v ∨ betaGamma 𝕜 v = -v) → IsCompactOperator (connectionDifference 𝕜 v f))
    (v : EuclideanSpace 𝕜 Spin) (f : Euc →ᵇ 𝕜) (hf : Vanishes f) :
    IsCompactOperator (connectionDifference 𝕜 v f) := by
  let S := {g : Euc →ᵇ 𝕜 | HasCompactSupport g ∧ ContDiff ℝ ∞ g}
  have hS : f ∈ closure S := by
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨g,hg₁,hg₂,hfg⟩ := vanishes_approx f hf (ε/2) (half_pos hε)
    exact ⟨g,⟨hg₁,hg₂⟩,by rw [dist_eq_norm]; exact hfg.trans_lt (half_lt_self hε)⟩
  apply closure_minimal (s:=S)
    (t:={g | IsCompactOperator (connectionDifference 𝕜 v g)}) _
    (isClosed_setOfPred_isCompactOperator.preimage (connectionDifference_continuous 𝕜 v)) hS
  intro g hg
  exact compact_smooth_of_homogeneous 𝕜 h v g hg.1 hg.2

end Bost.KK.BottConnection
