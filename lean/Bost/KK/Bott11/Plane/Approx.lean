module

public import Bost.KK.Bott11.Plane.Fourier
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Geometry.Manifold.SmoothApprox
public import Mathlib.Topology.ContinuousMap.BoundedCompactlySupported

@[expose] public section
noncomputable section
open scoped ENNReal BoundedContinuousFunction ContDiff
open Set Filter

namespace Bost.KK.Bott11.Plane

variable {𝕜 : Type*} [RCLike 𝕜]

def Vanishes (f : Euc →ᵇ 𝕜) : Prop := ∀ ε > 0, ∃ R > 0, ∀ x, R < ‖x‖ → ‖f x‖ ≤ ε

theorem vanishes_approx (f : Euc →ᵇ 𝕜) (hf : Vanishes f) (ε : ℝ) (hε : 0 < ε) :
    ∃ g : Euc →ᵇ 𝕜, HasCompactSupport g ∧ ContDiff ℝ ∞ g ∧ ‖f-g‖ ≤ ε := by
  obtain ⟨R,hR,hfar⟩ := hf (ε/2) (half_pos hε)
  let b : ContDiffBump (0 : Euc) := ⟨R,R+1,hR,by linarith⟩
  let u : Euc → 𝕜 := fun x => (b x : 𝕜)*f x
  have hu : Continuous u := (RCLike.continuous_ofReal.comp b.continuous).mul f.continuous
  have hus : HasCompactSupport u := b.hasCompactSupport.mono (fun x hx => by
    contrapose! hx
    simp [u,Function.notMem_support.1 hx])
  obtain ⟨g,hg,hclose,hgs⟩ := hu.exists_contDiff_approx (⊤ : ℕ∞) (ε := fun _ => ε/2) continuous_const (fun _ => half_pos hε)
  have hgs' := hus.mono hgs
  let G := ofCompactSupport g hg.continuous hgs'
  refine ⟨G,hgs',hg,(BoundedContinuousFunction.norm_le hε.le).2 fun x => ?_⟩
  change ‖f x-g x‖ ≤ ε
  have hcut : ‖f x-u x‖ ≤ ε/2 := by
    by_cases hx : ‖x‖ ≤ R
    · have hb : b x = 1 := b.one_of_mem_closedBall (by simpa [Metric.mem_closedBall,dist_eq_norm,b] using hx)
      simp [u,hb,(half_pos hε).le]
    · rw [show f x-u x = (1-(b x:𝕜))*f x by simp [u,sub_mul],norm_mul,← RCLike.ofReal_one,← RCLike.ofReal_sub,RCLike.norm_ofReal,abs_of_nonneg (sub_nonneg.2 b.le_one)]
      exact (mul_le_mul_of_nonneg_right (show 1-b x ≤ (1:ℝ) by linarith [b.nonneg' x]) (norm_nonneg _)).trans (by simpa using hfar x (lt_of_not_ge hx))
  calc
    ‖f x-g x‖ ≤ ‖f x-u x‖ + ‖u x-g x‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ ε := by have h := hclose x; rw [dist_eq_norm,norm_sub_rev] at h; linarith

theorem qSymbol_vanishes (a : ℝ) (ha : 0 < a) : Vanishes (qSymbol a ha) := by
  intro ε hε
  let R := (1/ε+1)/(2*Real.pi)
  have hR : 0 < R := by dsimp [R]; positivity
  refine ⟨R,hR,fun x hx => ?_⟩
  change ‖qVal a x‖ ≤ _
  rw [qVal,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (div_nonneg zero_le_one (denom_pos ha x).le),div_le_iff₀ (denom_pos ha x)]
  have he : 1/ε+1 < ‖freq x‖ := by
    rw [freq,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < 2*Real.pi)]
    exact (div_lt_iff₀ (by positivity)).1 hx |>.trans_eq (mul_comm _ _)
  have h' : 1/ε ≤ denom a x := by unfold denom; nlinarith [div_pos zero_lt_one hε, sq_nonneg (‖freq x‖-1)]
  have h'' := mul_le_mul_of_nonneg_left h' hε.le
  rwa [mul_one_div_cancel hε.ne'] at h''

theorem rSymbol_vanishes (a : ℝ) (ha : 0 < a) (j : Fin 2) : Vanishes (rSymbol a ha j) := by
  intro ε hε
  let R := (1/ε+1)/(2*Real.pi)
  have hR : 0 < R := by dsimp [R]; positivity
  refine ⟨R,hR,fun x hx => ?_⟩
  have he : 1/ε+1 < ‖freq x‖ := by
    rw [freq,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < 2*Real.pi)]
    exact (div_lt_iff₀ (by positivity)).1 hx |>.trans_eq (mul_comm _ _)
  have hz : 0 < ‖freq x‖ := by linarith [div_pos zero_lt_one hε]
  change ‖rVal a j x‖ ≤ _
  simp only [rVal,norm_mul,Complex.norm_real,Complex.norm_I,mul_one,Real.norm_eq_abs,abs_div,abs_of_pos (denom_pos ha x)]
  apply (div_le_iff₀ (denom_pos ha x)).2
  have h' : 1 ≤ ‖freq x‖*ε := (div_le_iff₀ hε).1 (by linarith : 1/ε ≤ ‖freq x‖)
  have h'' := mul_le_mul_of_nonneg_right h' hz.le
  exact (freq_coord_bound x j).trans (by unfold denom; nlinarith [mul_nonneg (sq_nonneg a) hε.le])

end Bost.KK.Bott11.Plane
