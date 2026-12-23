module

public import Bost.Amenable.HigsonKasparovDeformationLocalCompact
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Geometry.Manifold.SmoothApprox
public import Mathlib.Topology.ContinuousMap.BoundedCompactlySupported

@[expose] public section
noncomputable section
open scoped ENNReal BoundedContinuousFunction ContDiff ZeroAtInfty
open Set Filter Topology

namespace Bost.Amenable.HigsonKasparov.Deformation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
variable {𝕜 : Type*} [RCLike 𝕜]

def Vanishes (f : E →ᵇ 𝕜) : Prop := ∀ ε > 0, ∃ R > 0, ∀ x, R < ‖x‖ → ‖f x‖ ≤ ε

omit [MeasurableSpace E] [BorelSpace E] in
theorem vanishes_approx (f : E →ᵇ 𝕜) (hf : Vanishes f) (ε : ℝ) (hε : 0 < ε) :
    ∃ g : E →ᵇ 𝕜, HasCompactSupport g ∧ ContDiff ℝ ∞ g ∧ ‖f-g‖ ≤ ε := by
  obtain ⟨R,hR,hfar⟩ := hf (ε/2) (half_pos hε)
  let b : ContDiffBump (0 : E) := ⟨R,R+1,hR,by linarith⟩
  let u : E → 𝕜 := fun x => (b x : 𝕜)*f x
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

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem c0_vanishes (f : C₀(E,𝕜)) : Vanishes f.toBCF := by
  intro ε hε
  have he : ∀ᶠ x in cocompact E, ‖f x‖ < ε :=
    (ZeroAtInftyContinuousMapClass.zero_at_infty f).norm.eventually (gt_mem_nhds (by simpa only [norm_zero] using hε))
  obtain ⟨K,hK,h⟩ := hasBasis_cocompact.eventually_iff.mp he
  obtain ⟨R,hR⟩ := (isBounded_iff_forall_norm_le.mp hK.isBounded)
  refine ⟨max 1 R,lt_of_lt_of_le zero_lt_one (le_max_left _ _),fun x hx => ?_⟩
  have hxK : x ∉ K := fun hmem => (not_lt_of_ge ((hR x hmem).trans (le_max_right _ _))) hx
  exact (h hxK).le

omit [MeasurableSpace E] [BorelSpace E] in
theorem c0_approx_smooth (f : C₀(E,𝕜)) (ε : ℝ) (hε : 0 < ε) :
    ∃ g : E →ᵇ 𝕜, HasCompactSupport g ∧ ContDiff ℝ ∞ g ∧ ‖f.toBCF-g‖ ≤ ε :=
  vanishes_approx f.toBCF (c0_vanishes f) ε hε

end Bost.Amenable.HigsonKasparov.Deformation
