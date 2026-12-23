module
public import Bost.KK.BottOscillatorCoreGraph
public import Bost.KK.BottOscillatorRadialActual
@[expose] public section
noncomputable section
open scoped InnerProductSpace ENNReal
open ContinuousLinearMap Set Topology
namespace Bost.KK.BottOscillator
variable (𝕜 : Type) [RCLike 𝕜]

set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

theorem coreGraph_exists_sum {p : ActualSpace 𝕜 × ActualSpace 𝕜} (hp : p∈coreGraph 𝕜) :
    ∃ (S : Finset CoreIndex) (c : CoreIndex → 𝕜), p=(coreVector 𝕜 S c,coreBVector 𝕜 S c) := by
  obtain ⟨c,rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hp
  refine ⟨c.support,c,?_⟩
  unfold Finsupp.sum coreVector coreBVector
  apply Prod.ext
  · rw [Prod.fst_sum]
    exact Finset.sum_congr rfl fun _ _ => rfl
  · rw [Prod.snd_sum]
    exact Finset.sum_congr rfl fun _ _ => rfl

theorem coreGraph_weak_radial {p : ActualSpace 𝕜 × ActualSpace 𝕜} (hp : p∈coreGraph 𝕜) :
    -128*‖p.1‖^2 ≤ 2*RCLike.re ⟪p.2,radialActual 𝕜 p.1⟫_𝕜 := by
  obtain ⟨S,c,hp'⟩ := coreGraph_exists_sum 𝕜 hp
  let good : ActualSpace 𝕜 × ActualSpace 𝕜 → Prop := fun q => -128*‖q.1‖^2 ≤ 2*RCLike.re ⟪q.2,radialActual 𝕜 q.1⟫_𝕜
  have hg : good (coreVector 𝕜 S c,coreBVector 𝕜 S c) := core_weak_radial 𝕜 S c
  change good p
  exact hp'.symm ▸ hg

theorem weakRadial_closure_generic {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    (T : H →L[𝕜] H) (S : Set (H × H))
    (hS : ∀ p∈S, -128*‖p.1‖^2 ≤ 2*RCLike.re ⟪p.2,T p.1⟫_𝕜)
    {p : H × H} (hp : p∈closure S) : -128*‖p.1‖^2 ≤ 2*RCLike.re ⟪p.2,T p.1⟫_𝕜 := by
  let good : Set (H × H) := {p | -128*‖p.1‖^2 ≤ 2*RCLike.re ⟪p.2,T p.1⟫_𝕜}
  have hc₁ : Continuous (fun p : H × H => (-128:ℝ)*‖p.1‖^2) := continuous_const.mul ((continuous_norm.comp continuous_fst).pow 2)
  have hc₂ : Continuous (fun p : H × H => 2*RCLike.re ⟪p.2,T p.1⟫_𝕜) := continuous_const.mul (RCLike.continuous_re.comp (continuous_snd.inner (T.continuous.comp continuous_fst)))
  have hc : IsClosed good := isClosed_le hc₁ hc₂
  exact closure_minimal hS hc hp

end Bost.KK.BottOscillator
