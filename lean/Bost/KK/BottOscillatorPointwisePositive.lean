module
public import Bost.KK.BottOscillatorPositivity
public import Bost.KK.BottOscillatorField
public import Bost.KK.BottOscillatorResolventIdentities
public import Bost.KK.BottResolventPositive
@[expose] public section
noncomputable section
open scoped InnerProductSpace Topology
open ContinuousLinearMap MeasureTheory
namespace Bost.KK.BottOscillator
variable (𝕜 : Type) [RCLike 𝕜]
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency true
local notation "Op" => ActualSpace 𝕜 →L[𝕜] ActualSpace 𝕜

private theorem resolvent_positive_of_graph {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    [CompleteSpace H] (P Q R : H →L[𝕜] H) (r : ℝ) (S : Set (H × H))
    (hr : 0 ≤ r) (hP : IsSelfAdjoint P) (hQ : IsSelfAdjoint Q) (hR : IsSelfAdjoint R)
    (hsq : (r:𝕜) • (Q*Q)+R*R=Q)
    (hS : ∀ z∈S, -128*‖z.1‖^2≤2*RCLike.re ⟪z.2,P z.1⟫_𝕜)
    (hQR : ∀ x, (Q x,R x) ∈ closure S)
    (hRB : ∀ x, (R x,((1 : H →L[𝕜] H)-(r:𝕜) • Q) x) ∈ closure S) :
    (P*R+R*P+((128:ℝ):𝕜) • Q).IsPositive := by
  apply BottResolvent.resolvent_positive P Q R r 128 hr hP hQ hR hsq
  · intro x
    exact weakRadial_closure_generic 𝕜 P S hS (hQR x)
  · intro x
    exact weakRadial_closure_generic 𝕜 P S hS (hRB x)

theorem actual_resolvent_positive (a : ℝ) (ha : 0<a) :
    (radialActual 𝕜 * actualR 𝕜 a ha+actualR 𝕜 a ha * radialActual 𝕜+((128:ℝ):𝕜) • actualQ 𝕜 a ha).IsPositive := by
  have hQ : IsSelfAdjoint (actualQ 𝕜 a ha) :=
    isSelfAdjoint_iff_isSymmetric.mpr (actualQ_selfAdjoint 𝕜 a ha)
  have hR : IsSelfAdjoint (actualR 𝕜 a ha) :=
    isSelfAdjoint_iff_isSymmetric.mpr (actualR_selfAdjoint 𝕜 a ha)
  have hsq : ((a^2:ℝ):𝕜) • (actualQ 𝕜 a ha*actualQ 𝕜 a ha)+actualR 𝕜 a ha*actualR 𝕜 a ha=actualQ 𝕜 a ha := by
    have he := RCLike.real_smul_eq_coe_smul (K:=𝕜) (a^2) (actualQ 𝕜 a ha*actualQ 𝕜 a ha)
    rw [← he]
    exact actualQR_square 𝕜 a ha
  apply resolvent_positive_of_graph 𝕜 (radialActual 𝕜) (actualQ 𝕜 a ha) (actualR 𝕜 a ha)
    (a^2) (coreGraph 𝕜) (sq_nonneg a) (radialActual_star 𝕜) hQ hR hsq
    (fun _ h => coreGraph_weak_radial 𝕜 h) (actualQR_mem_coreGraph_closure 𝕜 a ha)
  intro x
  rw [← RCLike.real_smul_eq_coe_smul (K:=𝕜) (a^2) (actualQ 𝕜 a ha)]
  exact actualRB_mem_coreGraph_closure 𝕜 a ha x

end Bost.KK.BottOscillator
