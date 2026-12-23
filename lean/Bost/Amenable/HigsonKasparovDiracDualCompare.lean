module

public import Bost.Amenable.HigsonKasparovDiracComposite

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace ContinuousLinearMap
open scoped unitInterval ZeroAtInfty BoundedContinuousFunction

namespace Bost.Amenable.HigsonKasparov

open Bost.Analytic Bost.Statement Bost.KK Bost.Asymptotic ContinuousField FockSpace
open Deformation (Time zeroFilter)

universe u v w

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {G : Type v} [Group G]
  [TopologicalSpace G]

theorem tendsto_suspendedDualDirac_sub (S : AffineData H G)
    (β γ : AsymptoticMorphism
      (suspensionAction (suspensionAction (dualUnit.{u,v} G).alg.action 1) 1)
      (suspensionAction (hilbertAlgebraAction S) 1))
    (hβ : IsSuspendedDualDirac S β) (hγ : IsSuspendedDualDirac S γ)
    (f : Susp 1 (Susp 1 (dualUnit.{u,v} G).alg.carrier)) :
    Tendsto (fun t => β.map t f - γ.map t f) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [hβ f (ε / 3) (by positivity), hγ f (ε / 3) (by positivity)] with t h₁ h₂
  rw [dist_zero_right]
  have h : ‖β.map t f - γ.map t f‖ ≤ ε / 3 + ε / 3 :=
    suspension_norm_le (by positivity) fun x => by
      change ‖β.map t f x - γ.map t f x‖ ≤ _
      refine (norm_sub_le_norm_sub_add_norm_sub _
        (dualDiracMorphism H t (pullHom (downSections (f x)))) _).trans ?_
      rw [norm_sub_rev (dualDiracMorphism H t (pullHom (downSections (f x))))]
      exact add_le_add (h₁ x).le (h₂ x).le
  linarith

end Bost.Amenable.HigsonKasparov
