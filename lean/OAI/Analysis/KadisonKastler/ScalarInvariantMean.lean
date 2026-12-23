module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

@[expose] public section

namespace OAI.KadisonKastler

noncomputable section
open scoped BoundedContinuousFunction

variable {G : Type*} [Group G] [TopologicalSpace G] [DiscreteTopology G]

def scalarMeanTranslate (g : G) (f : G →ᵇ ℂ) : G →ᵇ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroupDiscrete (fun t => f (g⁻¹ * t)) ‖f‖
    (fun _ => f.norm_coe_le_norm _)

structure ScalarInvariantMean (G : Type*) [Group G] [TopologicalSpace G] [DiscreteTopology G] where
  toCLM : (G →ᵇ ℂ) →L[ℂ] ℂ
  map_const_one : toCLM (BoundedContinuousFunction.const G 1) = 1
  norm_le : ∀ f, ‖toCLM f‖ ≤ ‖f‖
  positive : ∀ f, (∀ g, (f g).im = 0 ∧ 0 ≤ (f g).re) →
    (toCLM f).im = 0 ∧ 0 ≤ (toCLM f).re
  invariant : ∀ g f, toCLM (scalarMeanTranslate g f) = toCLM f

theorem ScalarInvariantMean.fixed (m : ScalarInvariantMean G) (c : ℂ) :
    m.toCLM (BoundedContinuousFunction.const G c) = c := by
  have he : BoundedContinuousFunction.const G c =
      c • BoundedContinuousFunction.const G (1 : ℂ) := by
    ext g
    simp
  rw [he, map_smul, m.map_const_one, smul_eq_mul, mul_one]

end
end OAI.KadisonKastler
