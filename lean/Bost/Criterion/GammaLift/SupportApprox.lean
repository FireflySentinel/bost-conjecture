module

public import Bost.Criterion.Gamma.ProperDescentAction

@[expose] public noncomputable section

open Set TopologicalSpace
open scoped ZeroAtInfty

namespace Bost.Criterion.GammaLift

open KK Analytic Criterion.Gamma

universe u v

theorem mem_supportStage_of_approx {G : Type v} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [SecondCountableTopology G] {D : Obj.{u} ℂ G}
    {X : Type u} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
    (θ : CentralAction D X) (U : SubMulAction G X) (x : D.alg.carrier)
    (h : ∀ ε : ℝ, 0 < ε → ∃ g : C₀(X, ℂ), (∀ t ∉ U, g t = 0) ∧ ‖x - (θ.hom g).fst x‖ < ε) :
    x ∈ (θ.supportStage U).algebra := by
  have hc : x ∈ closure (θ.localSupport U : Set D.alg.carrier) := by
    refine Metric.mem_closure_iff.mpr fun ε hε => ?_
    obtain ⟨g, hg, hn⟩ := h ε hε
    exact ⟨(θ.hom g).fst x, Submodule.subset_span ⟨g, hg, x, rfl⟩,
      (dist_eq_norm _ _).trans_lt hn⟩
  exact hc

theorem norm_equivHom_sub_le {G : Type v} [Group G] [TopologicalSpace G] {A B : Obj.{u} ℂ G}
    (f : EquivHom A B) (a b : A.alg.carrier) : ‖f.toHom a - f.toHom b‖ ≤ ‖a - b‖ := by
  rw [← map_sub]
  exact NonUnitalStarAlgHom.norm_apply_le f.toHom _

end Bost.Criterion.GammaLift
