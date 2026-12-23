module

public import Bost.Almost.DiracAdjointCovariance

@[expose] public noncomputable section

open Set Filter Topology LinearPMap
open scoped InnerProductSpace

namespace Bost.Lafforgue.Dirac

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem graph_mem_closure_of_bounded_approx {T : E →ₗ.[ℂ] E} (hT : IsSelfAdjoint T)
    (S : Submodule ℂ (E × E)) (hS : S ≤ T.graph)
    (hDense : Dense (Prod.fst '' (S : Set (E × E))))
    {x y : E} (hxy : (x,y) ∈ T.graph) (u v : ℕ → E)
    (huv : ∀ n, (u n,v n) ∈ S) (hu : Tendsto u atTop (𝓝 x))
    (M : ℝ) (hM : 0 ≤ M) (hv : ∀ n, ‖v n‖ ≤ M) : (x,y) ∈ S.topologicalClosure := by
  let L := WithLp.linearEquiv 2 ℂ (E × E)
  let K : Submodule ℂ (WithLp 2 (E × E)) := S.comap L.toLinearMap
  have hmem : WithLp.toLp 2 (x,y) ∈ K.topologicalClosure := by
    rw [← Submodule.orthogonal_orthogonal_eq_closure, Submodule.mem_orthogonal']
    intro z hz
    let a := (WithLp.ofLp z).1
    let b := (WithLp.ofLp z).2
    have hzero (n : ℕ) : ⟪u n,a⟫_ℂ + ⟪v n,b⟫_ℂ = 0 := by
      have h := (K.mem_orthogonal z).mp hz (WithLp.toLp 2 (u n,v n)) (huv n)
      exact h
    have hD : ‖⟪x,a⟫_ℂ + ⟪y,b⟫_ℂ‖ = 0 := by
      refine le_antisymm ?_ (norm_nonneg _)
      by_contra hn
      have hp : 0 < ‖⟪x,a⟫_ℂ + ⟪y,b⟫_ℂ‖ := not_le.mp hn
      let ε := ‖⟪x,a⟫_ℂ + ⟪y,b⟫_ℂ‖ / (M + ‖y‖ + 1)
      have hε : 0 < ε := div_pos hp (by positivity)
      obtain ⟨z',⟨p,hpS,rfl⟩,hnear⟩ := Metric.mem_closure_iff.mp (hDense b) ε hε
      have hpT := hS hpS
      have hp1 := LinearPMap.mem_domain_of_mem_graph hpT
      have hx1 := LinearPMap.mem_domain_of_mem_graph hxy
      have hh (n : ℕ) : ⟪v n,p.1⟫_ℂ = ⟪u n,p.2⟫_ℂ := by
        have hg := hS (huv n)
        rw [← tot_eq_of_graph hg,← tot_eq_of_graph hpT]
        exact sa_inner hT (LinearPMap.mem_domain_of_mem_graph hg) hp1
      have he : ⟪y,p.1⟫_ℂ = ⟪x,p.2⟫_ℂ := by
        rw [← tot_eq_of_graph hxy,← tot_eq_of_graph hpT]
        exact sa_inner hT hx1 hp1
      have hlim : Tendsto (fun n => ‖⟪u n,a⟫_ℂ + ⟪v n,p.1⟫_ℂ‖) atTop
          (𝓝 ‖⟪x,a⟫_ℂ + ⟪y,p.1⟫_ℂ‖) := by
        simpa only [hh,he] using ((hu.inner tendsto_const_nhds).add (hu.inner tendsto_const_nhds)).norm
      have hbound (n : ℕ) : ‖⟪u n,a⟫_ℂ + ⟪v n,p.1⟫_ℂ‖ ≤ M * ε := by
        rw [← sub_zero (⟪u n,a⟫_ℂ + ⟪v n,p.1⟫_ℂ),← hzero n,add_sub_add_left_eq_sub,← inner_sub_right]
        exact (norm_inner_le_norm _ _).trans (mul_le_mul (hv n) (by simpa [dist_eq_norm,norm_sub_rev] using hnear.le) (norm_nonneg _) hM)
      have hb := le_of_tendsto' hlim hbound
      have hrest : ‖⟪y,b-p.1⟫_ℂ‖ ≤ ‖y‖ * ε :=
        (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (by simpa [dist_eq_norm,norm_sub_rev] using hnear.le) (norm_nonneg _))
      have hs : ⟪x,a⟫_ℂ + ⟪y,b⟫_ℂ = (⟪x,a⟫_ℂ + ⟪y,p.1⟫_ℂ) + ⟪y,b-p.1⟫_ℂ := by
        rw [inner_sub_right]; ring
      have hle := (norm_add_le (⟪x,a⟫_ℂ + ⟪y,p.1⟫_ℂ) ⟪y,b-p.1⟫_ℂ).trans (add_le_add hb hrest)
      rw [← hs] at hle
      have heq : ε * (M + ‖y‖ + 1) = ‖⟪x,a⟫_ℂ + ⟪y,b⟫_ℂ‖ := div_mul_cancel₀ _ (by positivity)
      linarith
    exact norm_eq_zero.mp hD
  have h : WithLp.ofLp (WithLp.toLp 2 (x,y)) ∈ closure (S : Set (E × E)) :=
    map_mem_closure (WithLp.prod_continuous_ofLp 2 E E) hmem fun z hz => hz
  exact h

end Bost.Lafforgue.Dirac
