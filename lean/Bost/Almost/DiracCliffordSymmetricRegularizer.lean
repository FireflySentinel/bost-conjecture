module

public import Bost.Almost.DiracCliffordWeakGraph

@[expose] public noncomputable section

open Set Filter Topology LinearPMap
open scoped InnerProductSpace

namespace Bost.Lafforgue.Dirac

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem graph_mem_closure_of_symmetric_regularizer {T : E →ₗ.[ℂ] E} (hT : IsSelfAdjoint T)
    (K : Set (E × E)) (hK : K ⊆ T.graph)
    (hDense : Dense (Prod.fst '' K))
    {x y : E} (hxy : (x,y) ∈ T.graph)
    (P : ℕ → E → E) (hP : ∀ n a, ∃ b, (P n a,b) ∈ K)
    (hSymm : ∀ n a b, ⟪P n a,b⟫_ℂ = ⟪a,P n b⟫_ℂ)
    (hlim : Tendsto (fun n => P n x) atTop (𝓝 x))
    (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hNorm : ∀ n a, ‖P n a‖ ≤ A*‖a‖)
    (hcomm : ∀ n (a b : E), (a,b) ∈ K → ‖tot T (P n a)-P n b‖ ≤ B*‖a‖) :
    (x,y) ∈ (Submodule.span ℂ K).topologicalClosure := by
  have hPg (n : ℕ) (a : E) : (P n a,tot T (P n a)) ∈ K := by
    obtain ⟨b,hb⟩ := hP n a
    exact (tot_eq_of_graph (hK hb)).symm ▸ hb
  have hbound (n : ℕ) : ‖tot T (P n x)-P n y‖ ≤ B*‖x‖ := by
    let z := tot T (P n x)-P n y
    have htest (a : E) (ha : a ∈ Prod.fst '' K) : ‖⟪z,a⟫_ℂ‖ ≤ B*‖x‖*‖a‖ := by
      obtain ⟨p,hp,rfl⟩ := ha
      have hpT := hK hp
      have hxT := hK (hPg n x)
      have hPpT := hK (hPg n p.1)
      have h₁ : ⟪tot T (P n x),p.1⟫_ℂ = ⟪P n x,p.2⟫_ℂ := by
        rw [← tot_eq_of_graph hpT]
        exact sa_inner hT (LinearPMap.mem_domain_of_mem_graph hxT) (LinearPMap.mem_domain_of_mem_graph hpT)
      have h₂ : ⟪y,P n p.1⟫_ℂ = ⟪x,tot T (P n p.1)⟫_ℂ := by
        rw [← tot_eq_of_graph hxy]
        exact sa_inner hT (LinearPMap.mem_domain_of_mem_graph hxy) (LinearPMap.mem_domain_of_mem_graph hPpT)
      dsimp only [z]
      rw [inner_sub_left,h₁,hSymm,hSymm,h₂,← inner_sub_right]
      calc
        _ ≤ ‖x‖*‖P n p.2-tot T (P n p.1)‖ := norm_inner_le_norm _ _
        _ ≤ ‖x‖*(B*‖p.1‖) := by
          rw [norm_sub_rev]
          exact mul_le_mul_of_nonneg_left (hcomm n p.1 p.2 hp) (norm_nonneg _)
        _ = _ := by ring
    have htest' : ∀ a : E, ‖⟪z,a⟫_ℂ‖ ≤ B*‖x‖*‖a‖ := by
      intro a
      have hc : IsClosed {a : E | ‖⟪z,a⟫_ℂ‖ ≤ B*‖x‖*‖a‖} :=
        isClosed_le (continuous_const.inner continuous_id).norm (continuous_const.mul continuous_norm)
      exact closure_minimal htest hc (hDense a)
    have hz := htest' z
    rw [inner_self_eq_norm_sq_to_K,norm_pow] at hz
    change ‖(‖z‖ : ℂ)‖^2 ≤ B*‖x‖*‖z‖ at hz
    rw [Complex.norm_real,Real.norm_of_nonneg (norm_nonneg z)] at hz
    have : ‖z‖ ≤ B*‖x‖ := by
      by_cases hz0 : ‖z‖ = 0
      · rw [hz0]
        positivity
      · apply le_of_mul_le_mul_right _ (lt_of_le_of_ne (norm_nonneg z) (Ne.symm hz0))
        simpa only [pow_two] using hz
    exact this
  have hS : Submodule.span ℂ K ≤ T.graph := Submodule.span_le.mpr hK
  have hDS : Dense (Prod.fst '' (Submodule.span ℂ K : Set (E × E))) := hDense.mono (Set.image_mono Submodule.subset_span)
  refine graph_mem_closure_of_bounded_approx hT (Submodule.span ℂ K) hS hDS hxy (fun n => P n x)
    (fun n => tot T (P n x)) (fun n => Submodule.subset_span (hPg n x)) hlim (A*‖y‖+B*‖x‖) (by positivity) ?_
  intro n
  calc
    _ = ‖P n y+(tot T (P n x)-P n y)‖ := by rw [add_sub_cancel]
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add (hNorm n y) (hbound n))

end Bost.Lafforgue.Dirac
