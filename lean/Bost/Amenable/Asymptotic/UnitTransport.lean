module

public import Bost.Amenable.HigsonKasparovEtaTransfer

@[expose] public section

noncomputable section
open Set Filter Topology

namespace Bost.Asymptotic

local notation "T" => Set.Ici (1 : ℝ)

variable {G K A M D : Type*} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonUnitalCStarAlgebra K] [NonUnitalCStarAlgebra A] [CStarAlgebra M] [CStarAlgebra D]
  (γ : Bost.IsometricAction ℂ G K) [γ.StronglyContinuous] (α : Bost.IsometricAction ℂ G A)
  (ι : K →⋆ₙₐ[ℂ] M) (hι : Function.Injective ι) (R : M →⋆ₐ[ℂ] D) (hR : ∀ x, ‖R x‖ = ‖x‖)
  (ρ : K →⋆ₙₐ[ℂ] A) (hρ : ∀ g k, ρ (γ g k) = α g (ρ k)) (κ : A → K) (hρκ : ∀ a, ρ (κ a) = a)
  (j : A →⋆ₙₐ[ℂ] D) (hj : ∀ k, j (ρ k) = R (ι k))
  (σ : G → D → D) (hσ : ∀ g k, σ g (R (ι k)) = R (ι (γ g k)))

include hι hR hρ hρκ hj hσ in
theorem exists_transported_unit {S : Set M} (w : QuasicentralUnit γ ι S) {P : M} (hP : P ∈ S)
    (Q : D) (hQ : R P = Q) :
    ∃ u : QuasicentralUnit α j {Q}, ∀ (f : ℂ → ℂ), Continuous f → ∀ (y : T → M) (z : M),
      Tendsto (fun t => y t - cfc f (ι (w.unit t)) * z) atTop (𝓝 0) →
        Tendsto (fun t => R (y t) - cfc f (j (u.unit t)) * R z) atTop (𝓝 0) := by
  obtain ⟨V, hV, -, -, -, -, hVQ, -, -, hVf⟩ :=
    exists_transferred_units γ ι hι R hR σ hσ w hP
  have hρc : Continuous ρ := AddMonoidHomClass.continuous_of_bound ρ 1 fun k =>
    (NonUnitalStarAlgHom.norm_apply_le ρ k).trans_eq (one_mul _).symm
  have hsv (t : T) : j (ρ (w.unit t)) = V t := (hj _).trans (hV t).symm
  refine ⟨⟨fun t => ρ (w.unit t), hρc.comp w.continuous_unit, fun t => ?_, fun t => ?_,
    fun a => ?_, fun x hx => ?_, fun C hC => ?_⟩, fun f hf y z h => ?_⟩
  · obtain ⟨b, hb⟩ := w.positive t
    exact ⟨ρ b, by rw [hb, map_mul, map_star]⟩
  · exact (NonUnitalStarAlgHom.norm_apply_le ρ _).trans (w.norm_le_one t)
  · have h := (hρc.tendsto 0).comp (w.approximate (κ a))
    rw [map_zero] at h
    refine h.congr fun t => ?_
    rw [Function.comp_apply, map_sub, map_mul, hρκ]
  · rw [mem_singleton_iff] at hx
    subst hx
    exact hVQ.congr fun t => by rw [hsv, hQ]
  · refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp (w.invariant C hC) ε hε] with t ht g hg
    have h := ht g hg
    rw [dist_zero_left] at h ⊢
    refine lt_of_le_of_lt ?_ h
    rw [← hρ, ← map_sub]
    exact NonUnitalStarAlgHom.norm_apply_le ρ _
  · refine (hVf f hf y z h).congr fun t => ?_
    change _ = R (y t) - cfc f (j (ρ (w.unit t))) * R z
    rw [hsv]

end Bost.Asymptotic
