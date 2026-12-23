module

public import Bost.Amenable.Asymptotic.CentralUnit
public import Bost.Amenable.HigsonKasparovCalculusModulus

@[expose] public noncomputable section

open Set Filter Topology Bost.Analytic Bost.Asymptotic Bost.Statement
namespace Bost.Asymptotic

theorem tendsto_transfer_cfc {D₁ D₂ : Type*} [CStarAlgebra D₁] [CStarAlgebra D₂]
    (T : D₁ →⋆ₐ[ℂ] D₂) (hT : ∀ x, ‖T x‖ = ‖x‖) {ν : Type*} {l : Filter ν} {x y : ν → D₁}
    (hx : ∀ t, IsSelfAdjoint (x t)) {z : D₁} {f : ℂ → ℂ} (hf : Continuous f)
    (h : Tendsto (fun t => y t-cfc f (x t)*z) l (𝓝 0)) :
    Tendsto (fun t => T (y t)-cfc f (T (x t))*T z) l (𝓝 0) := by
  have hTc : Continuous T := AddMonoidHomClass.continuous_of_bound T 1 fun a => by
    rw [one_mul,hT]
  have h' := (hTc.tendsto 0).comp h
  rw [map_zero] at h'
  refine h'.congr fun t => ?_
  rw [Function.comp_apply,map_sub,map_mul,
    Bost.Amenable.HigsonKasparov.map_cfc_of_isometry T hT (hx t) hf]

variable {G : Type*} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]

theorem exists_transferred_units {K : Type*} [NonUnitalCStarAlgebra K] {M D : Type*}
    [CStarAlgebra M] [CStarAlgebra D] (α : IsometricAction ℂ G K) [α.StronglyContinuous]
    (ι : K →⋆ₙₐ[ℂ] M) (hι : Function.Injective ι) (T : M →⋆ₐ[ℂ] D) (hT : ∀ x, ‖T x‖ = ‖x‖)
    (σ : G → D → D) (hσ : ∀ g k, σ g (T (ι k)) = T (ι (α g k)))
    {S : Set M} (w : QuasicentralUnit α ι S) {P : M} (hP : P ∈ S) :
    ∃ V : Set.Ici (1:ℝ) → D, (∀ t, V t = T (ι (w.unit t))) ∧
      (∀ t, IsSelfAdjoint (V t)) ∧ (∀ t, ‖V t‖ ≤ 1) ∧ Continuous V ∧
      (∀ k : K, Tendsto (fun t => V t*T (ι k)) atTop (𝓝 (T (ι k)))) ∧
      Tendsto (fun t => V t*T P-T P*V t) atTop (𝓝 0) ∧
      (∀ g : G, Tendsto (fun t => σ g (V t)-V t) atTop (𝓝 0)) ∧
      (∀ ε > 0, ∀ᶠ g in 𝓝 (1:G), ∀ t, ‖σ g (V t)-V t‖ ≤ ε) ∧
      ∀ (f : ℂ → ℂ), Continuous f → ∀ (y : Set.Ici (1:ℝ) → M) (z : M),
        Tendsto (fun t => y t-cfc f (ι (w.unit t))*z) atTop (𝓝 0) →
          Tendsto (fun t => T (y t)-cfc f (V t)*T z) atTop (𝓝 0) := by
  have hιn (k : K) : ‖ι k‖ = ‖k‖ := NonUnitalStarAlgHom.norm_map ι hι k
  have hTc : Continuous T := AddMonoidHomClass.continuous_of_bound T 1 fun x => by
    rw [one_mul,hT]
  have hc : Continuous fun k : K => T (ι k) :=
    hTc.comp (AddMonoidHomClass.isometry_of_norm ι hιn).continuous
  have h0 {ν : Type} {l : Filter ν} {x : ν → K} (h : Tendsto x l (𝓝 0)) :
      Tendsto (fun i => T (ι (x i))) l (𝓝 0) := by
    have h' := (hc.tendsto 0).comp h
    rwa [map_zero,map_zero] at h'
  have hsa (t : Set.Ici (1:ℝ)) : IsSelfAdjoint (ι (w.unit t)) := by
    obtain ⟨b,hb⟩ := w.positive t
    have h : ι (w.unit t) = star (ι b)*ι b := (congrArg ι hb).trans
      ((map_mul ι (star b) b).trans (congrArg (· * ι b) (map_star ι b)))
    rw [h]
    exact IsSelfAdjoint.star_mul_self (ι b)
  have htr (g : G) (t : Set.Ici (1:ℝ)) : σ g (T (ι (w.unit t)))-T (ι (w.unit t)) =
      T (ι (α g (w.unit t)-w.unit t)) := by
    rw [hσ,map_sub ι,map_sub T]
  obtain ⟨V,hV⟩ : ∃ V : Set.Ici (1:ℝ) → D, ∀ t, V t = T (ι (w.unit t)) := ⟨_,fun _ => rfl⟩
  refine ⟨V,hV,fun t => ?_,fun t => ?_,?_,fun k => ?_,?_,fun g => ?_,fun ε hε => ?_,
    fun f hf y z h => ?_⟩
  · rw [hV]
    exact (hsa t).map T
  · rw [hV,hT,hιn]
    exact w.norm_le_one t
  · exact (hc.comp w.continuous_unit).congr fun t => by rw [Function.comp_apply,hV]
  · refine tendsto_sub_nhds_zero_iff.mp ((h0 (w.approximate k)).congr fun t => ?_)
    rw [hV,map_sub ι,map_mul ι,map_sub T,map_mul T]
  · have h := (hTc.tendsto 0).comp (w.central P hP)
    rw [map_zero] at h
    refine h.congr fun t => ?_
    rw [Function.comp_apply,hV]
    exact (map_sub T _ _).trans (congrArg₂ (· - ·) (map_mul T _ _) (map_mul T _ _))
  · have h := (w.invariant {g} isCompact_singleton).tendsto_at (mem_singleton g)
    refine (h0 h).congr fun t => ?_
    rw [hV,htr]
  · filter_upwards [eventually_norm_unit_translate_sub_le α ι w hε] with g hg t
    rw [hV,htr,hT,hιn]
    exact hg t
  · have h' := tendsto_transfer_cfc T hT (x:=fun t => ι (w.unit t)) hsa hf h
    exact h'.congr fun t => by rw [hV]

end Bost.Asymptotic
