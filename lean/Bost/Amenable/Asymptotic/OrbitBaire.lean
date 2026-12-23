module

public import Bost.Amenable.Asymptotic.ModuleAction
public import Bost.Amenable.Asymptotic.EtaModule

@[expose] public section

noncomputable section
open Set Filter Topology TopologicalSpace

namespace Bost.Asymptotic

open Analytic Statement KK Criterion.Universal

universe u v

theorem continuous_orbit_of_sub_mem {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [BaireSpace G] {J M : Type*} [NormedAddCommGroup J] [SeparableSpace J]
    [NormedAddCommGroup M] (β : G → M →+ M) (hmul : ∀ g g' x, β (g * g') x = β g (β g' x))
    (hnorm : ∀ g x, ‖β g x‖ = ‖x‖) (ι : J →+ M) (hι : ∀ k, ‖ι k‖ = ‖k‖) (T : M)
    (h : ∀ g, β g T - T ∈ range ι) (hclosed : ∀ (c : M) (r : ℝ), 0 ≤ r →
      IsClosed {g | ‖β g T - T - c‖ ≤ r}) : Continuous fun g => β g T := by
  have hsmall (ε : ℝ) (hε : 0 < ε) : ∀ᶠ g in 𝓝 (1 : G), ‖β g T - T‖ ≤ 2 * ε := by
    have : Nonempty J := ⟨0⟩
    obtain ⟨d, hd⟩ := exists_dense_seq J
    let F (n : ℕ) : Set G := {g | ‖β g T - T - ι (d n)‖ ≤ ε}
    have hcover : ⋃ n, F n = univ := by
      refine eq_univ_of_forall fun g => ?_
      obtain ⟨k, hk⟩ := h g
      obtain ⟨n, hn⟩ := hd.exists_dist_lt k hε
      refine mem_iUnion.mpr ⟨n, ?_⟩
      change ‖β g T - T - ι (d n)‖ ≤ ε
      rw [← hk, ← map_sub, hι, ← dist_eq_norm]
      exact hn.le
    obtain ⟨n, g₁, hg₁⟩ := nonempty_interior_of_iUnion_of_closed
      (f := F) (fun n => hclosed (ι (d n)) ε hε.le) hcover
    have hev : ∀ᶠ g in 𝓝 (1 : G), g₁ * g ∈ F n := by
      have hc : Tendsto (fun g : G => g₁ * g) (𝓝 1) (𝓝 g₁) := by
        have := (continuous_const_mul g₁).tendsto (1 : G)
        rwa [mul_one] at this
      exact hc.eventually (mem_interior_iff_mem_nhds.mp hg₁)
    filter_upwards [hev] with g hg
    have h₀ : g₁ ∈ F n := interior_subset hg₁
    have e : β (g₁ * g) T - β g₁ T =
        (β (g₁ * g) T - T - ι (d n)) - (β g₁ T - T - ι (d n)) := by
      abel
    have h₁ : ‖β (g₁ * g) T - β g₁ T‖ ≤ 2 * ε := by
      rw [e, two_mul]
      exact (norm_sub_le _ _).trans (add_le_add hg h₀)
    rwa [hmul, ← map_sub, hnorm] at h₁
  refine continuous_iff_continuousAt.mpr fun g₀ => tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hc : Tendsto (fun g : G => g₀⁻¹ * g) (𝓝 g₀) (𝓝 1) := by
    have := (continuous_const_mul g₀⁻¹).tendsto g₀
    rwa [inv_mul_cancel] at this
  filter_upwards [hc.eventually (hsmall (ε / 3) (by positivity))] with g hg
  have e : β g T - β g₀ T = β g₀ (β (g₀⁻¹ * g) T - T) := by
    rw [map_sub, ← hmul, mul_inv_cancel_left]
  rw [Real.dist_0_eq_abs, abs_norm, e, hnorm]
  exact hg.trans_lt (by linarith)

theorem continuous_multiplierAction_of_sub_mem {G : Type v} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [BaireSpace G] {C : Obj.{u} ℂ G} (E : HilbertObj C)
    (T : E.module.hilbert.adjointable)
    (h : ∀ g, multiplierAction E.module g T - T ∈ range E.compactsInclusion) :
    Continuous fun g : G => multiplierAction E.module g T := by
  have : E.module.StronglyContinuous := E.continuous
  have : SeparableSpace E.compacts.alg.carrier := E.compacts.admissible.2.2
  have horbit (x : E.module.hilbert.V) :
      Continuous fun g : G => (multiplierAction E.module g T).val x := by
    have h₁ : Continuous fun g : G => T.val (E.module.act g⁻¹ x) :=
      T.val.continuous.comp
        ((EquivariantHilbertModule.StronglyContinuous.continuous_orbit x).comp continuous_inv)
    change Continuous fun g : G => E.module.act g (T.val (E.module.act g⁻¹ x))
    refine continuous_iff_continuousAt.mpr fun g₀ => tendsto_iff_norm_sub_tendsto_zero.mpr ?_
    have h₂ := tendsto_iff_norm_sub_tendsto_zero.mp (h₁.tendsto g₀)
    have h₃ := tendsto_iff_norm_sub_tendsto_zero.mp
      ((EquivariantHilbertModule.StronglyContinuous.continuous_orbit
        (E := E.module) (T.val (E.module.act g₀⁻¹ x))).tendsto g₀)
    have h₄ := h₂.add h₃
    rw [add_zero] at h₄
    refine squeeze_zero (fun _ => norm_nonneg _) (fun g => ?_) h₄
    refine (norm_sub_le_norm_sub_add_norm_sub _
      (E.module.act g (T.val (E.module.act g₀⁻¹ x))) _).trans
      (add_le_add (le_of_eq ?_) le_rfl)
    rw [← map_sub, LinearIsometryEquiv.norm_map]
  refine continuous_orbit_of_sub_mem (J := E.compacts.alg.carrier)
    (M := E.module.hilbert.adjointable)
    (fun g => AddMonoidHom.mk' (fun S => multiplierAction E.module g S)
      fun S S' => map_add (multiplierAction E.module g) S S')
    (fun g g' S => ?_) (fun g S => (multiplierAction E.module).norm_toMonoidHom g S)
    (AddMonoidHom.mk' (fun k => E.compactsInclusion k) fun k k' => map_add E.compactsInclusion k k')
    (fun k => rfl) T h fun c r hr => ?_
  · change multiplierAction E.module (g * g') S =
      multiplierAction E.module g (multiplierAction E.module g' S)
    rw [show multiplierAction E.module (g * g') =
      multiplierAction E.module g * multiplierAction E.module g' from
        map_mul (multiplierAction E.module).toMonoidHom g g']
    rfl
  · have e : {g : G | ‖multiplierAction E.module g T - T - c‖ ≤ r} = ⋂ x : E.module.hilbert.V,
        {g | ‖(multiplierAction E.module g T).val x - T.val x - c.val x‖ ≤ r * ‖x‖} := by
      ext g
      rw [mem_iInter]
      exact ContinuousLinearMap.opNorm_le_iff hr
    change IsClosed {g : G | ‖multiplierAction E.module g T - T - c‖ ≤ r}
    rw [e]
    exact isClosed_iInter fun x => isClosed_le
      (((horbit x).sub continuous_const).sub continuous_const).norm continuous_const

end Bost.Asymptotic
