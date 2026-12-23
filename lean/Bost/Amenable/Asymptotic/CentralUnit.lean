module

public import Bost.Amenable.Asymptotic.ContinuousFunctions
public import Bost.Amenable.Asymptotic.ExtendZero
public import Bost.Amenable.Asymptotic.QuasicentralUnit

@[expose] public section

noncomputable section
open Set Filter Topology BoundedContinuousFunction
open scoped ZeroAtInfty

namespace Bost.Asymptotic

open Analytic

section Unit

variable {G J M : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [NonUnitalCStarAlgebra J] [CStarAlgebra M]
  (αJ : IsometricAction ℂ G J) [αJ.StronglyContinuous]
  (αM : IsometricAction ℂ G M) [αM.PreservesStar] (ι : J →⋆ₙₐ[ℂ] M)

local notation "T" => Set.Ici (1 : ℝ)

omit [IsTopologicalGroup G] in
theorem eventually_norm_unit_translate_sub_le {S : Set M} (u : QuasicentralUnit αJ ι S) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ h in 𝓝 (1 : G), ∀ t : T, ‖αJ h (u.unit t) - u.unit t‖ ≤ ε := by
  obtain ⟨K, hK, hK1⟩ := exists_compact_mem_nhds (1 : G)
  have h := Metric.tendstoUniformlyOn_iff.mp (u.invariant K hK) ε hε
  obtain ⟨t₀, ht₀⟩ := eventually_atTop.mp h
  let L : Set T := Subtype.val ⁻¹' Set.Icc 1 (t₀ : ℝ)
  have hL : IsCompact L :=
    (isClosed_Ici.isClosedEmbedding_subtypeVal).isCompact_preimage isCompact_Icc
  have hj : Continuous fun z : G × T => αJ z.1 (u.unit z.2) := by
    refine continuous_iff_continuousAt.mpr fun z₀ => Metric.tendsto_nhds.mpr fun δ hδ => ?_
    have h1 : ∀ᶠ z : G × T in 𝓝 z₀, dist (u.unit z.2) (u.unit z₀.2) < δ / 2 :=
      Metric.tendsto_nhds.mp (u.continuous_unit.comp continuous_snd).continuousAt _ (half_pos hδ)
    have h2 : ∀ᶠ z : G × T in 𝓝 z₀, dist (αJ z.1 (u.unit z₀.2)) (αJ z₀.1 (u.unit z₀.2)) < δ / 2 :=
      Metric.tendsto_nhds.mp ((IsometricAction.StronglyContinuous.continuous_orbit (α := αJ)
        (u.unit z₀.2)).comp continuous_fst).continuousAt _ (half_pos hδ)
    filter_upwards [h1, h2] with z hz hw
    have h3 : dist (αJ z.1 (u.unit z.2)) (αJ z.1 (u.unit z₀.2)) = dist (u.unit z.2) (u.unit z₀.2) := by
      rw [dist_eq_norm, dist_eq_norm, ← map_sub, αJ.norm_toMonoidHom]
    refine (dist_triangle _ (αJ z.1 (u.unit z₀.2)) _).trans_lt ?_
    rw [h3]
    linarith
  have hc : ∀ᶠ h in 𝓝 (1 : G), ∀ t ∈ L, ‖αJ h (u.unit t) - u.unit t‖ < ε := by
    apply hL.eventually_forall_of_forall_eventually
    intro t _
    have hf : Continuous fun z : G × T => ‖αJ z.1 (u.unit z.2) - u.unit z.2‖ :=
      (hj.sub (u.continuous_unit.comp continuous_snd)).norm
    refine hf.continuousAt.eventually_lt continuousAt_const ?_
    have h1 : αJ (1 : G) (u.unit t) = u.unit t := by
      change αJ.toMonoidHom 1 (u.unit t) = u.unit t
      rw [map_one]
      rfl
    rwa [h1, sub_self, norm_zero]
  filter_upwards [hc, hK1] with h hh hhK t
  by_cases ht : t ≤ t₀
  · exact (hh t ⟨t.property, ht⟩).le
  · have := ht₀ t (le_of_not_ge ht) h hhK
    rw [dist_zero_left] at this
    exact this.le

def unitFns (hι : Function.Injective ι) (hιg : ∀ g k, ι (αJ g k) = αM g (ι k)) {S : Set M}
    (u : QuasicentralUnit αJ ι S) : contFns αM :=
  have hιn (k : J) : ‖ι k‖ = ‖k‖ := NonUnitalStarAlgHom.norm_map ι hι k
  have hιc : Continuous ι := (AddMonoidHomClass.isometry_of_norm ι hιn).continuous
  ⟨BoundedContinuousFunction.mkOfBound
    ⟨fun t => ι (u.unit t), hιc.comp u.continuous_unit⟩ 2 fun t t' => by
      change dist (ι (u.unit t)) (ι (u.unit t')) ≤ 2
      refine (dist_le_norm_add_norm _ _).trans ?_
      rw [hιn, hιn]
      linarith [u.norm_le_one t, u.norm_le_one t'], by
    refine continuous_iff_continuousAt.mpr fun g₀ => Metric.tendsto_nhds.mpr fun ε hε => ?_
    have hm : Tendsto (fun g : G => g₀⁻¹ * g) (𝓝 g₀) (𝓝 1) := by
      simpa only [inv_mul_cancel] using (continuous_const_mul g₀⁻¹).tendsto g₀
    filter_upwards [hm.eventually
      (eventually_norm_unit_translate_sub_le αJ ι u (half_pos hε))] with g hg
    rw [dist_eq_norm]
    refine lt_of_le_of_lt ((BoundedContinuousFunction.norm_le (half_pos hε).le).mpr fun t => ?_)
      (half_lt_self hε)
    change ‖αM g (ι (u.unit t)) - αM g₀ (ι (u.unit t))‖ ≤ ε / 2
    have h1 : αJ g (u.unit t) = αJ g₀ (αJ (g₀⁻¹ * g) (u.unit t)) := by
      have h := DFunLike.congr_fun (map_mul αJ.toMonoidHom g₀ (g₀⁻¹ * g)) (u.unit t)
      rwa [mul_inv_cancel_left] at h
    rw [← hιg, ← hιg, ← map_sub, hιn, h1, ← map_sub, αJ.norm_toMonoidHom]
    exact hg t⟩

@[simp] theorem unitFns_val (hι : Function.Injective ι) (hιg : ∀ g k, ι (αJ g k) = αM g (ι k))
    {S : Set M} (u : QuasicentralUnit αJ ι S) (t : T) :
    (unitFns αJ αM ι hι hιg u).val t = ι (u.unit t) := rfl

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [αJ.StronglyContinuous] in
theorem isSelfAdjoint_unit {S : Set M} (u : QuasicentralUnit αJ ι S) (t : T) :
    IsSelfAdjoint (u.unit t) := by
  obtain ⟨b, hb⟩ := u.positive t
  rw [hb]
  exact IsSelfAdjoint.star_mul_self b

theorem isSelfAdjoint_unitFns (hι : Function.Injective ι)
    (hιg : ∀ g k, ι (αJ g k) = αM g (ι k)) {S : Set M} (u : QuasicentralUnit αJ ι S) :
    IsSelfAdjoint (unitFns αJ αM ι hι hιg u) :=
  Subtype.ext (BoundedContinuousFunction.ext fun t => (isSelfAdjoint_unit αJ ι u t).map ι)

end Unit

section Calculus

variable {G M : Type*} [Group G] [TopologicalSpace G] [CStarAlgebra M]
  (αM : IsometricAction ℂ G M) [αM.PreservesStar]
  {X : Type*} [TopologicalSpace X] (e : X → ℝ) (he : IsOpenEmbedding e)

local notation "T" => Set.Ici (1 : ℝ)

def unitCalculus (U : contFns αM) [IsStarNormal U] : C₀(X, ℂ) →⋆ₙₐ[ℂ] contFns αM where
  toFun f := cfc (extendZero e f) U
  map_smul' c f := by
    change cfc (extendZero e (c • f)) U = c • cfc (extendZero e f) U
    rw [extendZero_smul e he]
    exact cfc_smul c (extendZero e f) U (continuous_extendZero e he f).continuousOn
  map_zero' := by
    change cfc (extendZero e 0) U = 0
    rw [extendZero_zero e he]
    exact cfc_const_zero ℂ U
  map_add' f f' := by
    change cfc (extendZero e (f + f')) U = cfc (extendZero e f) U + cfc (extendZero e f') U
    rw [extendZero_add e he]
    exact cfc_add U (extendZero e f) (extendZero e f') (continuous_extendZero e he f).continuousOn
      (continuous_extendZero e he f').continuousOn
  map_mul' f f' := by
    change cfc (extendZero e (f * f')) U = cfc (extendZero e f) U * cfc (extendZero e f') U
    rw [extendZero_mul e he]
    exact cfc_mul (extendZero e f) (extendZero e f') U (continuous_extendZero e he f).continuousOn
      (continuous_extendZero e he f').continuousOn
  map_star' f := by
    rw [extendZero_star e he]
    exact cfc_star (extendZero e f) U

theorem unitCalculus_apply (U : contFns αM) [IsStarNormal U] (f : C₀(X, ℂ)) :
    unitCalculus αM e he U f = cfc (extendZero e f) U := rfl

theorem unitCalculus_val (U : contFns αM) [IsStarNormal U] (f : C₀(X, ℂ)) (t : T)
    [IsStarNormal (U.val t)] : (unitCalculus αM e he U f).val t = cfc (extendZero e f) (U.val t) := by
  have : IsStarNormal (evalFns αM t U) := ‹IsStarNormal (U.val t)›
  exact StarAlgHom.map_cfc (S := ℂ) (evalFns αM t) (extendZero e f) U
    (continuous_extendZero e he f).continuousOn (continuous_evalFns αM t) inferInstance this

end Calculus

theorem cfc_mem_range_of_isSelfAdjoint {J M : Type*} [NonUnitalCStarAlgebra J] [CStarAlgebra M]
    (ι : J →⋆ₙₐ[ℂ] M) (hι : Function.Injective ι) {k : J} (hk : IsSelfAdjoint k) (g : ℂ → ℂ)
    (hg : Continuous g) (hg0 : g 0 = 0) : cfc g (ι k) ∈ range ι := by
  have hιc : Continuous ι :=
    (AddMonoidHomClass.isometry_of_norm ι fun k => NonUnitalStarAlgHom.norm_map ι hι k).continuous
  have : IsStarNormal k := hk.isStarNormal
  have h := NonUnitalStarAlgHom.map_cfcₙ (S := ℂ) ι g k hg.continuousOn hg0 hιc hk.isStarNormal
    (hk.map ι).isStarNormal
  exact ⟨cfcₙ g k, h.trans (cfcₙ_eq_cfc hg.continuousOn hg0)⟩

end Bost.Asymptotic
