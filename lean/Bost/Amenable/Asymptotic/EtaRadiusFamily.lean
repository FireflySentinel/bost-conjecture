module

public import Bost.Amenable.Asymptotic.EtaRadius

@[expose] public section

noncomputable section
open Set Filter Topology TopologicalSpace ContinuousLinearMap
open scoped BoundedContinuousFunction

namespace Bost.Asymptotic

open Analytic Statement KK KK.Group Criterion.Universal

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] {B : Obj.{u} ℂ G} {E : HilbertObj B}

local instance : Fact (IsCStar ℂ B.alg.carrier) := ⟨B.admissible.2.1⟩

local instance : CStarAlgebra E.module.hilbert.adjointable :=
  HilbertModule.complexAdjointable E.module.hilbert

local instance : PartialOrder E.module.hilbert.adjointable := CStarAlgebra.spectralOrder _

local instance : StarOrderedRing E.module.hilbert.adjointable :=
  CStarAlgebra.spectralOrderedRing _

local instance : NonUnitalCStarAlgebra E.compacts.alg.carrier :=
  GAlgebra.toNonUnitalCStarAlgebra E.compacts.alg

variable {S : Set E.module.hilbert.adjointable}
  (w : QuasicentralUnit E.compacts.alg.action E.compactsInclusion S)

omit [IsTopologicalGroup G] [LocallyCompactSpace G] in
theorem tendsto_unit_compact (k : E.module.hilbert.adjointable)
    (hk : k.val ∈ E.module.hilbert.compactOperators) :
    Tendsto (fun t => unitPath w t * k - k) atTop (𝓝 0) := by
  obtain ⟨k₀, rfl⟩ := (E.mem_range_compactsInclusion k).mpr hk
  have h := (show Tendsto (fun j : E.compacts.alg.carrier => E.compactsInclusion j) (𝓝 0) (𝓝 0) from
    by
      have hc : Continuous fun j : E.compacts.alg.carrier => E.compactsInclusion j :=
        continuous_subtype_val (p := fun T => T ∈ compact E.module)
      simpa only [map_zero] using hc.tendsto 0).comp (w.approximate k₀)
  refine h.congr fun t => ?_
  simp only [Function.comp_apply, map_sub, map_mul]
  rfl

omit [IsTopologicalGroup G] [LocallyCompactSpace G] in
theorem tendsto_unit_commutator (F y : E.module.hilbert.adjointable) (hy : y ∈ S)
    (hF : F - y - 1 ∈ range E.compactsInclusion) :
    Tendsto (fun t => unitPath w t * F - F * unitPath w t) atTop (𝓝 0) := by
  have hk : (F - y - 1).val ∈ E.module.hilbert.compactOperators :=
    (E.mem_range_compactsInclusion _).mp hF
  have h1 := tendsto_unit_compact w _ hk
  have h2 : Tendsto (fun t => (F - y - 1) * unitPath w t - (F - y - 1)) atTop (𝓝 0) := by
    have h := (tendsto_unit_compact w _
      (KK.Uniqueness.star_val_mem_compact E.module.hilbert hk)).star
    rw [star_zero] at h
    refine h.congr fun t => ?_
    rw [star_sub, star_mul, star_star, (isSelfAdjoint_unitPath w t).star_eq]
  have h3 := (show Tendsto (fun t => unitPath w t * y - y * unitPath w t) atTop (𝓝 0) from
    w.central y hy).add (h1.sub h2)
  rw [sub_zero, add_zero] at h3
  refine h3.congr fun t => ?_
  noncomm_ring

omit [IsTopologicalGroup G] [LocallyCompactSpace G] in
theorem smul_val_mem_compact (c : ℂ) {T : E.module.hilbert.adjointable}
    (hT : T.val ∈ E.module.hilbert.compactOperators) :
    (c • T).val ∈ E.module.hilbert.compactOperators :=
  E.module.hilbert.compactOperators.smul_mem c hT

omit [IsTopologicalGroup G] [LocallyCompactSpace G] in
theorem unitPath_mem_compact (t : Set.Ici (1 : ℝ)) :
    (unitPath w t).val ∈ E.module.hilbert.compactOperators :=
  E.compactsInclusion_mem _

omit [IsTopologicalGroup G] [LocallyCompactSpace G] in
theorem etaRadius_negligible_commutator (F y : E.module.hilbert.adjointable) (hy : y ∈ S)
    (hF : F - y - 1 ∈ range E.compactsInclusion) (τ : ℝ) :
    Negligible E (etaRadius w τ * BoundedContinuousFunction.const (openCube 1) F -
      BoundedContinuousFunction.const (openCube 1) F * etaRadius w τ) := by
  refine ⟨fun x => ?_, ?_⟩
  · change (radiusBlend (unitPath w) τ x * F - F * radiusBlend (unitPath w) τ x).val ∈
      E.module.hilbert.compactOperators
    rw [radiusBlend_commutator]
    exact smul_val_mem_compact _ (E.module.hilbert.compactOperators.sub_mem
      (E.module.hilbert.mul_adjointable_mem_compact F (unitPath_mem_compact w _))
      (E.module.hilbert.adjointable_mul_mem_compact F (unitPath_mem_compact w _)))
  · exact tendsto_radiusBlend_commutator (norm_unitPath_le w) τ F
      (tendsto_unit_commutator w F y hy hF)

omit [IsTopologicalGroup G] [LocallyCompactSpace G] in
theorem etaRadius_negligible_absorb {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1)
    (k : E.module.hilbert.adjointable) (hk : k.val ∈ E.module.hilbert.compactOperators) :
    Negligible E (etaRadius w τ * (1 - etaRadius w τ) *
      BoundedContinuousFunction.const (openCube 1) k) := by
  refine ⟨fun x => ?_, ?_⟩
  · change (etaRadius w τ x * (1 - etaRadius w τ x) * k).val ∈ E.module.hilbert.compactOperators
    exact E.module.hilbert.adjointable_mul_mem_compact _ hk
  · exact tendsto_radiusBlend_absorb (nonneg_unitPath w) (norm_unitPath_le w) h0 h1 k
      (tendsto_unit_compact w k hk)

omit [IsTopologicalGroup G] [LocallyCompactSpace G] in
theorem translate_unitPath (g : G) (t : Set.Ici (1 : ℝ)) :
    E.module.translate g (unitPath w t) =
      E.compactsInclusion (E.compacts.alg.action g (w.unit t)) :=
  (E.compactsInclusion_equivariant g (w.unit t)).symm

omit [IsTopologicalGroup G] [LocallyCompactSpace G] in
theorem translate_radiusBlend (g : G) (u : Set.Ici (1 : ℝ) → E.module.hilbert.adjointable)
    (τ : ℝ) (x : openCube 1) :
    E.module.translate g (radiusBlend u τ x) =
      radiusBlend (fun t => E.module.translate g (u t)) τ x := by
  change multiplierAction E.module g
    ((rhoWeight x : ℂ) • (((1 - τ : ℝ) : ℂ) • u (rhoTime x) + (τ : ℂ) • 1)) = _
  rw [(multiplierAction E.module).smul_toMonoidHom, map_add,
    (multiplierAction E.module).smul_toMonoidHom,
    (multiplierAction E.module).smul_toMonoidHom, map_one]
  rfl

omit [IsTopologicalGroup G] [LocallyCompactSpace G] in
theorem norm_translate_unitPath_le (g : G) (t : Set.Ici (1 : ℝ)) :
    ‖E.module.translate g (unitPath w t)‖ ≤ 1 :=
  ((multiplierAction E.module).norm_toMonoidHom g _).trans_le (norm_unitPath_le w t)

omit [IsTopologicalGroup G] [LocallyCompactSpace G] in
theorem etaRadius_negligible_translate (g : G) (τ : ℝ) :
    Negligible E (translateFamily E g (etaRadius w τ) - etaRadius w τ) := by
  refine ⟨fun x => ?_, ?_⟩
  · change (E.module.translate g (radiusBlend (unitPath w) τ x) -
      radiusBlend (unitPath w) τ x).val ∈ E.module.hilbert.compactOperators
    rw [translate_radiusBlend, radiusBlend_sub]
    exact smul_val_mem_compact _ (E.module.hilbert.compactOperators.sub_mem
      (E.module.translate_mem_compact g (unitPath_mem_compact w _)) (unitPath_mem_compact w _))
  · have hZ : Tendsto (fun t => E.module.translate g (unitPath w t) - unitPath w t)
        atTop (𝓝 0) := by
      have h2 := (w.invariant {g} isCompact_singleton).tendsto_at (mem_singleton g)
      have hc : Continuous fun j : E.compacts.alg.carrier => E.compactsInclusion j :=
        continuous_subtype_val (p := fun T => T ∈ compact E.module)
      have h3 := (hc.tendsto 0).comp h2
      rw [map_zero] at h3
      refine h3.congr fun t => ?_
      rw [translate_unitPath, Function.comp_apply, map_sub]
      rfl
    refine (tendsto_radiusBlend_sub (norm_translate_unitPath_le w g) (norm_unitPath_le w) τ
      hZ).congr fun x => ?_
    rw [← translate_radiusBlend]
    rfl

theorem continuous_translate_unitFamily :
    Continuous fun g : G => translateFamily E g (unitFamily w) := by
  refine continuous_iff_continuousAt.mpr fun g₀ => Metric.tendsto_nhds.mpr fun ε hε => ?_
  have h := eventually_norm_unit_translate_sub_le E.compacts.alg.action E.compactsInclusion w
    (half_pos hε)
  have hm : Tendsto (fun g : G => g₀⁻¹ * g) (𝓝 g₀) (𝓝 1) := by
    have h := (continuous_const_mul g₀⁻¹).tendsto g₀
    rwa [inv_mul_cancel] at h
  filter_upwards [hm.eventually h] with g hg
  refine lt_of_le_of_lt ((BoundedContinuousFunction.dist_le (half_pos hε).le).mpr fun x => ?_)
    (half_lt_self hε)
  change dist (E.module.translate g (unitPath w (rhoTime x)))
    (E.module.translate g₀ (unitPath w (rhoTime x))) ≤ ε / 2
  rw [translate_unitPath, translate_unitPath, dist_eq_norm, ← map_sub]
  have e : E.compacts.alg.action g (w.unit (rhoTime x)) -
        E.compacts.alg.action g₀ (w.unit (rhoTime x)) =
      E.compacts.alg.action g₀ (E.compacts.alg.action (g₀⁻¹ * g) (w.unit (rhoTime x)) -
        w.unit (rhoTime x)) := by
    have hm : E.compacts.alg.action g₀ (E.compacts.alg.action (g₀⁻¹ * g) (w.unit (rhoTime x))) =
        E.compacts.alg.action (g₀ * (g₀⁻¹ * g)) (w.unit (rhoTime x)) :=
      (DFunLike.congr_fun (map_mul E.compacts.alg.action.toMonoidHom g₀ (g₀⁻¹ * g)) _).symm
    rw [mul_inv_cancel_left] at hm
    rw [map_sub, hm]
  rw [e]
  refine le_trans ?_ (hg (rhoTime x))
  exact (NonUnitalStarAlgHom.norm_apply_le E.compactsInclusion _).trans_eq
    (E.compacts.alg.action.norm_toMonoidHom g₀ _)

theorem etaRadius_continuous_translate {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1) :
    Continuous fun g : G => translateFamily E g (etaRadius w τ) := by
  refine continuous_iff_continuousAt.mpr fun g₀ => tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  refine squeeze_zero (fun _ => norm_nonneg _) (fun g => ?_)
    (tendsto_iff_norm_sub_tendsto_zero.mp ((continuous_translate_unitFamily w).tendsto g₀))
  refine (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr fun x => ?_
  change ‖E.module.translate g (radiusBlend (unitPath w) τ x) -
      E.module.translate g₀ (radiusBlend (unitPath w) τ x)‖ ≤
    ‖translateFamily E g (unitFamily w) - translateFamily E g₀ (unitFamily w)‖
  rw [translate_radiusBlend, translate_radiusBlend]
  exact norm_radiusBlend_sub_le (u := fun _ => E.module.translate g (unitPath w (rhoTime x)))
    (v := fun _ => E.module.translate g₀ (unitPath w (rhoTime x))) h0 h1
    (fun _ => (translateFamily E g (unitFamily w) -
      translateFamily E g₀ (unitFamily w)).norm_coe_le_norm x) x

theorem etaRadius_radius (F y : E.module.hilbert.adjointable) (hy : y ∈ S)
    (hF : F - y - 1 ∈ range E.compactsInclusion) {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1) :
    Radius F (etaRadius w τ) :=
  { toRadiusBounds := etaRadius_bounds w h0 h1
    commute := etaRadius_negligible_commutator w F y hy hF τ
    absorb := fun k hk => etaRadius_negligible_absorb w h0 h1 k hk
    translate := fun g => etaRadius_negligible_translate w g τ
    continuous_translate := etaRadius_continuous_translate w h0 h1 }

end Bost.Asymptotic
