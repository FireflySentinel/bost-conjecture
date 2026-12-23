module

public import Bost.Amenable.HigsonKasparovContinuousOperator

@[expose] public section

noncomputable section
open Set Filter Topology
open scoped CStarAlgebra ZeroAtInfty

namespace Bost.Amenable.HigsonKasparov

open Bost.Analytic Bost.Asymptotic Bost.KK ProperExtension Bost.Statement OAI.Pureness

universe u v

section Change

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {B : Bost.KK.Obj.{u} ℂ G} (E : HilbertObj B) {I : Type*}
  (T S : I → E.module.hilbert.adjointable)
  (h : ∀ a, (T a - S a).val ∈ E.module.hilbert.compactOperators)

def changeCentralUnit
    (w : QuasicentralUnit E.compacts.alg.action E.compactsInclusion (range T))
    (h : ∀ a, (T a - S a).val ∈ E.module.hilbert.compactOperators) :
    QuasicentralUnit E.compacts.alg.action E.compactsInclusion (range S) :=
  { w with
    central := by
      rintro x ⟨a, rfl⟩
      let := Bost.Statement.GAlgebra.toNonUnitalCStarAlgebra E.compacts.alg
      obtain ⟨k0, hk0⟩ : T a - S a ∈ range E.compactsInclusion :=
        (E.mem_range_compactsInclusion _).mpr (h a)
      have hι : Continuous E.compactsInclusion :=
        AddMonoidHomClass.continuous_of_bound E.compactsInclusion 1 fun x => by
          rw [one_mul]
          exact NonUnitalStarAlgHom.norm_apply_le _ x
      have hsa (t : Set.Ici (1 : ℝ)) : star (w.unit t) = w.unit t := by
        obtain ⟨b, hb⟩ := w.positive t
        rw [hb, star_mul, star_star]
      have hr : Tendsto (fun t => k0 * w.unit t - k0) atTop (𝓝 0) := by
        have h1 := (w.approximate (star k0)).star
        rw [star_zero] at h1
        refine h1.congr fun t => ?_
        rw [star_sub, star_mul, star_star, hsa]
      have hc : Tendsto (fun t => w.unit t * k0 - k0 * w.unit t) atTop (𝓝 0) := by
        have h1 := (w.approximate k0).sub hr
        rw [sub_zero] at h1
        exact h1.congr fun t => by abel
      have h2 := (hι.tendsto 0).comp hc
      rw [map_zero] at h2
      have h3 := (w.central (T a) ⟨a, rfl⟩).sub h2
      rw [sub_zero] at h3
      refine h3.congr fun t => ?_
      change E.compactsInclusion (w.unit t) * T a - T a * E.compactsInclusion (w.unit t) -
        E.compactsInclusion (w.unit t * k0 - k0 * w.unit t) = _
      rw [map_sub, map_mul, map_mul, hk0]
      noncomm_ring }

include h in
omit [IsTopologicalGroup G] in
theorem tendsto_change_section
    (w : QuasicentralUnit E.compacts.alg.action E.compactsInclusion (range T))
    (f : C₀(openCube 1, ℂ)) (a : I) (x : Set.Ici (1 : ℝ) → E.module.hilbert.adjointable)
    (hx : Tendsto (fun t => x t -
      cfc (extendZero cubeCoordinate f) (E.compactsInclusion (w.unit t)) * T a) atTop (𝓝 0)) :
    Tendsto (fun t => x t -
      cfc (extendZero cubeCoordinate f) (E.compactsInclusion (w.unit t)) * S a) atTop (𝓝 0) := by
  have h1 := hx.add (tendsto_cfc_unit_compact E w f _ (h a))
  rw [add_zero] at h1
  refine h1.congr fun t => ?_
  noncomm_ring

end Change

end Bost.Amenable.HigsonKasparov
