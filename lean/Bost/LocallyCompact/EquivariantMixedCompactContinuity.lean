module

public import Bost.Analytic.InternalTensorConnectionEquivariance
public import Bost.LocallyCompact.KasparovCycle

@[expose] public section

noncomputable section
open ContinuousLinearMap Filter Set

namespace Bost.Analytic.EquivariantHilbertModule

variable {𝕜 G B : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G]
    [NonUnitalNormedRing B] [NormedSpace 𝕜 B] [StarRing B] [CStarRing B]
    {β : IsometricAction 𝕜 G B} (E F : EquivariantHilbertModule β)

local notation "M" => E.hilbert
local notation "N" => F.hilbert
local notation "X" => E.hilbert.V →L[𝕜] F.hilbert.V

def mixedConjugation (g : G) : (X) →L[𝕜] (X) :=
  ((ContinuousLinearMap.compL 𝕜 (M).V (M).V (N).V).flip
    (E.act g⁻¹).toContinuousLinearEquiv.toContinuousLinearMap).comp
    (ContinuousLinearMap.compL 𝕜 (M).V (N).V (N).V (F.act g).toContinuousLinearEquiv.toContinuousLinearMap)

omit [TopologicalSpace G] in
theorem mixedConjugation_apply (g : G) (x : X) (y : (M).V) :
    E.mixedConjugation F g x y = F.act g (x (E.act g⁻¹ y)) := rfl

omit [TopologicalSpace G] in
theorem norm_mixedConjugation_apply (g : G) (x : X) : ‖E.mixedConjugation F g x‖=‖x‖ := by
  have h (g : G) (x : X) : ‖E.mixedConjugation F g x‖ ≤ ‖x‖ := by
    apply opNorm_le_bound _ (norm_nonneg _)
    intro y
    rw [mixedConjugation_apply,LinearIsometryEquiv.norm_map,← (E.act g⁻¹).norm_map y]
    exact x.le_opNorm _
  have he : E.mixedConjugation F g⁻¹ (E.mixedConjugation F g x)=x := by
    ext y
    simp only [mixedConjugation_apply,inv_inv,← E.act_mul,← F.act_mul,inv_mul_cancel,E.act_one,F.act_one]
  exact le_antisymm (h g x) ((congrArg norm he).symm.le.trans (h g⁻¹ _))

omit [TopologicalSpace G] in
theorem mixedConjugation_rankOne (g : G) (x : (N).V) (y : (M).V) :
    E.mixedConjugation F g ((M).mixedRankOne (N) x y) = (M).mixedRankOne (N) (F.act g x) (E.act g y) := by
  apply ContinuousLinearMap.ext
  intro z
  change F.act g ((N).right ((M).inner y (E.act g⁻¹ z)) x) =
    (N).right ((M).inner (E.act g y) z) (F.act g x)
  rw [F.act_right,← E.act_inner,E.act_inv]

variable [E.StronglyContinuous] [F.StronglyContinuous] [StarModule 𝕜 B]

theorem continuous_mixedConjugation_compact {x : X} (hx : x ∈ (M).mixedCompactOperators (N)) :
    Continuous (fun g : G => E.mixedConjugation F g x) := by
  let S : Submodule 𝕜 (X) :=
    { carrier := {z | Continuous fun g : G => E.mixedConjugation F g z}
      zero_mem' := by simp only [mem_ofPred, map_zero]; exact continuous_const
      add_mem' := fun {z w} hz hw => by
        change Continuous (fun t : G => E.mixedConjugation F t z) at hz
        change Continuous (fun t : G => E.mixedConjugation F t w) at hw
        change Continuous (fun t : G => E.mixedConjugation F t (z+w))
        exact (hz.add hw).congr (fun t => (map_add (E.mixedConjugation F t) z w).symm)
      smul_mem' := fun r z hz => by
        change Continuous (fun t : G => E.mixedConjugation F t z) at hz
        change Continuous (fun t : G => E.mixedConjugation F t (r • z))
        exact (hz.const_smul r).congr (fun t => (map_smul (E.mixedConjugation F t) r z).symm) }
  have hSpan : Submodule.span 𝕜 (range fun p : (N).V × (M).V => (M).mixedRankOne (N) p.1 p.2) ≤ S := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨u,v⟩,rfl⟩
    change Continuous fun g : G => E.mixedConjugation F g ((M).mixedRankOne (N) u v)
    simp only [mixedConjugation_rankOne]
    let H := ContinuousLinearMap.compL 𝕜 (M).V B (N).V
    exact (H.continuous.comp ((N).right.flip.continuous.comp (StronglyContinuous.continuous_orbit u))).clm_apply
      ((M).pairingCLM.continuous.comp (StronglyContinuous.continuous_orbit v))
  have hx' : x ∈ closure (S : Set (X)) := closure_mono hSpan hx
  apply continuous_iff_continuousAt.mpr
  intro g
  apply Metric.continuousAt_iff'.mpr
  intro ε hε
  obtain ⟨z,hz,hd⟩ := Metric.mem_closure_iff.mp hx' (ε/4) (by positivity)
  have hz' : Continuous fun t : G => E.mixedConjugation F t z := hz
  filter_upwards [Metric.continuousAt_iff'.mp hz'.continuousAt _ (half_pos hε)] with t ht
  have hiso (g : G) : Isometry (E.mixedConjugation F g) :=
    AddMonoidHomClass.isometry_of_norm _ (E.norm_mixedConjugation_apply F g)
  have h := dist_triangle4 (E.mixedConjugation F t x) (E.mixedConjugation F t z)
    (E.mixedConjugation F g z) (E.mixedConjugation F g x)
  rw [(hiso t).dist_eq,(hiso g).dist_eq,dist_comm z x] at h
  exact h.trans_lt (by linarith)

theorem continuous_mixedConjugation_uncurry_compact :
    Continuous (fun p : G × (M).mixedCompactOperators (N) => E.mixedConjugation F p.1 p.2.val) := by
  let U (g : G) : (M).mixedCompactOperators (N) →ₗ[𝕜] (M).mixedCompactOperators (N) :=
    ((E.mixedConjugation F g).toLinearMap.comp ((M).mixedCompactOperators (N)).subtype).codRestrict _
      (fun x => E.translateMixed_mem_compact F g x.property)
  have hIso (g : G) : Isometry (U g) := AddMonoidHomClass.isometry_of_norm _ (fun x => E.norm_mixedConjugation_apply F g x.val)
  have hCont (x : (M).mixedCompactOperators (N)) : Continuous fun g => U g x :=
    (E.continuous_mixedConjugation_compact F x.property).subtype_mk _
  exact continuous_subtype_val.comp (continuous_uncurry_isometric (fun g x => U g x) hIso hCont)

end Bost.Analytic.EquivariantHilbertModule
