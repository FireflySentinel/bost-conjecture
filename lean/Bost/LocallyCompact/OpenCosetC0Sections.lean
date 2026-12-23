module

public import Bost.LocallyCompact.OpenInducedAction
public import Mathlib.Topology.Maps.Proper.Basic

@[expose] public section

noncomputable section
open Filter Set Topology ZeroAtInftyContinuousMap
open scoped ZeroAtInfty

namespace Bost.Analytic

variable {𝕜 G V : Type*} [NormedField 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup V] [NormedSpace 𝕜 V] (U : OpenSubgroup G)

local notation "X" => G ⧸ U.toSubgroup

omit [IsTopologicalGroup G] in
@[simp] theorem openCosetRepresentative_mk (x : X) : QuotientGroup.mk (openCosetRepresentative U x) = x := by
  have h := openCosetRepresentative_smul U x
  change QuotientGroup.mk (openCosetRepresentative U x * 1) = x at h
  simpa only [mul_one] using h

def openCosetCoordinate (g : G) : U :=
  ⟨(openCosetRepresentative U (QuotientGroup.mk g))⁻¹ * g,
    (QuotientGroup.eq (s := U.toSubgroup)).mp (openCosetRepresentative_mk U (QuotientGroup.mk g))⟩

theorem continuous_openCosetCoordinate : Continuous (openCosetCoordinate U) := by
  let : DiscreteTopology X := QuotientGroup.discreteTopology U.isOpen
  have hs : Continuous (openCosetRepresentative U) := continuous_of_discreteTopology
  have hc : Continuous (fun g : G => openCosetRepresentative U (QuotientGroup.mk g)) :=
    hs.comp QuotientGroup.continuous_mk
  exact (hc.inv.mul continuous_id).subtype_mk _

omit [IsTopologicalGroup G] in
@[simp] theorem openCosetCoordinate_mul (x : X) (u : U) :
    openCosetCoordinate U (openCosetRepresentative U x * (u : G)) = u := by
  apply Subtype.ext
  change (openCosetRepresentative U (QuotientGroup.mk (openCosetRepresentative U x * (u : G))))⁻¹ * _ = _
  rw [QuotientGroup.mk_mul_of_mem _ u.property, openCosetRepresentative_mk, inv_mul_cancel_left]

omit [IsTopologicalGroup G] in
theorem openCosetRepresentative_mul_coordinate (g : G) :
    openCosetRepresentative U (QuotientGroup.mk g) * (openCosetCoordinate U g : G) = g :=
  mul_inv_cancel_left _ _

def openCosetParametrization (x : X) : CocompactMap U G :=
  (Homeomorph.mulLeft (openCosetRepresentative U x)).toCocompactMap.comp
    ⟨⟨Subtype.val, continuous_subtype_val⟩, by
      apply CocompactMap.tendsto_of_forall_preimage
      intro D hD
      exact U.isClosed.isProperMap_subtypeVal.isCompact_preimage hD⟩

def c0ToOpenCosets (f : C₀(G, V)) : C₀(X, C₀(U, V)) where
  toFun x := f.comp (openCosetParametrization U x)
  continuous_toFun := by
    let : DiscreteTopology X := QuotientGroup.discreteTopology U.isOpen
    exact continuous_of_discreteTopology
  zero_at_infty' := by
    let : DiscreteTopology X := QuotientGroup.discreteTopology U.isOpen
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨D, hD, htail⟩ := hasBasis_cocompact.mem_iff.mp (Metric.tendsto_nhds.mp (zero_at_infty f) _ (half_pos hε))
    let q : G → X := QuotientGroup.mk
    have hqd : IsCompact (q '' D) := hD.image QuotientGroup.continuous_mk
    filter_upwards [hqd.compl_mem_cocompact] with x hx
    rw [dist_zero_right]
    refine ((BoundedContinuousFunction.norm_le (half_pos hε).le).mpr fun u => ?_).trans_lt (half_lt_self hε)
    have hq : q (openCosetRepresentative U x * (u : G)) = x := by
      change QuotientGroup.mk (openCosetRepresentative U x * (u : G)) = x
      rw [QuotientGroup.mk_mul_of_mem _ u.property, openCosetRepresentative_mk]
    have hu : openCosetRepresentative U x * (u : G) ∉ D := fun h =>
      hx ⟨_, h, hq⟩
    have h := htail hu
    change dist (f (openCosetRepresentative U x * (u : G))) 0 < ε / 2 at h
    rw [dist_zero_right] at h
    exact h.le

@[simp] theorem c0ToOpenCosets_apply (f : C₀(G, V)) (x : X) (u : U) :
    c0ToOpenCosets U f x u = f (openCosetRepresentative U x * (u : G)) := rfl

def openCosetsToC0 (f : C₀(X, C₀(U, V))) : C₀(G, V) where
  toFun g := f (QuotientGroup.mk g) (openCosetCoordinate U g)
  continuous_toFun := by
    let q : G → X := QuotientGroup.mk
    have h : Continuous (fun g => (f (q g)).toBCF) :=
      isometry_toBCF.continuous.comp (f.continuous.comp QuotientGroup.continuous_mk)
    exact continuous_eval.comp (h.prodMk (continuous_openCosetCoordinate U))
  zero_at_infty' := by
    classical
    let : DiscreteTopology X := QuotientGroup.discreteTopology U.isOpen
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨D, hD, htail⟩ := hasBasis_cocompact.mem_iff.mp (Metric.tendsto_nhds.mp (zero_at_infty f) _ (half_pos hε))
    choose E hE htailE using fun x : X => hasBasis_cocompact.mem_iff.mp
      (Metric.tendsto_nhds.mp (zero_at_infty (f x)) ε hε)
    let S : Set G := ⋃ x ∈ D, (fun u : U => openCosetRepresentative U x * (u : G)) '' E x
    have hS : IsCompact S := (isCompact_iff_finite.mp hD).isCompact_biUnion fun x _ =>
      (hE x).image (continuous_const.mul continuous_subtype_val)
    filter_upwards [hS.compl_mem_cocompact] with g hg
    change dist (f (QuotientGroup.mk g) (openCosetCoordinate U g)) 0 < ε
    let x : X := QuotientGroup.mk g
    let u := openCosetCoordinate U g
    by_cases hx : x ∈ D
    · have hu : u ∉ E x := fun hu => hg (mem_iUnion₂.mpr ⟨x, hx, u, hu, openCosetRepresentative_mul_coordinate U g⟩)
      exact htailE x hu
    · have ht := htail hx
      change dist (f x) 0 < ε / 2 at ht
      rw [dist_zero_right] at ht ⊢
      exact ((f x).toBCF.norm_coe_le_norm u).trans_lt (ht.trans (half_lt_self hε))

@[simp] theorem openCosetsToC0_apply (f : C₀(X, C₀(U, V))) (g : G) :
    openCosetsToC0 U f g = f (QuotientGroup.mk g) (openCosetCoordinate U g) := rfl

def openCosetC0Equiv : C₀(G, V) ≃ₗᵢ[𝕜] C₀(X, C₀(U, V)) where
  toFun := c0ToOpenCosets U
  invFun := openCosetsToC0 U
  left_inv f := ZeroAtInftyContinuousMap.ext fun g => by
    rw [openCosetsToC0_apply, c0ToOpenCosets_apply, openCosetRepresentative_mul_coordinate]
  right_inv f := ZeroAtInftyContinuousMap.ext fun x => ZeroAtInftyContinuousMap.ext fun u => by
    rw [c0ToOpenCosets_apply, openCosetsToC0_apply, QuotientGroup.mk_mul_of_mem _ u.property,
      openCosetRepresentative_mk, openCosetCoordinate_mul]
  map_add' _ _ := ZeroAtInftyContinuousMap.ext fun _ => ZeroAtInftyContinuousMap.ext fun _ => rfl
  map_smul' _ _ := ZeroAtInftyContinuousMap.ext fun _ => ZeroAtInftyContinuousMap.ext fun _ => rfl
  norm_map' f := by
    apply le_antisymm
    · apply (BoundedContinuousFunction.norm_le (norm_nonneg f)).mpr
      intro x
      apply (BoundedContinuousFunction.norm_le (norm_nonneg f)).mpr
      intro u
      exact f.toBCF.norm_coe_le_norm (openCosetRepresentative U x * (u : G))
    · apply (BoundedContinuousFunction.norm_le (norm_nonneg (c0ToOpenCosets U f))).mpr
      intro g
      have hb := ((c0ToOpenCosets U f (QuotientGroup.mk g)).toBCF.norm_coe_le_norm (openCosetCoordinate U g)).trans
        ((c0ToOpenCosets U f).toBCF.norm_coe_le_norm (QuotientGroup.mk g))
      change ‖f g‖ ≤ ‖(c0ToOpenCosets U f).toBCF‖
      simpa only [toBCF_apply, c0ToOpenCosets_apply, openCosetRepresentative_mul_coordinate] using hb

end Bost.Analytic
