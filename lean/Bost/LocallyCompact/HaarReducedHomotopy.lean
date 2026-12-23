module

public import Bost.LocallyCompact.HaarReducedFunctoriality
public import Bost.LocallyCompact.HaarHomotopyFamily

@[expose] public section

noncomputable section
open Filter Set MeasureTheory MeasureTheory.Measure Topology
open scoped unitInterval

namespace Bost.LocallyCompact

open Analytic

variable {G A B T : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [NonUnitalCStarAlgebra B]
    [TopologicalSpace T] [FirstCountableTopology T]
    {α : IsometricAction ℂ G A} {β : IsometricAction ℂ G B}
    [α.StronglyContinuous] [β.StronglyContinuous] [α.PreservesStar] [β.PreservesStar]
    (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]
    (f : T → A →⋆ₙₐ[ℂ] B) (he : ∀ t g a, f t (α g a) = β g (f t a))

local notation "Aᵣ" => UniversalReducedHaarCrossedProduct α μ
local notation "Bᵣ" => UniversalReducedHaarCrossedProduct β μ

local instance familySourceCStar : NonUnitalCStarAlgebra ↥(Aᵣ) :=
  universalReducedHaarCStarAlgebra α μ

local instance familyTargetCStar : NonUnitalCStarAlgebra ↥(Bᵣ) :=
  universalReducedHaarCStarAlgebra β μ

local instance familySourceRing : NonUnitalNormedRing ↥(Aᵣ) :=
  (familySourceCStar (α := α) (μ := μ)).toNonUnitalNormedRing

local instance familyTargetRing : NonUnitalNormedRing ↥(Bᵣ) :=
  (familyTargetCStar (β := β) (μ := μ)).toNonUnitalNormedRing

local instance familySourceAddGroup : NormedAddCommGroup ↥(Aᵣ) :=
  (familySourceRing (α := α) (μ := μ)).toNormedAddCommGroup

local instance familyTargetAddGroup : NormedAddCommGroup ↥(Bᵣ) :=
  (familyTargetRing (β := β) (μ := μ)).toNormedAddCommGroup

local instance familySourceSemiring : NonUnitalNonAssocSemiring ↥(Aᵣ) :=
  (familySourceRing (α := α) (μ := μ)).toNonUnitalRing.toNonUnitalSemiring.toNonUnitalNonAssocSemiring

local instance familyTargetSemiring : NonUnitalNonAssocSemiring ↥(Bᵣ) :=
  (familyTargetRing (β := β) (μ := μ)).toNonUnitalRing.toNonUnitalSemiring.toNonUnitalNonAssocSemiring

local instance familySourceAction : DistribMulAction ℂ ↥(Aᵣ) :=
  (familySourceCStar (α := α) (μ := μ)).toNormedSpace.toModule.toDistribMulAction

local instance familyTargetAction : DistribMulAction ℂ ↥(Bᵣ) :=
  (familyTargetCStar (β := β) (μ := μ)).toNormedSpace.toModule.toDistribMulAction


def reducedHaarFamilyAt (t : T) : ↥(Aᵣ) →⋆ₙₐ[ℂ] ↥(Bᵣ) :=
  universalReducedHaarMap μ (f t) (he t)

omit [TopologicalSpace T] [FirstCountableTopology T] in
theorem norm_reducedHaarFamilyAt_le (t : T) (x : Aᵣ) : ‖reducedHaarFamilyAt μ f he t x‖ ≤ ‖x‖ :=
  NonUnitalStarAlgHom.norm_apply_le (reducedHaarFamilyAt μ f he t) x

omit [TopologicalSpace T] [FirstCountableTopology T] in
theorem dist_reducedHaarFamilyAt_le (t : T) (x y : Aᵣ) :
    dist (reducedHaarFamilyAt μ f he t x) (reducedHaarFamilyAt μ f he t y) ≤ dist x y := by
  rw [dist_eq_norm, dist_eq_norm, ← map_sub]
  exact norm_reducedHaarFamilyAt_le μ f he t (x - y)

private theorem continuous_reducedHaarFamilyAt_integrable
    (hf : Continuous fun p : T × A => f p.1 p.2) (a : HaarCrossedProduct α μ) :
    Continuous fun t => reducedHaarFamilyAt μ f he t (universalRegularHaarComparison α μ a) := by
  let f₀ (t : T) := (f t).toNonUnitalAlgHom
  have hf₀ : Continuous fun p : T × A => f₀ p.1 p.2 := hf
  have he₀ (t : T) (g : G) (a : A) : f₀ t (α g a) = β g (f₀ t a) := he t g a
  have hc := HaarCrossedProduct.continuous_familyAt_apply (μ := μ) f₀ hf₀
    (fun t a => NonUnitalStarAlgHom.norm_apply_le (f t) a) he₀ a
  have hreg : Continuous (universalRegularHaarComparison β μ) :=
    AddMonoidHomClass.continuous_of_bound (universalRegularHaarComparison β μ) 1
      (fun x => (norm_universalRegularHaarComparison_le β μ x).trans_eq (one_mul _).symm)
  exact (hreg.comp hc).congr (fun t => (universalReducedHaarMap_apply μ (f t) (he t) a).symm)

theorem continuous_reducedHaarFamilyAt (hf : Continuous fun p : T × A => f p.1 p.2) :
    Continuous fun p : T × ↥(Aᵣ) => reducedHaarFamilyAt μ f he p.1 p.2 := by
  apply continuous_iff_continuousAt.mpr
  intro p
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hε' : 0 < ε/4 := by positivity
  obtain ⟨_, ⟨a, rfl⟩, ha⟩ := Metric.mem_closure_iff.mp
    (denseRange_universalRegularHaarComparison α μ p.2) (ε/4) hε'
  let y := universalRegularHaarComparison α μ a
  have h₁ : ∀ᶠ z : T × ↥(Aᵣ) in 𝓝 p, dist z.2 p.2 < ε/4 :=
    Metric.tendsto_nhds.mp continuous_snd.continuousAt _ hε'
  have h₂ : ∀ᶠ z : T × ↥(Aᵣ) in 𝓝 p,
      dist (reducedHaarFamilyAt μ f he z.1 y) (reducedHaarFamilyAt μ f he p.1 y) < ε/4 :=
    Metric.tendsto_nhds.mp ((continuous_reducedHaarFamilyAt_integrable μ f he hf a).comp continuous_fst).continuousAt _ hε'
  filter_upwards [h₁,h₂] with z hz ht
  let F := reducedHaarFamilyAt μ f he z.1
  let H := reducedHaarFamilyAt μ f he p.1
  have h₃ : dist (F z.2) (F y) ≤ dist z.2 p.2 + dist p.2 y :=
    (dist_reducedHaarFamilyAt_le μ f he z.1 z.2 y).trans (dist_triangle _ _ _)
  have h₄ : dist (H y) (H p.2) ≤ dist y p.2 := dist_reducedHaarFamilyAt_le μ f he p.1 y p.2
  have ht' : dist (F y) (H y) < ε/4 := ht
  have hDist : dist (F z.2) (H p.2) ≤ dist (F z.2) (F y) + dist (F y) (H y) + dist (H y) (H p.2) :=
    (dist_triangle _ (H y) _).trans (add_le_add_left (dist_triangle _ (F y) _) _)
  have ha' : dist p.2 y < ε/4 := by simpa only [y, dist_comm] using ha
  rw [dist_comm y p.2] at h₄
  change dist (F z.2) (H p.2) < ε
  linarith

end Bost.LocallyCompact
