module

public import Bost.KK.Orbit.OpenSubgroupHaarMatrix
public import Mathlib.MeasureTheory.Measure.Continuity

@[expose] public noncomputable section

open scoped Classical ZeroAtInfty ENNReal symmDiff
open CategoryTheory MeasureTheory MeasureTheory.Measure Set Filter Topology

namespace Bost.KK.Orbit

open Analytic Statement LocallyCompact LocallyCompact.HaarCrossedProduct

universe u v
set_option backward.isDefEq.respectTransparency false
set_option allowUnsafeReducibility true
attribute [local reducible] Obj.res Obj.pullback StarObj

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [IsHaarMeasure μ] [SigmaFinite μ] [μ.InnerRegular]
  (U : OpenSubgroup G) (X : Obj.{u} 𝕜 U)

local notation "A" => X.alg.carrier
local notation "D" => GAlgebra.carrier (Obj.alg (indObj U X))
local notation "ν" => openSubgroupMeasure μ U
local notation "BA" => indAction U X
local notation "L" => HaarCrossedProduct X.alg.action ν
local notation "R" => HaarCrossedProduct BA μ
local notation "o" => origin U
local notation "MF" => haarMatrixFamily μ U X

def cellSubset (i : Cosets U) (E : Set G) (F : Finset (Cosets U)) : Set G :=
  {g | g∈E ∧ g⁻¹ • i ∈ F}

omit [LocallyCompactSpace G] [T2Space G] in
theorem measurable_cellSubset (i : Cosets U) {E : Set G} (hE : MeasurableSet E)
    (F : Finset (Cosets U)) : MeasurableSet (cellSubset U i E F) := by
  exact hE.inter ((F.finite_toSet.isClosed.preimage
    (continuous_inv.smul continuous_const : Continuous fun g : G => g⁻¹ • i)).measurableSet)

omit [LocallyCompactSpace G] [T2Space G] [BorelSpace G] [IsHaarMeasure μ] [SigmaFinite μ] [μ.InnerRegular] in
theorem cellSubset_finite (i : Cosets U) {E : Set G} (hE : μ E ≠ ∞)
    (F : Finset (Cosets U)) : μ (cellSubset U i E F) ≠ ∞ :=
  ne_top_of_le_ne_top hE (measure_mono fun _ h => h.1)

def cellIndicator (i : Cosets U) (a : A) {E : Set G} (hE : MeasurableSet E)
    (hf : μ E ≠ ∞) (F : Finset (Cosets U)) : R :=
  indicatorConstLp 1 (measurable_cellSubset U i hE F) (cellSubset_finite μ U i hf F)
    (HilbertModule.singletonSection i a)

omit [LocallyCompactSpace G] [T2Space G] [μ.InnerRegular] in
theorem cellIndicator_single_support (i j : Cosets U) (a : A) {E : Set G}
    (hE : MeasurableSet E) (hf : μ E ≠ ∞) :
    OrbitSupported μ U X i j (cellIndicator μ U X i a hE hf {j}) := by
  filter_upwards [indicatorConstLp_coeFn (p := 1) (μ := μ)
    (hs := measurable_cellSubset U i hE {j}) (hμs := cellSubset_finite μ U i hf {j})
    (c := HilbertModule.singletonSection i a)] with g hg
  change cellIndicator μ U X i a hE hf {j} g =
      (cellSubset U i E {j}).indicator (fun _ => HilbertModule.singletonSection i a) g at hg
  rw [hg]
  by_cases h : g ∈ cellSubset U i E {j}
  · rw [indicator_of_mem h]
    have he : g⁻¹ • i = j := Finset.mem_singleton.mp h.2
    have hg' : g • j = i := by rw [← he,smul_inv_smul]
    exact ⟨fun hn => (hn hg').elim,fun k hk => ite_eq_right hk⟩
  · rw [indicator_of_notMem h]
    exact ⟨fun _=>rfl,fun _ _=>rfl⟩

theorem cellIndicator_mem_span (i : Cosets U) (a : A) {E : Set G}
    (hE : MeasurableSet E) (hf : μ E ≠ ∞) (F : Finset (Cosets U)) :
    cellIndicator μ U X i a hE hf F ∈ Submodule.span 𝕜 (MF).coordinates := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    have h : cellSubset U i E ∅ = ∅ := by ext g; simp [cellSubset]
    have hz : cellIndicator μ U X i a hE hf ∅ = 0 := by
      apply HaarCrossedProduct.ext
      filter_upwards [indicatorConstLp_coeFn (p := 1) (μ := μ)
        (hs := measurable_cellSubset U i hE ∅) (hμs := cellSubset_finite μ U i hf ∅)
        (c := HilbertModule.singletonSection i a),HaarCrossedProduct.coe_zero (α := BA) (μ := μ)] with g hg h0
      change cellIndicator μ U X i a hE hf ∅ g = (cellSubset U i E ∅).indicator (fun _ => HilbertModule.singletonSection i a) g at hg
      rw [hg,h0,h]
      simp
    rw [hz]
    exact Submodule.zero_mem _
  | @insert j F hj ih =>
    have hd : Disjoint (cellSubset U i E {j}) (cellSubset U i E F) := by
      refine Set.disjoint_left.mpr fun g hg hF => ?_
      exact hj ((Finset.mem_singleton.mp hg.2) ▸ hF.2)
    have he : cellSubset U i E (insert j F) = cellSubset U i E {j} ∪ cellSubset U i E F := by
      ext g
      simp only [cellSubset,Set.mem_ofPred_eq,Set.mem_union,Finset.mem_insert,Finset.mem_singleton]
      tauto
    have hadd : cellIndicator μ U X i a hE hf (insert j F) =
      cellIndicator μ U X i a hE hf {j} + cellIndicator μ U X i a hE hf F := by
      apply HaarCrossedProduct.ext
      have hc (J : Finset (Cosets U)) : cellIndicator μ U X i a hE hf J =ᵐ[μ]
          (cellSubset U i E J).indicator (fun _ => HilbertModule.singletonSection i a) := indicatorConstLp_coeFn
      refine (hc (insert j F)).trans ?_
      refine Filter.EventuallyEq.trans ?_ ((HaarCrossedProduct.coe_add _ _).trans ((hc {j}).add (hc F))).symm
      exact ae_of_all _ fun g => by
        rw [he,Set.indicator_union_of_disjoint hd]
        rfl
    rw [hadd]
    apply Submodule.add_mem _ _ ih
    apply Submodule.subset_span
    exact ⟨i,j,cornerExtract μ U X i j (cellIndicator μ U X i a hE hf {j}),
      cornerEntry_extract_of_support μ U X i j _ (cellIndicator_single_support μ U X i j a hE hf)⟩

omit [LocallyCompactSpace G] [T2Space G] [μ.InnerRegular] in
theorem cellIndicator_tendsto (i : Cosets U) (a : A) {E : Set G}
    (hE : MeasurableSet E) (hf : μ E ≠ ∞) :
    Tendsto (cellIndicator μ U X i a hE hf) atTop
      (𝓝 (show R from indicatorConstLp 1 hE hf (HilbertModule.singletonSection i a))) := by
  let remainder (F : Finset (Cosets U)) := E \ cellSubset U i E F
  have hr : Antitone remainder := by
    intro F J h g hg
    exact ⟨hg.1,fun hz => hg.2 ⟨hz.1,h hz.2⟩⟩
  have hi : (⋂ F, remainder F) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro g hg
    have hx := Set.mem_iInter.mp hg {g⁻¹ • i}
    exact hx.2 ⟨hx.1,Finset.mem_singleton_self _⟩
  have ht := tendsto_measure_iInter_atTop (μ := μ)
    (s := remainder) (fun F => (hE.diff (measurable_cellSubset U i hE F)).nullMeasurableSet)
    hr ⟨∅,ne_top_of_le_ne_top hf (measure_mono fun _ h => h.1)⟩
  rw [hi,measure_empty] at ht
  have he (F : Finset (Cosets U)) : cellSubset U i E F ∆ E = remainder F := by
    ext g
    constructor
    · intro h
      rcases h with h | h
      · exact (h.2 h.1.1).elim
      · exact h
    · exact Or.inr
  change Tendsto (fun F => indicatorConstLp 1 (measurable_cellSubset U i hE F)
    (cellSubset_finite μ U i hf F) (HilbertModule.singletonSection i a)) atTop
    (𝓝 (indicatorConstLp 1 hE hf (HilbertModule.singletonSection i a)))
  apply tendsto_indicatorConstLp_set ENNReal.one_ne_top
  change Tendsto (fun F => μ (remainder F)) atTop (𝓝 0) at ht
  simpa only [he] using ht

end Bost.KK.Orbit
