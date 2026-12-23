module

public import Bost.LocallyCompact.C0CoefficientSumAction
public import Bost.LocallyCompact.HaarFunctoriality
public import Bost.LocallyCompact.HaarCompactDensity
public import Bost.Analytic.NonUnitalKDirectedLimit

@[expose] public section

noncomputable section
open Set Filter MeasureTheory MeasureTheory.Measure Topology
open scoped Classical ENNReal

namespace Bost.LocallyCompact


universe u v w

variable {𝕜 : Type} [RCLike 𝕜] {ι : Type v} {G : Type w} [Group G] {A : ι → Type u}
    [∀ i, NonUnitalNormedRing (A i)] [∀ i, NormedSpace 𝕜 (A i)]
    [∀ i, IsScalarTower 𝕜 (A i) (A i)] [∀ i, SMulCommClass 𝕜 (A i) (A i)]
    [∀ i, CompleteSpace (A i)] (α : ∀ i, IsometricAction 𝕜 G (A i))
    [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [∀ i, (α i).StronglyContinuous]
    (μ : Measure G) [IsMulLeftInvariant μ] [SFinite μ]

local notation "Coeffs" => c0CoefficientSum (𝕜 := 𝕜) (A := A)

local instance coefficientSumReal : NormedSpace ℝ Coeffs := NormedSpace.restrictScalars ℝ 𝕜 _

local instance coefficientSumRealTower : IsScalarTower ℝ 𝕜 Coeffs :=
  Real.isScalarTower

local instance coefficientSumRealMulTower : IsScalarTower ℝ Coeffs Coeffs where
  smul_assoc r a b := smul_assoc (algebraMap ℝ 𝕜 r) a b

local instance coefficientSumRealMulComm : SMulCommClass ℝ Coeffs Coeffs where
  smul_comm r a b := smul_comm (algebraMap ℝ 𝕜 r) a b

local notation "Haar" => HaarCrossedProduct (c0CoefficientAction α) μ

def haarC0Truncate (s : Finset ι) : Haar →ₙₐ[𝕜] Haar :=
  HaarCrossedProduct.mapCoefficients (c0CoefficientTruncate s) (continuous_c0CoefficientTruncate s)
    (c0CoefficientTruncate_equivariant α s)

theorem continuous_haarC0Truncate (s : Finset ι) : Continuous (haarC0Truncate α μ s) :=
  HaarCrossedProduct.continuous_mapCoefficients _ _ _

theorem haarC0Truncate_ae (s : Finset ι) (x : Haar) :
    (haarC0Truncate α μ s x : Haar) =ᵐ[μ] fun g => c0CoefficientTruncate s (x g) :=
  HaarCrossedProduct.coe_mapCoefficients _ _ _ _

theorem norm_haarC0Truncate_le (s : Finset ι) (x : Haar) : ‖haarC0Truncate α μ s x‖ ≤ ‖x‖ := by
  rw [HaarCrossedProduct.norm_eq, HaarCrossedProduct.norm_eq x]
  refine integral_mono_ae (haarC0Truncate α μ s x).integrable.norm x.integrable.norm ?_
  filter_upwards [haarC0Truncate_ae α μ s x] with g hg
  rw [hg]
  exact norm_c0CoefficientTruncate_le s (x g)

theorem haarC0Truncate_comp {s t : Finset ι} (hst : s ⊆ t) (x : Haar) :
    haarC0Truncate α μ t (haarC0Truncate α μ s x) = haarC0Truncate α μ s x := by
  apply HaarCrossedProduct.ext
  filter_upwards [haarC0Truncate_ae α μ t (haarC0Truncate α μ s x), haarC0Truncate_ae α μ s x] with g hg hsg
  rw [hg, hsg]
  exact DFunLike.congr_fun (c0CoefficientTruncate_comp hst) (x g)

def haarC0Stage (s : Finset ι) : NonUnitalSubalgebra 𝕜 Haar := (haarC0Truncate α μ s).range

theorem mem_haarC0Stage_iff (s : Finset ι) (x : Haar) :
    x ∈ haarC0Stage α μ s ↔ haarC0Truncate α μ s x = x := by
  constructor
  · rintro ⟨y, rfl⟩
    exact haarC0Truncate_comp α μ (Finset.Subset.refl s) y
  · exact fun h => ⟨x, h⟩

theorem isClosed_haarC0Stage (s : Finset ι) : IsClosed (haarC0Stage α μ s : Set Haar) := by
  have h : (haarC0Stage α μ s : Set Haar) = {x | haarC0Truncate α μ s x = x} :=
    Set.ext fun x => mem_haarC0Stage_iff α μ s x
  rw [h]
  exact isClosed_eq (continuous_haarC0Truncate α μ s) continuous_id

instance haarC0Stage_complete (s : Finset ι) : CompleteSpace ↥(haarC0Stage α μ s) :=
  (isClosed_haarC0Stage α μ s).completeSpace_coe

theorem haarC0Stage_mono : Monotone (haarC0Stage α μ) := by
  intro s t hst x
  rintro ⟨y, rfl⟩
  exact (mem_haarC0Stage_iff α μ t _).2 (haarC0Truncate_comp α μ hst y)

theorem mem_haarC0Stage_iff_ae (s : Finset ι) (x : Haar) :
    x ∈ haarC0Stage α μ s ↔ ∀ᵐ g ∂μ, x g ∈ c0CoefficientStage s := by
  rw [mem_haarC0Stage_iff]
  constructor
  · intro h
    rw [← range_c0CoefficientTruncate]
    have ha := haarC0Truncate_ae α μ s x
    rw [h] at ha
    filter_upwards [ha] with g hg
    exact ⟨x g, hg.symm⟩
  · intro h
    apply HaarCrossedProduct.ext
    filter_upwards [h, haarC0Truncate_ae α μ s x] with g hg h₁
    exact h₁.trans (c0CoefficientTruncate_eq_self hg)

private def finiteHaarCoefficients : Submodule 𝕜 Haar where
  carrier := ⋃ s, (haarC0Stage α μ s : Set Haar)
  zero_mem' := mem_iUnion.mpr ⟨∅, (haarC0Stage α μ ∅).zero_mem⟩
  add_mem' := by
    intro x y hx hy
    obtain ⟨s, hs⟩ := mem_iUnion.mp hx
    obtain ⟨t, ht⟩ := mem_iUnion.mp hy
    exact mem_iUnion.mpr ⟨s ∪ t, (haarC0Stage α μ (s ∪ t)).add_mem
      (haarC0Stage_mono α μ Finset.subset_union_left hs)
      (haarC0Stage_mono α μ Finset.subset_union_right ht)⟩
  smul_mem' := by
    intro r x hx
    obtain ⟨s, hs⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨s, (haarC0Stage α μ s).smul_mem r hs⟩

theorem dense_iUnion_haarC0Stage : Dense (⋃ s, (haarC0Stage α μ s : Set Haar)) := by
  intro f
  let R : Set ↥Coeffs := ⋃ s : Finset ι, {x | x ∈ c0CoefficientStage (𝕜 := 𝕜) (A := A) s}
  let T := finiteHaarCoefficients α μ
  change f ∈ T.topologicalClosure
  have hR : Dense (Submodule.span 𝕜 R : Set ↥Coeffs) :=
    (dense_iUnion_c0CoefficientStage (𝕜 := 𝕜) (A := A)).mono Submodule.subset_span
  refine map_L1_denseSpan_mem R hR T.topologicalClosure T.isClosed_topologicalClosure
    (ContinuousLinearMap.id 𝕜 (Lp Coeffs 1 μ)) ?_ f
  intro x hx S hS hμ
  obtain ⟨s, hs⟩ := mem_iUnion.mp hx
  apply T.le_topologicalClosure
  apply mem_iUnion.mpr
  refine ⟨s, (mem_haarC0Stage_iff_ae α μ s _).2 ?_⟩
  filter_upwards [indicatorConstLp_coeFn (p := 1) (hs := hS) (hμs := hμ) (c := x)] with g hg
  change indicatorConstLp 1 hS hμ x g ∈ c0CoefficientStage (𝕜 := 𝕜) (A := A) s
  rw [hg]
  by_cases h : g ∈ S
  · rw [indicator_of_mem h]
    change x ∈ c0CoefficientStage (𝕜 := 𝕜) (A := A) s at hs
    exact hs
  · rw [indicator_of_notMem h]
    exact zero_mem (c0CoefficientStage (𝕜 := 𝕜) (A := A) s)

theorem tendsto_haarC0Truncate (x : Haar) :
    Tendsto (fun s : Finset ι => haarC0Truncate α μ s x) atTop (𝓝 x) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.mp (dense_iUnion_haarC0Stage α μ x) (ε / 2) (half_pos hε)
  obtain ⟨s, hs⟩ := mem_iUnion.mp hy
  filter_upwards [eventually_ge_atTop s] with t hst
  have hy_t : haarC0Truncate α μ t y = y :=
    (mem_haarC0Stage_iff α μ t y).1 (haarC0Stage_mono α μ hst hs)
  have hle : dist (haarC0Truncate α μ t x) y ≤ dist x y := calc
    dist (haarC0Truncate α μ t x) y = ‖haarC0Truncate α μ t (x - y)‖ := by
      rw [map_sub, hy_t, dist_eq_norm]
    _ ≤ ‖x - y‖ := norm_haarC0Truncate_le α μ t (x - y)
    _ = dist x y := (dist_eq_norm _ _).symm
  have hdist : dist y x < ε / 2 := by rwa [dist_comm y x]
  exact (dist_triangle _ y x).trans_lt (by linarith only [hle, hdist, hxy])

open Bost.Analytic Bost.TopK

theorem range_subtype_nonUnitalSubalgebra {D : Type*} [NonUnitalNonAssocSemiring D] [Module 𝕜 D]
    (S : NonUnitalSubalgebra 𝕜 D) : ((NonUnitalSubalgebraClass.subtype S).range : Set D) = S := by
  ext x
  constructor
  · rintro ⟨⟨y, hy⟩, rfl⟩
    exact hy
  · intro hx
    exact ⟨⟨x, hx⟩, rfl⟩

def haarC0KExhaustion : NonUnitalKExhaustion 𝕜 (Finset ι) Haar (fun s => ↥(haarC0Stage α μ s)) where
  embed s := NonUnitalSubalgebraClass.subtype (haarC0Stage α μ s)
  isEmbedding _ := IsEmbedding.subtypeVal
  range_mono := by
    intro s t h x
    rintro ⟨⟨x, hx⟩, rfl⟩
    exact ⟨⟨x, haarC0Stage_mono α μ h hx⟩, rfl⟩
  isClosed_range s := by
    simpa only [range_subtype_nonUnitalSubalgebra] using isClosed_haarC0Stage α μ s
  dense_iUnion := by
    simpa only [range_subtype_nonUnitalSubalgebra] using dense_iUnion_haarC0Stage α μ

variable [BottData 𝕜] [NeZero (BottData.d 𝕜)]

def haarC0KLimitEquiv (j : ℤ) := (haarC0KExhaustion α μ).limitEquiv j

end Bost.LocallyCompact
