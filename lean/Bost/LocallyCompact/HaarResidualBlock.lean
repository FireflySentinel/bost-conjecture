module

public import Bost.LocallyCompact.HaarResidualLocality
public import Bost.LocallyCompact.CosetKernelRows
public import Bost.LocallyCompact.HaarTaggedWordRows
public import Bost.LocallyCompact.HaarTaggedMerge

@[expose] public section

noncomputable section
open Set Filter MeasureTheory MeasureTheory.Measure MeasureTheory.VectorMeasure WithLp Bost.Analytic
open scoped NNReal

namespace Bost.LocallyCompact.HaarWords

open Bost.An Bost.An.Ops

variable {𝕜 A Y : Type*} {G X : Type} [RCLike 𝕜] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [NormedSpace ℝ A] [IsScalarTower ℝ 𝕜 A]
  [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A]
  [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [MeasurableSpace Y]
  [MulAction G X] [TopologicalSpace X] [ContinuousSMul G X] [DiscreteTopology X]
  [MeasurableSpace X] [BorelSpace X] [Countable X]
  (α : IsometricAction 𝕜 G A) [α.StronglyContinuous] (μ : Measure G) [SigmaFinite μ] [IsMulLeftInvariant μ]

local notation "B" => BanachUnitization 𝕜 (HaarCrossedProduct α μ)

private theorem integrable_duration_continuous {m : ℕ} {f : (Fin m → NNReal) → ℝ} (hf : Continuous f) :
    Integrable f (durationMeasure m 9) := by
  let E : Set (Fin m → NNReal) := Icc (fun _ => 0) (fun _ => 9)
  obtain ⟨M,hM⟩ := (isCompact_Icc : IsCompact E).bddAbove_image hf.norm.continuousOn
  refine (integrable_const M).mono' hf.aestronglyMeasurable ?_
  filter_upwards [ae_durationMeasure_sum_le m (by norm_num : (0:ℝ) ≤ 9)] with t ht
  have hE : t ∈ E := by
    refine ⟨fun i => (zero_le : (0:NNReal) ≤ t i),fun i => ?_⟩
    exact_mod_cast ((Finset.single_le_sum (s := Finset.univ) (f := fun j => (t j:ℝ))
      (fun j _ => NNReal.coe_nonneg (t j)) (Finset.mem_univ i)).trans ht)
  exact hM (mem_image_of_mem _ hE)

theorem exists_residualWordBlockRow {m l : ℕ} (p : B) {C : Conn G} {o : X}
    (hC : C.RespectsCosetLabels o)
    (initial : Fin (l+1) → X) (key : LabelKey X m l)
    {u₀ : Fin (m+1) → HaarLabel G} (hu₀ : u₀ ∈ labelBlock o initial key) :
    let τ := durationMeasure m 9
    let ν := wordMeasure (HaarLabel.measure μ) (m+1)
    ∃ P : B, ∀ (k : ResidualKind) (x : History G) (v : ℤ → ℝ), OpenCuts v →
      ∀ (I J : Finset ℤ) (read : (Fin m → NNReal) → Y), Measurable read →
    let F (u : Fin (m+1) → HaarLabel G) (t : Fin m → NNReal) := residualWordCoefficient k C x v I J u t
    let χ := F u₀
    let atom : Fin (m+1) → HaarLabel G := fun _ => HaarLabel.star
    let W := fun z => F z.1 z.2 • wordCoeff (unitizationAction α) (taggedCoefficient α p) (m+1) z.1
    Integrable χ τ ∧
      ∀ D : Set Y, MeasurableSet D →
        let E := cosetColumnCell (G := G) o initial key read D
        let Q := wordBlockRow α μ τ χ read P D
        scalarQuotient 𝕜 Q = ∫ t in (fun t => (atom,t)) ⁻¹' E, F atom t • (scalarQuotient 𝕜 p)^(m+1) ∂τ ∧
        ∀ B₀ : Set (HaarLabel G), MeasurableSet B₀ →
          (∫ g in HaarLabel.ofGroup ⁻¹' B₀, (ofLp Q).snd g ∂μ) =
            ∫ z in E ∩ (fun z => taggedEndpoint (m+1) z.1) ⁻¹' B₀, (ofLp (W z)).snd ∂ν.prod τ := by
  dsimp only
  let τ := durationMeasure m 9
  let ν := wordMeasure (HaarLabel.measure μ) (m+1)
  let atom : Fin (m+1) → HaarLabel G := fun _ => HaarLabel.star
  let W := wordCoeff (unitizationAction α) (taggedCoefficient α p) (m+1)
  let w := fun u => (ofLp (W u)).snd
  have hW : Integrable W ν := by
    simpa only [zero_mul,Real.exp_zero,one_smul] using
      (integrable_weighted_word (unitizationAction α) (taggedCoefficient α p) (HaarLabel.measure μ)
        (stronglyMeasurable_taggedCoefficient α p) (fun _ : G => 0) measurable_const (0:ℝ)
        (by simpa only [zero_mul,Real.exp_zero,one_mul] using (integrable_taggedCoefficient α p).norm) (m+1))
  have hw : Integrable w ν := (idealCoordinateCLM (𝕜 := 𝕜) (A := A)).integrable_comp hW
  have hw₀ : w atom = 0 := by
    change (ofLp (W atom)).snd = 0
    rw [show W atom = scalarSection 𝕜 ((scalarQuotient 𝕜 p)^(m+1)) from taggedWord_allStar α p _]
    rfl
  obtain ⟨P,_,hP⟩ := exists_cosetWordBlockCoefficient (Y := Y) α μ o initial key
    ((scalarQuotient 𝕜 p)^(m+1)) w hw hw₀
  refine ⟨P,fun k x v hv I J read hr => ?_⟩
  let F (u : Fin (m+1) → HaarLabel G) (t : Fin m → NNReal) := residualWordCoefficient k C x v I J u t
  let χ := F u₀
  have hχ : Integrable χ τ := integrable_duration_continuous (continuous_residualWordCoefficient_time k C x v I J u₀)
  refine ⟨hχ,fun D hD => ?_⟩
  let E := cosetColumnCell (G := G) o initial key read D
  let T₀ := (fun t => (atom,t)) ⁻¹' E
  have hE : MeasurableSet E := measurableSet_cosetColumnCell o initial key hr hD
  have hT₀ : MeasurableSet T₀ := (measurable_const.prodMk measurable_id) hE
  have hβ := hP τ χ hχ hr (hχ.smul_prod hw).swap D hD
  refine ⟨hβ.1.trans (integral_congr_ae ?_),fun B₀ hB₀ => (hβ.2 B₀ hB₀).trans (integral_congr_ae ?_)⟩
  · filter_upwards [ae_restrict_mem hT₀,ae_restrict_of_ae (ae_durationMeasure_positive m 9),
      ae_restrict_of_ae (ae_durationMeasure_sum_le m (by norm_num : (0:ℝ) ≤ 9))] with t ht hpos hle
    have ha : atom ∈ labelBlock o initial key := (show (atom,t) ∈ E from ht).1
    have he : labelKey o initial u₀ = labelKey o initial atom :=
      (mem_singleton_iff.mp hu₀).trans (mem_singleton_iff.mp ha).symm
    exact congrArg (fun r : ℝ => r • (scalarQuotient 𝕜 p)^(m+1))
      (residualWordCoefficient_eq_of_labelKey hC k x v I J initial he t (openCuts_kernelTimes v hv t hpos hle))
  · let Q₀ := E ∩ (fun z : (Fin (m+1) → HaarLabel G) × (Fin m → NNReal) => taggedEndpoint (m+1) z.1) ⁻¹' B₀
    have hsub : Q₀ ⊆ labelBlock (G := G) o initial key ×ˢ univ :=
      fun z hz => ⟨hz.1.1,mem_univ _⟩
    have hrestrict : (ν.prod τ).restrict Q₀ ≤ (ν.restrict (labelBlock o initial key)).prod τ := by
      calc
        _ ≤ (ν.prod τ).restrict (labelBlock o initial key ×ˢ univ) := Measure.restrict_mono hsub le_rfl
        _ = _ := by rw [← Measure.prod_restrict,Measure.restrict_univ]
    have hloc := (absolutelyContinuous_of_le hrestrict).ae_eq
      (ae_residualWordCoefficient_eq_on_labelBlock hC k x v hv I J initial key hu₀ ν)
    filter_upwards [hloc] with z hz
    change χ z.2 • w z.1 = F z.1 z.2 • w z.1
    exact congrArg (fun r : ℝ => r • w z.1) hz.symm

end Bost.LocallyCompact.HaarWords
