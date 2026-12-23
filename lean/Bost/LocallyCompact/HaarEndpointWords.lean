module

public import Bost.LocallyCompact.HaarWords
public import Bost.LocallyCompact.HaarWordDensity
public import Mathlib.Data.List.OfFn

@[expose] public section

noncomputable section
open MeasureTheory MeasureTheory.Measure

namespace Bost.LocallyCompact.HaarWords

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

private def snocEquiv (n : ℕ) : ((Fin n → HaarLabel G) × HaarLabel G) ≃ᵐ (Fin (n+1) → HaarLabel G) :=
  MeasurableEquiv.prodComm.trans (MeasurableEquiv.piFinSuccAbove (fun _ => HaarLabel G) (Fin.last n)).symm

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [BorelSpace G] in
private theorem snocEquiv_apply (n : ℕ) (u : (Fin n → HaarLabel G) × HaarLabel G) :
    snocEquiv n u = Fin.snoc u.1 u.2 := by
  simp [snocEquiv, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]
  exact ⟨rfl,rfl⟩

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [BorelSpace G] in
private theorem measurePreserving_snocEquiv (ν : Measure (HaarLabel G)) [SigmaFinite ν] (n : ℕ) :
    MeasurePreserving (snocEquiv n) ((wordMeasure ν n).prod ν) (wordMeasure ν (n+1)) := by
  have h := measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => ν) (Fin.last n)
  change MeasurePreserving (((MeasurableEquiv.piFinSuccAbove (fun _ => HaarLabel G) (Fin.last n)).symm) ∘
    Prod.swap) _ _
  exact (h.symm (MeasurableEquiv.piFinSuccAbove _ _)).comp measurePreserving_swap

private theorem ofFn_snoc {A : Type*} {n : ℕ} (u : Fin n → A) (g : A) :
    List.ofFn (Fin.snoc u g) = List.ofFn u ++ [g] := by
  rw [show Fin.snoc u g = Fin.append u (fun _ : Fin 1 => g) from by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · exact (Fin.snoc_last (α := fun _ : Fin (n+1) => A) g u).trans (Fin.append_right u (fun _ : Fin 1 => g) 0).symm
    · exact (Fin.snoc_castSucc (α := fun _ : Fin (n+1) => A) g u j).trans
        (Fin.append_left u (fun _ : Fin 1 => g) j).symm]
  rw [List.ofFn_fin_append]
  simp [List.ofFn_succ]

def taggedEndpoint (n : ℕ) (u : Fin n → HaarLabel G) : HaarLabel G := endpoint (List.ofFn u)

omit [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
@[simp] theorem taggedEndpoint_snoc {n : ℕ} (u : Fin n → HaarLabel G) (g : HaarLabel G) :
    taggedEndpoint (n+1) (Fin.snoc u g) = HaarLabel.mul (taggedEndpoint n u) g := by
  unfold taggedEndpoint
  rw [ofFn_snoc, endpoint_append]
  simp [endpoint]

omit [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G]
    [BorelSpace G] in
@[simp] theorem taggedEndpoint_snoc_star {n : ℕ} (u : Fin n → HaarLabel G) :
    taggedEndpoint (n+1) (Fin.snoc u HaarLabel.star) = taggedEndpoint n u := by simp

omit [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G]
    [BorelSpace G] in
@[simp] theorem taggedEndpoint_snoc_group {n : ℕ} (u : Fin n → HaarLabel G) (g : G) :
    taggedEndpoint (n+1) (Fin.snoc u (HaarLabel.ofGroup g)) = HaarLabel.ofGroup (groupEndpoint n u * g) := by
  rw [taggedEndpoint_snoc]
  change HaarLabel.mul (taggedEndpoint n u) (HaarLabel.ofGroup g) =
    HaarLabel.ofGroup (HaarLabel.groupValue (taggedEndpoint n u) * g)
  cases taggedEndpoint n u <;> simp [HaarLabel.mul, HaarLabel.groupValue, HaarLabel.ofGroup]

omit [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G]
    [BorelSpace G] in
theorem taggedEndpoint_eq_star_iff {n : ℕ} (u : Fin n → HaarLabel G) :
    taggedEndpoint n u = HaarLabel.star ↔ u = fun _ => HaarLabel.star := by
  induction n with
  | zero => simp [taggedEndpoint, endpoint, Subsingleton.elim u (fun _ => HaarLabel.star)]
  | succ n ih =>
    conv_lhs => rw [← Fin.snoc_init_self u]
    rw [taggedEndpoint_snoc, HaarLabel.mul_eq_star, ih]
    constructor
    · rintro ⟨hu,hg⟩
      calc
        u = Fin.snoc (Fin.init u) (u (Fin.last n)) := (Fin.snoc_init_self u).symm
        _ = _ := by
          rw [hu, hg]
          funext i
          refine Fin.lastCases ?_ (fun j => ?_) i
          · exact Fin.snoc_last (α := fun _ : Fin (n+1) => HaarLabel G) _ _
          · exact Fin.snoc_castSucc (α := fun _ : Fin (n+1) => HaarLabel G) _ _ j
    · intro h
      rw [h]
      exact ⟨rfl,rfl⟩

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G]
    [BorelSpace G] in
theorem wordMeasure_snoc_split (μ : Measure G) [SigmaFinite μ] (n : ℕ) :
    wordMeasure (HaarLabel.measure μ) (n+1) =
      (wordMeasure (HaarLabel.measure μ) n).map (fun u => Fin.snoc u HaarLabel.star) +
      ((wordMeasure (HaarLabel.measure μ) n).prod μ).map
        (fun z => Fin.snoc z.1 (HaarLabel.ofGroup z.2)) := by
  let ν := HaarLabel.measure μ
  let ξ := wordMeasure ν n
  let e := snocEquiv (G := G) n
  have hmap : (ξ.prod ν).map e = wordMeasure ν (n+1) := (measurePreserving_snocEquiv ν n).map_eq
  have hgroup : ξ.prod (μ.map HaarLabel.ofGroup) =
      (ξ.prod μ).map (Prod.map id HaarLabel.ofGroup) := by
    rw [← Measure.map_prod_map ξ μ measurable_id HaarLabel.measurableEmbedding_ofGroup.measurable, map_id]
  rw [← hmap]
  change (ξ.prod (Measure.dirac HaarLabel.star + Measure.map HaarLabel.ofGroup μ)).map e = _
  let : SigmaFinite (μ.map (HaarLabel.ofGroup (G := G))) :=
    HaarLabel.measurableEmbedding_ofGroup.sigmaFinite_map
  rw [Measure.prod_add, Measure.map_add _ _ e.measurable, Measure.prod_dirac, hgroup,
    Measure.map_map e.measurable measurable_prodMk_right,
    Measure.map_map e.measurable (measurable_id.prodMap HaarLabel.measurableEmbedding_ofGroup.measurable)]
  simp only [Function.comp_def, e, snocEquiv_apply, Prod.map_fst, Prod.map_snd, id_eq, ξ, ν]

theorem measurable_taggedEndpoint (n : ℕ) : Measurable (taggedEndpoint (G := G) n) := by
  induction n with
  | zero =>
    have he : taggedEndpoint (G := G) 0 = fun _ => HaarLabel.star := by
      funext u
      simp [taggedEndpoint, endpoint]
    rw [he]
    exact measurable_const
  | succ n ih =>
    let e := snocEquiv (G := G) n
    let d := MeasurableEquiv.prodSumDistrib (Fin n → HaarLabel G) Unit G
    let F := (taggedEndpoint (G := G) (n+1) ∘ e) ∘ d.symm
    have ha : Measurable (F ∘ Sum.inl) := by
      have he : F ∘ Sum.inl =
            taggedEndpoint n ∘ Prod.fst := by
        funext z
        rcases z with ⟨u, ⟨⟩⟩
        change taggedEndpoint (n+1) (e (u,HaarLabel.star)) = taggedEndpoint n u
        rw [show e (u,HaarLabel.star) = _ from snocEquiv_apply n (u,HaarLabel.star), taggedEndpoint_snoc_star]
      rw [he]
      exact ih.comp measurable_fst
    have hb : Measurable (F ∘ Sum.inr) := by
      have he : F ∘ Sum.inr =
            fun z : (Fin n → HaarLabel G) × G => HaarLabel.ofGroup (groupEndpoint n z.1 * z.2) := by
        funext z
        change taggedEndpoint (n+1) (e (z.1,HaarLabel.ofGroup z.2)) = _
        rw [show e (z.1,HaarLabel.ofGroup z.2) = _ from snocEquiv_apply n (z.1,HaarLabel.ofGroup z.2),
          taggedEndpoint_snoc_group]
      rw [he]
      exact HaarLabel.measurableEmbedding_ofGroup.measurable.comp
        (((continuous_groupEndpoint n).measurable.comp measurable_fst).mul measurable_snd)
    have hs : Measurable F := by
      convert ha.sumElim hb using 1
      funext z
      cases z <;> rfl
    have he : F ∘ (d ∘ e.symm) = taggedEndpoint (G := G) (n+1) := by
      funext u
      simp only [F, Function.comp_def, MeasurableEquiv.symm_apply_apply, MeasurableEquiv.apply_symm_apply]
    rw [← he]
    exact hs.comp (d.measurable.comp e.symm.measurable)

section Pushforward

variable [T2Space G] {R : Type*} [NormedAddCommGroup R] [NormedSpace ℝ R] [CompleteSpace R]
  (μ : Measure G) [SigmaFinite μ] [IsMulLeftInvariant μ]

omit [Group G] [IsTopologicalGroup G] in
private theorem measurableEmbedding_appendStar (n : ℕ) :
    MeasurableEmbedding (fun u : Fin n → HaarLabel G =>
      Fin.snoc (α := fun _ : Fin (n+1) => HaarLabel G) u HaarLabel.star) := by
  simpa only [Function.comp_def, snocEquiv_apply, id_eq] using
    (snocEquiv (G := G) n).measurableEmbedding.comp
      (MeasurableEmbedding.id.prodMk_right (HaarLabel.star : HaarLabel G))

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G]
    [BorelSpace G] in
omit [T2Space G] in
private theorem measurableEmbedding_appendGroup (n : ℕ) :
    MeasurableEmbedding (fun z : (Fin n → HaarLabel G) × G =>
      Fin.snoc (α := fun _ : Fin (n+1) => HaarLabel G) z.1 (HaarLabel.ofGroup z.2)) := by
  simpa only [Function.comp_def, snocEquiv_apply, Prod.map_fst, Prod.map_snd, id_eq] using
    (snocEquiv (G := G) n).measurableEmbedding.comp
      (MeasurableEmbedding.id.prodMap HaarLabel.measurableEmbedding_ofGroup)

theorem exists_word_endpointDensity (n : ℕ) (f : (Fin n → HaarLabel G) → R)
    (hf : Integrable f (wordMeasure (HaarLabel.measure μ) n)) :
    ∃ a : R, ∃ q : G → R, Integrable q μ ∧
      ‖a‖ + (∫ h, ‖q h‖ ∂μ) ≤ (∫ u, ‖f u‖ ∂wordMeasure (HaarLabel.measure μ) n) ∧
      ∀ E : Set (HaarLabel G), MeasurableSet E →
      (∫ u in taggedEndpoint n ⁻¹' E, f u ∂wordMeasure (HaarLabel.measure μ) n) =
        E.indicator (fun _ => a) HaarLabel.star + ∫ h in HaarLabel.ofGroup ⁻¹' E, q h ∂μ := by
  induction n with
  | zero =>
    let u₀ : Fin 0 → HaarLabel G := fun i => i.elim0
    refine ⟨f u₀, 0, integrable_zero _ _ _, ?_, fun E hE => ?_⟩
    · have he : (fun u => ‖f u‖) = fun _ => ‖f u₀‖ := by
        funext u
        rw [Subsingleton.elim u u₀]
      rw [he, integral_const]
      simp [wordMeasure, Measure.real, Measure.pi_empty_univ]
    rw [← integral_indicator ((measurable_taggedEndpoint 0) hE)]
    have he : (taggedEndpoint 0 ⁻¹' E).indicator f = fun _ => E.indicator (fun _ => f u₀) HaarLabel.star := by
      funext u
      rw [Subsingleton.elim u u₀]
      by_cases hs : HaarLabel.star ∈ E
      · rw [Set.indicator_of_mem hs, Set.indicator_of_mem (show u₀ ∈ taggedEndpoint 0 ⁻¹' E by
          simpa [taggedEndpoint, endpoint] using hs)]
      · rw [Set.indicator_of_notMem hs, Set.indicator_of_notMem (show u₀ ∉ taggedEndpoint 0 ⁻¹' E by
          simpa [taggedEndpoint, endpoint] using hs)]
    rw [he, integral_const]
    simp [wordMeasure, Measure.real, Measure.pi_empty_univ]
  | succ n ih =>
    let ν := HaarLabel.measure μ
    let ξ := wordMeasure ν n
    let eS : (Fin n → HaarLabel G) → (Fin (n+1) → HaarLabel G) := fun u => Fin.snoc u HaarLabel.star
    let eH : ((Fin n → HaarLabel G) × G) → (Fin (n+1) → HaarLabel G) := fun z => Fin.snoc z.1 (HaarLabel.ofGroup z.2)
    let b := groupEndpoint (G := G) n
    have hb : Measurable b := (continuous_groupEndpoint n).measurable
    have heS : MeasurableEmbedding eS := measurableEmbedding_appendStar n
    have heH : MeasurableEmbedding eH := measurableEmbedding_appendGroup n
    have hm : wordMeasure ν (n+1) = ξ.map eS + (ξ.prod μ).map eH := wordMeasure_snoc_split μ n
    obtain ⟨hfS,hfH⟩ := integrable_add_measure.mp (hm ▸ hf)
    have hk : Integrable (f ∘ eH) (ξ.prod μ) := heH.integrable_map_iff.mp hfH
    obtain ⟨a,q,hq,hn,hS⟩ := ih (f ∘ eS) (heS.integrable_map_iff.mp hfS)
    let D := endpointDensity ξ b (f ∘ eH)
    have hD : Integrable D μ := integrable_endpointDensity ξ μ b hb hk
    refine ⟨a, q+D, hq.add hD, ?_, fun E hE => ?_⟩
    · have hnorm : (∫ h, ‖(q+D) h‖ ∂μ) ≤ (∫ h, ‖q h‖ ∂μ) + ∫ h, ‖D h‖ ∂μ := by
        rw [← integral_add hq.norm hD.norm]
        exact integral_mono (hq.add hD).norm (hq.norm.add hD.norm) fun h => norm_add_le _ _
      calc
        _ ≤ (‖a‖ + ∫ h, ‖q h‖ ∂μ) + ∫ h, ‖D h‖ ∂μ := by rw [add_assoc]; exact add_le_add le_rfl hnorm
        _ ≤ (∫ u, ‖(f ∘ eS) u‖ ∂ξ) + ∫ z, ‖(f ∘ eH) z‖ ∂ξ.prod μ :=
          add_le_add hn (norm_endpointDensity_le ξ μ b hb hk)
        _ = _ := by
          rw [hm, integral_add_measure hfS.norm hfH.norm, heS.integral_map, heH.integral_map]
          rfl
    have hpre := (measurable_taggedEndpoint (n+1)) hE
    have hV : MeasurableSet (HaarLabel.ofGroup ⁻¹' E) := HaarLabel.measurableEmbedding_ofGroup.measurable hE
    rw [← integral_indicator hpre, hm, integral_add_measure (hfS.indicator hpre) (hfH.indicator hpre),
      heS.integral_map, heH.integral_map]
    have hs : (fun u => (taggedEndpoint (n+1) ⁻¹' E).indicator f (eS u)) =
        (taggedEndpoint n ⁻¹' E).indicator (f ∘ eS) := by
      funext u
      have he : taggedEndpoint (n+1) (eS u) = taggedEndpoint n u := taggedEndpoint_snoc_star u
      by_cases hu : taggedEndpoint n u ∈ E <;> simp [Set.indicator, he, hu]
    have hH : (fun z => (taggedEndpoint (n+1) ⁻¹' E).indicator f (eH z)) =
        ((fun z : (Fin n → HaarLabel G) × G => b z.1 * z.2) ⁻¹' (HaarLabel.ofGroup ⁻¹' E)).indicator (f ∘ eH) := by
      funext z
      have he : taggedEndpoint (n+1) (eH z) = HaarLabel.ofGroup (b z.1 * z.2) := taggedEndpoint_snoc_group z.1 z.2
      by_cases hz : HaarLabel.ofGroup (b z.1 * z.2) ∈ E <;> simp [Set.indicator, he, hz]
    simp only [Pi.add_apply]
    rw [hs, hH, integral_indicator ((measurable_taggedEndpoint n) hE), hS E hE,
      ← setIntegral_endpointDensity ξ μ b hb hk _ hV, integral_add hq.integrableOn hD.integrableOn, add_assoc]

omit [IsTopologicalGroup G] in
omit [μ.IsMulLeftInvariant] in
theorem word_endpointDensity_atom (n : ℕ) (f : (Fin n → HaarLabel G) → R)
    (a : R) (q : G → R)
    (h : ∀ E : Set (HaarLabel G), MeasurableSet E →
      (∫ u in taggedEndpoint n ⁻¹' E, f u ∂wordMeasure (HaarLabel.measure μ) n) =
        E.indicator (fun _ => a) HaarLabel.star + ∫ g in HaarLabel.ofGroup ⁻¹' E, q g ∂μ) :
    a = f (fun _ => HaarLabel.star) := by
  let u₀ : Fin n → HaarLabel G := fun _ => HaarLabel.star
  have he : taggedEndpoint n ⁻¹' ({HaarLabel.star} : Set (HaarLabel G)) = {u₀} := by
    ext u
    exact taggedEndpoint_eq_star_iff u
  have hG : HaarLabel.ofGroup ⁻¹' ({HaarLabel.star} : Set (HaarLabel G)) = ∅ := by
    ext g
    simp [HaarLabel.ofGroup, HaarLabel.star]
  have hm : wordMeasure (HaarLabel.measure μ) n {u₀} = 1 := by
    simp [wordMeasure, Measure.pi_singleton, u₀]
  have H := h {HaarLabel.star} (measurableSet_singleton _)
  rw [he, hG, setIntegral_empty, add_zero, Set.indicator_of_mem (Set.mem_singleton _)] at H
  rw [integral_singleton, Measure.real, hm, ENNReal.toReal_one, one_smul] at H
  exact H.symm

end Pushforward

end Bost.LocallyCompact.HaarWords
