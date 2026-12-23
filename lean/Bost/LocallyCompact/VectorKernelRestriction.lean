module

public import Bost.LocallyCompact.VectorKernelFiniteRelations

@[expose] public section

noncomputable section
open Set MeasureTheory MeasureTheory.VectorMeasure
open scoped ENNReal NNReal

namespace Bost.LocallyCompact.VectorKernelSampling

variable {X D : Type*} [MeasurableSpace X]
  [NormedRing D] [NormedAlgebra ℝ D] [CompleteSpace D]

namespace BoundedRows

variable {M N : ℝ≥0}

def restrictColumns (K : BoundedRows X D M) {E : Set X} (hE : MeasurableSet E) : BoundedRows X D M where
  rows x := (K.rows x).restrict E
  mass x := by
    rw [variation_restrict hE,Measure.restrict_apply_univ]
    exact (measure_mono (subset_univ E)).trans (K.mass x)
  measurable_eval F hF := by
    simp only [VectorMeasure.restrict_apply _ hE hF]
    exact K.measurable_eval _ (hF.inter hE)

theorem comp_restrictColumns (K : BoundedRows X D M) (L : BoundedRows X D N)
    {E : Set X} (hE : MeasurableSet E) :
    (K.comp (L.restrictColumns hE)).rows = ((K.comp L).restrictColumns hE).rows := by
  funext x
  ext F hF
  change (∫ᵛ y, ((L.rows y).restrict E) F ∂[rowMul; K.rows x]) = ((K.comp L).rows x).restrict E F
  rw [VectorMeasure.restrict_apply _ hE hF]
  simp_rw [VectorMeasure.restrict_apply _ hE hF]
  rfl

theorem comp_partition (K : BoundedRows X D M) (L : BoundedRows X D N)
    {E : Set X} (hE : MeasurableSet E) (x : X) :
    ((K.restrictColumns hE).comp L).rows x+((K.restrictColumns hE.compl).comp L).rows x = (K.comp L).rows x := by
  ext F hF
  change (∫ᵛ y in E, L.rows y F ∂[rowMul; K.rows x])+(∫ᵛ y in Eᶜ, L.rows y F ∂[rowMul; K.rows x]) =
    ∫ᵛ y, L.rows y F ∂[rowMul; K.rows x]
  have : IsFiniteMeasure (K.rows x).variation := ⟨(K.mass x).trans_lt ENNReal.coe_lt_top⟩
  have hn (y : X) : ‖L.rows y F‖ ≤ (N:ℝ) := by
    have : IsFiniteMeasure (L.rows y).variation := ⟨(L.mass y).trans_lt ENNReal.coe_lt_top⟩
    refine (norm_measure_le_variation (μ := L.rows y)).trans ?_
    simpa only [Measure.real,ENNReal.coe_toReal] using
      ENNReal.toReal_mono ENNReal.coe_ne_top ((measure_mono (subset_univ F)).trans (L.mass y))
  exact VectorMeasure.setIntegral_add_compl hE
    ((integrable_const (N:ℝ)).mono' (L.measurable_eval F hF).aestronglyMeasurable (ae_of_all _ hn))

theorem variation_comp_compression_sub_le (K : BoundedRows X D M) (L : BoundedRows X D N)
    {E : Set X} (hE : MeasurableSet E) (x : X) {ε : ℝ≥0} (hε : (K.rows x).variation Eᶜ ≤ ε) :
    (((K.comp L).restrictColumns hE).rows x-
      ((K.restrictColumns hE).comp (L.restrictColumns hE)).rows x).variation univ ≤ (↑(N*ε) : ℝ≥0∞) := by
  have he : ((K.comp L).restrictColumns hE).rows x-
      ((K.restrictColumns hE).comp (L.restrictColumns hE)).rows x =
        ((K.restrictColumns hE.compl).comp (L.restrictColumns hE)).rows x := by
    rw [← K.comp_restrictColumns L hE,← K.comp_partition (L.restrictColumns hE) hE x]
    exact add_sub_cancel_left _ _
  rw [he,ENNReal.coe_mul]
  have : IsFiniteMeasure (K.rows x).variation := ⟨(K.mass x).trans_lt ENNReal.coe_lt_top⟩
  let Q := (L.restrictColumns hE)
  change (composeRow ((K.rows x).restrict Eᶜ) Q.rows Q.mass Q.measurable_eval).variation univ ≤ _
  refine (variation_composeRow_le _ Q.rows Q.mass Q.measurable_eval).trans ?_
  rw [variation_restrict hE.compl,Measure.restrict_apply_univ]
  exact mul_le_mul_right hε _

theorem variation_comp_sub_left_le {M' : ℝ≥0} (K : BoundedRows X D M) (K' : BoundedRows X D M')
    (L : BoundedRows X D N) (x : X) {ε : ℝ≥0} (hε : (K.rows x-K'.rows x).variation univ ≤ ε) :
    ((K.comp L).rows x-(K'.comp L).rows x).variation univ ≤ (↑(N*ε) : ℝ≥0∞) := by
  have : IsFiniteMeasure (K.rows x).variation := ⟨(K.mass x).trans_lt ENNReal.coe_lt_top⟩
  have : IsFiniteMeasure (K'.rows x).variation := ⟨(K'.mass x).trans_lt ENNReal.coe_lt_top⟩
  have : IsFiniteMeasure (K.rows x-K'.rows x).variation := ⟨hε.trans_lt ENNReal.coe_lt_top⟩
  have he : (K.comp L).rows x-(K'.comp L).rows x =
      composeRow (K.rows x-K'.rows x) L.rows L.mass L.measurable_eval := by
    ext E hE
    have hnorm (y : X) : ‖L.rows y E‖ ≤ (N:ℝ) := by
      have : IsFiniteMeasure (L.rows y).variation := ⟨(L.mass y).trans_lt ENNReal.coe_lt_top⟩
      refine (norm_measure_le_variation (μ := L.rows y)).trans ?_
      simpa only [Measure.real,ENNReal.coe_toReal] using
        ENNReal.toReal_mono ENNReal.coe_ne_top ((measure_mono (subset_univ E)).trans (L.mass y))
    have hm : ∀ μ₀ : VectorMeasure X D, IsFiniteMeasure μ₀.variation →
        μ₀.Integrable (fun y => L.rows y E) := fun μ₀ h => by
      let := h
      exact (integrable_const (N:ℝ)).mono' (L.measurable_eval E hE).aestronglyMeasurable (ae_of_all _ hnorm)
    change (∫ᵛ y, L.rows y E ∂[rowMul; K.rows x])-(∫ᵛ y, L.rows y E ∂[rowMul; K'.rows x]) = _
    rw [composeRow_apply,VectorMeasure.integral_sub_vectorMeasure (hm _ inferInstance) (hm _ inferInstance)]
  rw [he,ENNReal.coe_mul]
  refine (variation_composeRow_le _ L.rows L.mass L.measurable_eval).trans ?_
  exact mul_le_mul_right hε _

theorem variation_comp_tail_le (K : BoundedRows X D M) (L : BoundedRows X D N)
    {E : Set X} (hE : MeasurableSet E) (x : X) {ε : ℝ≥0}
    (hK : (K.rows x).variation Eᶜ ≤ ε) (hL : ∀ y, (L.rows y).variation Eᶜ ≤ ε) :
    ((K.comp L).rows x).variation Eᶜ ≤ (↑((N+M)*ε) : ℝ≥0∞) := by
  rw [← Measure.restrict_apply_univ (s := Eᶜ),← variation_restrict hE.compl]
  have hpart := K.comp_partition (L.restrictColumns hE.compl) hE x
  change (((K.comp L).restrictColumns hE.compl).rows x).variation univ ≤ _
  rw [← K.comp_restrictColumns L hE.compl,← hpart]
  refine (variation_add_le _).trans ?_
  have : IsFiniteMeasure (K.rows x).variation := ⟨(K.mass x).trans_lt ENNReal.coe_lt_top⟩
  let L₀ : BoundedRows X D ε :=
    ⟨(L.restrictColumns hE.compl).rows,fun y => by
      change ((L.rows y).restrict Eᶜ).variation univ ≤ ε
      rw [variation_restrict hE.compl,Measure.restrict_apply_univ]
      exact hL y,
      (L.restrictColumns hE.compl).measurable_eval⟩
  have h₁ : (((K.restrictColumns hE).comp (L.restrictColumns hE.compl)).rows x).variation univ ≤
      (↑(ε*M) : ℝ≥0∞) := ((K.restrictColumns hE).comp L₀).mass x
  have h₂ : (((K.restrictColumns hE.compl).comp (L.restrictColumns hE.compl)).rows x).variation univ ≤
      (↑(N*ε) : ℝ≥0∞) := by
    let L₁ := L.restrictColumns hE.compl
    rw [ENNReal.coe_mul]
    change _ ≤ (N:ℝ≥0∞)*ε
    refine (variation_composeRow_le ((K.rows x).restrict Eᶜ) L₁.rows L₁.mass L₁.measurable_eval).trans ?_
    rw [variation_restrict hE.compl,Measure.restrict_apply_univ]
    exact mul_le_mul_right hK _
  have hh := add_le_add h₁ h₂
  rw [← ENNReal.coe_add,show ε*M+N*ε = (N+M)*ε by ring] at hh
  exact hh

theorem variation_comp3_compression_sub_le (R : BoundedRows X D M)
    {E : Set X} (hE : MeasurableSet E) (x : X) {ε : ℝ≥0}
    (hε : ∀ y, (R.rows y).variation Eᶜ ≤ ε) :
    ((((R.comp R).comp R).restrictColumns hE).rows x-
      (((R.restrictColumns hE).comp (R.restrictColumns hE)).comp (R.restrictColumns hE)).rows x).variation univ ≤
      (↑((3*M^2*ε) : ℝ≥0) : ℝ≥0∞) := by
  let U := ((R.comp R).restrictColumns hE)
  let V := (R.restrictColumns hE).comp (R.restrictColumns hE)
  let Q := R.restrictColumns hE
  have hUV : (U.rows x-V.rows x).variation univ ≤ (↑(M*ε) : ℝ≥0∞) :=
    variation_comp_compression_sub_le R R hE x (hε x)
  have htail : ((R.comp R).rows x).variation Eᶜ ≤ (↑((M+M)*ε) : ℝ≥0∞) :=
    variation_comp_tail_le R R hE x (hε x) hε
  have h₁ := variation_comp_compression_sub_le (R.comp R) R hE x htail
  have h₂ := variation_comp_sub_left_le U V Q x hUV
  change ((((R.comp R).comp R).restrictColumns hE).rows x-(V.comp Q).rows x).variation univ ≤ _
  rw [show (((R.comp R).comp R).restrictColumns hE).rows x-(V.comp Q).rows x =
    ((((R.comp R).comp R).restrictColumns hE).rows x-(U.comp Q).rows x)+
      ((U.comp Q).rows x-(V.comp Q).rows x) by abel]
  calc
    _ ≤ (↑(M*((M+M)*ε)) : ℝ≥0∞) + (↑(M*(M*ε)) : ℝ≥0∞) := (variation_add_le _).trans (add_le_add h₁ h₂)
    _ = _ := by rw [← ENNReal.coe_add]; congr 1; ring

theorem variation_compress_relations_le (R S : BoundedRows X D M)
    {E : Set X} (hE : MeasurableSet E) {ε : ℝ≥0}
    (hR : ∀ x, (R.rows x).variation Eᶜ ≤ ε) (hS : ∀ x, (S.rows x).variation Eᶜ ≤ ε)
    (hcomm : ∀ x, (R.comp S).rows x = (S.comp R).rows x)
    (hsq : ∀ x, (S.comp S).rows x = (R.comp R).rows x-((R.comp R).comp R).rows x) (x : X) :
    let r := R.restrictColumns hE
    let s := S.restrictColumns hE
    ((r.comp s).rows x-(s.comp r).rows x).variation univ ≤ (↑(2*M*ε) : ℝ≥0∞) ∧
      ((s.comp s).rows x-((r.comp r).rows x-((r.comp r).comp r).rows x)).variation univ ≤
        (↑((2*M*ε+3*M^2*ε) : ℝ≥0) : ℝ≥0∞) := by
  let r := R.restrictColumns hE
  let s := S.restrictColumns hE
  let rs := ((R.comp S).restrictColumns hE).rows x-(r.comp s).rows x
  let sr := ((S.comp R).restrictColumns hE).rows x-(s.comp r).rows x
  let rr := ((R.comp R).restrictColumns hE).rows x-(r.comp r).rows x
  let ss := ((S.comp S).restrictColumns hE).rows x-(s.comp s).rows x
  let rrr := (((R.comp R).comp R).restrictColumns hE).rows x-((r.comp r).comp r).rows x
  have hrs : rs.variation univ ≤ (↑(M*ε) : ℝ≥0∞) := variation_comp_compression_sub_le R S hE x (hR x)
  have hsr : sr.variation univ ≤ (↑(M*ε) : ℝ≥0∞) := variation_comp_compression_sub_le S R hE x (hS x)
  have hrr : rr.variation univ ≤ (↑(M*ε) : ℝ≥0∞) := variation_comp_compression_sub_le R R hE x (hR x)
  have hss : ss.variation univ ≤ (↑(M*ε) : ℝ≥0∞) := variation_comp_compression_sub_le S S hE x (hS x)
  have hrrr : rrr.variation univ ≤ (↑((3*M^2*ε) : ℝ≥0) : ℝ≥0∞) := variation_comp3_compression_sub_le R hE x hR
  have hcomm' : ((R.comp S).restrictColumns hE).rows x = ((S.comp R).restrictColumns hE).rows x :=
    congrArg (fun Q : VectorMeasure X D => Q.restrict E) (hcomm x)
  have hsq' : ((S.comp S).restrictColumns hE).rows x =
      ((R.comp R).restrictColumns hE).rows x-(((R.comp R).comp R).restrictColumns hE).rows x := by
    change ((S.comp S).rows x).restrict E = _
    rw [hsq,VectorMeasure.restrict_sub]
    rfl
  change ((r.comp s).rows x-(s.comp r).rows x).variation univ ≤ _ ∧
    ((s.comp s).rows x-((r.comp r).rows x-((r.comp r).comp r).rows x)).variation univ ≤ _
  constructor
  · have h : (r.comp s).rows x-(s.comp r).rows x = sr-rs := by
      simp only [sr,rs,hcomm']
      abel
    rw [h]
    exact ((variation_sub_le _).trans (add_le_add hsr hrs)).trans_eq (by rw [← ENNReal.coe_add]; congr 1; ring)
  · have h : (s.comp s).rows x-((r.comp r).rows x-((r.comp r).comp r).rows x) = rr-ss-rrr := by
      simp only [rr,ss,rrr,hsq']
      abel
    rw [h]
    exact ((variation_sub_le _).trans (add_le_add ((variation_sub_le _).trans (add_le_add hrr hss)) hrrr)).trans_eq
      (by rw [← ENNReal.coe_add,← ENNReal.coe_add]; congr 1; ring)

end BoundedRows
end Bost.LocallyCompact.VectorKernelSampling
