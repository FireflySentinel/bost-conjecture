module

public import Bost.Index.CanonicalReadout
public import Bost.Index.FamilyRowAction
public import Bost.Index.LocalRegularForms
public import Bost.Index.HaarMassBound

@[expose] public section

noncomputable section
open Set Function Filter MeasureTheory MeasureTheory.Measure
open scoped Classical NNReal ENNReal Matrix.Norms.Operator

namespace Bost.Index


open Bost.An Bost.An.Gr Bost.An.Ops Bost.An.Kernel Bost.LocallyCompact
  Bost.LocallyCompact.HaarWords Bost.LocallyCompact.VectorKernelSampling Bost.Index.Concat
  Bost.Bounds Bost.Analytic

section FormRow

variable {X D : Type*} [NormedRing D] [NormedAlgebra ℝ D] [CompleteSpace D]
  [DecidableEq X] [MetricSpace X] [DiscreteTopology X] [MeasurableSpace X] [BorelSpace X]
  [MeasurableSingletonClass X] [Countable X] {o : X}

omit [DecidableEq X] [MetricSpace X] [DiscreteTopology X] [MeasurableSpace X] [BorelSpace X] [MeasurableSingletonClass X] [Countable X] in
omit [NormedRing D] [NormedAlgebra ℝ D] [CompleteSpace D] in
theorem formRow_evalEq {f g : Setting.Form X D} (h : Setting.EvalEq f g) :
    formRow (o := o) f = formRow g := funext fun y =>
  h (rowLabel y) (rowEvalClock y) (rowMarks y) (finiteJumps_rowLabel y)
    (Setting.openCuts_to_openTo (rowEvalClock_openCuts y)) (fun i hi => (rowMarks_neg y i hi).le)

structure RowReadable {ι : Type*} (readoutPred : Setting.Form X D → (RowIndex o → D) → Prop)
    (F : ι → Setting.Form X D) : Prop where
  properties : ∀ i, Setting.LocalForm (F i)
  measurable : ∀ i, StronglyMeasurable (formRow (o := o) (F i))
  readout : ∀ i, readoutPred (F i) (formRow (F i))

end FormRow

universe u𝕜 uG uA uK uX

variable {𝕜 : Type u𝕜} {G : Type uG} {A : Type uA} [RCLike 𝕜] [Group G] [TopologicalSpace G] [T2Space G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [NormedSpace ℝ A] [IsScalarTower ℝ 𝕜 A]
  [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A]
  [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
  (α : IsometricAction 𝕜 G A) [α.StronglyContinuous] {μ : Measure G} [SigmaFinite μ] [IsMulLeftInvariant μ]
  {K : Type uK} [Fintype K] [DecidableEq K]

local notation "B" => BanachUnitization 𝕜 (HaarCrossedProduct α μ)
local notation "M" => Matrix K K B
local instance residualRowsAlgebraRealAlgebra : NormedAlgebra ℝ B := NormedAlgebra.restrictScalars ℝ 𝕜 _

variable {X : Type uX} [MetricSpace X] [MulAction G X] [IsIsometricSMul G X] [ContinuousSMul G X]
  [DiscreteTopology X] [MeasurableSpace X] [BorelSpace X] [DecidableEq X] [MeasurableSingletonClass X] [Countable X]
  {o : X}

variable {ι : Type*} [Countable ι]

omit [IsIsometricSMul G X] in
theorem read_rFamily (p : M) (hp : p*p=p) (σ : X → G) (hσ : ∀ x, σ x • o=x) (C : Conn G)
    (hC : C.RespectsCosetLabels o) (hS : Good (haarSetting α p hp σ hσ C)) (hCp : C.FinitePatterns)
    (hJ : ∀ q, ∃ A₀ : ℝ, 0 ≤ A₀ ∧ ConnJointBound C q A₀)
    {L : ℝ} (hL : 1 ≤ L) (hP : ∀ m : ℕ, ((haarSetting α p hp σ hσ C).W.P (m+1)).variation.real univ ≤ L^(m+1))
    {b : ℝ} (hb : 0 ≤ b)
    (hm : Integrable (fun g => Real.exp (b*displacement o g)*‖densityMatrix.{u𝕜,uA,uG,uK} α p g‖) μ)
    {n ζ κ : ℝ} (hζ : 1 ≤ ζ*n) (hκ : 0 ≤ κ) {N : ℝ≥0}
    (F : (haarSetting α p hp σ hσ C).RegularFamily ι) (hF : RowReadable (TerminalReadout α p hp σ hσ C) F.term)
    (AR : Admissible o (baseLayer.{u𝕜,uA,uG,uK,uX} α o p b hm) (rowCoefficient σ C .even n ζ κ b) N) :
    let R := F.rFamily hS hCp hJ hL hP
    RowReadable (TerminalReadout α p hp σ hσ C) R.term ∧ formRow R.eval = wact (rowWeight n ζ κ) AR.rows (formRow F.eval) := by
  let S := haarSetting α p hp σ hσ C
  intro R
  obtain ⟨A₀,hA,hJet⟩ := hJ 2
  have hTerm (m : ℕ) (i : ι) : formRow (o:=o) (R.term (m,i)) =
      wact (rowWeight n ζ κ) (AR.termRows m) (formRow (F.term i)) := by
    rw [show R.term (m,i) = S.evenTerm m (F.term i) from rfl,
      formRow_evalEq (S.evenTerm_evalEq m (F.term i))]
    funext y
    have hg := family_formRow_bounded S F hF.measurable i
    obtain ⟨B₀,hB⟩ := rawReadoutV_bdd α σ C hA hJet .even y m (formRow (F.term i))
      (let ⟨B₀,hB,hb⟩ := hg.2; ⟨B₀,hB,fun x _ => hb x⟩)
    exact form_residual_term_wact α p hp σ hσ C hC .even y m (F.term i)
      (fun L hL => ((F.input i).smooth L hL).of_le (by norm_num)) (F.input i).deg
      (hF.properties i).recent (hF.properties i).horizontal _ hg.1 (hF.readout i)
      hb hm hζ AR (bounded_unweight α hζ hκ hg) hB
  obtain ⟨hMeas,hRows⟩ := family_rows_of_terms S F R (rowWeight n ζ κ) (rowWeight_one_le hζ hκ) (rowWeight_measurable n ζ κ)
    AR.rows AR.termRows hF.measurable hTerm (fun i y => wact_eq_tsum_termRows α p σ C .even hm AR _
      (bounded_unweight α hζ hκ (family_formRow_bounded S F hF.measurable i)) y)
  have hLocal (j : ℕ × ι) : Setting.LocalForm (R.term j) ∧ Setting.ErasesWindowClock (R.term j) :=
    ⟨S.evenTerm_local hS hCp j.1 (hF.properties j.2) (F.smooth j.2) (F.input j.2),
      S.evenTerm_erases j.1 (hF.properties j.2) (F.input j.2)⟩
  refine ⟨⟨fun j => (hLocal j).1,hMeas,fun j => ?_⟩,hRows⟩
  exact terminalReadout_of_canonical α p hp σ hσ C (hLocal j).1.window (hLocal j).1.recent (hLocal j).2
    (hLocal j).1.translate (fun _ => rfl)

omit [IsIsometricSMul G X] in
theorem read_sFamily (p : M) (hp : p*p=p) (σ : X → G) (hσ : ∀ x, σ x • o=x) (C : Conn G)
    (hC : C.RespectsCosetLabels o) (hS : Good (haarSetting α p hp σ hσ C)) (hCp : C.FinitePatterns)
    (hJ : ∀ q, ∃ A₀ : ℝ, 0 ≤ A₀ ∧ ConnJointBound C q A₀)
    {L : ℝ} (hL : 1 ≤ L) (hP : ∀ m : ℕ, ((haarSetting α p hp σ hσ C).W.P (m+1)).variation.real univ ≤ L^(m+1))
    {b : ℝ} (hb : 0 ≤ b)
    (hm : Integrable (fun g => Real.exp (b*displacement o g)*‖densityMatrix.{u𝕜,uA,uG,uK} α p g‖) μ)
    {n ζ κ : ℝ} (hζ : 1 ≤ ζ*n) (hκ : 0 ≤ κ) {N : ℝ≥0}
    (F : (haarSetting α p hp σ hσ C).RegularFamily ι) (hF : RowReadable (TerminalReadout α p hp σ hσ C) F.term)
    (AS : Admissible o (baseLayer.{u𝕜,uA,uG,uK,uX} α o p b hm) (rowCoefficient σ C .odd n ζ κ b) N) :
    let R := F.sFamily hS hCp hJ hL hP
    RowReadable (TerminalReadout α p hp σ hσ C) R.term ∧ formRow R.eval = wact (rowWeight n ζ κ) AS.rows (formRow F.eval) := by
  let S := haarSetting α p hp σ hσ C
  intro R
  obtain ⟨A₀,hA,hJet⟩ := hJ 2
  have hTerm (m : ℕ) (i : ι) : formRow (o:=o) (R.term (m,i)) =
      wact (rowWeight n ζ κ) (AS.termRows m) (formRow (F.term i)) := by
    have he : formRow (o:=o) (R.term (m,i)) = formRow (S.T m 9 (residualCoeffForm S .odd m) (F.term i)) := by
      funext y
      exact S.groupedOddTerm_read_strict hS hCp hJ hL hP F i
        (S.terminalClockLocal_of_windowLocal (hF.properties i).window) m
        (finiteJumps_rowLabel y) (rowEvalClock_openCuts y) (rowMarks_neg y)
    rw [he]
    funext y
    have hg := family_formRow_bounded S F hF.measurable i
    obtain ⟨B₀,hB⟩ := rawReadoutV_bdd α σ C hA hJet .odd y m (formRow (F.term i))
      (let ⟨B₀,hB,hb⟩ := hg.2; ⟨B₀,hB,fun x _ => hb x⟩)
    exact form_residual_term_wact α p hp σ hσ C hC .odd y m (F.term i)
      (fun L hL => ((F.input i).smooth L hL).of_le (by norm_num)) (F.input i).deg
      (hF.properties i).recent (hF.properties i).horizontal _ hg.1 (hF.readout i)
      hb hm hζ AS (bounded_unweight α hζ hκ hg) hB
  obtain ⟨hMeas,hRows⟩ := family_rows_of_terms S F R (rowWeight n ζ κ) (rowWeight_one_le hζ hκ) (rowWeight_measurable n ζ κ)
    AS.rows AS.termRows hF.measurable hTerm (fun i y => wact_eq_tsum_termRows α p σ C .odd hm AS _
      (bounded_unweight α hζ hκ (family_formRow_bounded S F hF.measurable i)) y)
  have hLocal (j : ℕ × ι) : Setting.LocalForm (R.term j) ∧ Setting.ErasesWindowClock (R.term j) :=
    ⟨S.groupedOddTerm_local hS hCp hJ hL hP F j.2 (hF.properties j.2) j.1,
      S.groupedOddTerm_erases hS hCp hJ hL hP F j.2 (hF.properties j.2) j.1⟩
  refine ⟨⟨fun j => (hLocal j).1,hMeas,fun j => ?_⟩,hRows⟩
  exact terminalReadout_of_canonical α p hp σ hσ C (hLocal j).1.window (hLocal j).1.recent (hLocal j).2
    (hLocal j).1.translate (fun _ => rfl)

omit [IsIsometricSMul G X] in
theorem exists_readFamily_test (p : M) (hp : p*p=p) (σ : X → G) (hσ : ∀ x, σ x • o=x) (C : Conn G)
    {g : RowIndex o → M} (hg : g ∈ tests o M) :
    ∃ F : (haarSetting α p hp σ hσ C).RegularFamily PUnit, RowReadable (TerminalReadout α p hp σ hσ C) F.term ∧ formRow F.eval = g := by
  let S := haarSetting α p hp σ hσ C
  obtain ⟨f,hf,hRead,hBound,hRow⟩ := exists_test_terminalReadout α p hp σ hσ C hg
  obtain ⟨F,hEval,hTerm⟩ := S.stateForm_regular_terms hf
  have hr (i : PUnit) : formRow (o:=o) (F.term i) = g := by
    rw [hTerm i]
    exact funext hRow
  refine ⟨F,⟨fun i => ?_,fun i => ?_,fun i => ?_⟩,?_⟩
  · rw [hTerm i]
    exact S.stateForm_local hf
  · rw [hr i]
    exact hBound.1
  · rw [hr i,hTerm i]
    exact hRead
  · rw [hEval]
    exact funext hRow

omit [IsIsometricSMul G X] in
private theorem residual_rows_comm (p : M) (hp : p*p=p) (σ : X → G) (hσ : ∀ x, σ x • o=x) (C : Conn G)
    (hC : C.RespectsCosetLabels o) (hS : Good (haarSetting α p hp σ hσ C)) (hCp : C.FinitePatterns)
    (hJ : ∀ q, ∃ A₀ : ℝ, 0 ≤ A₀ ∧ ConnJointBound C q A₀)
    {L : ℝ} (hL : 1 ≤ L) (hP : ∀ m : ℕ, ((haarSetting α p hp σ hσ C).W.P (m+1)).variation.real univ ≤ L^(m+1))
    {b : ℝ} (hb : 0 ≤ b)
    (hm : Integrable (fun g => Real.exp (b*displacement o g)*‖densityMatrix.{u𝕜,uA,uG,uK} α p g‖) μ)
    {n ζ κ : ℝ} (hζ : 1 ≤ ζ*n) (hκ : 0 ≤ κ) {N : ℝ≥0}
    (AR : Admissible o (baseLayer.{u𝕜,uA,uG,uK,uX} α o p b hm) (rowCoefficient σ C .even n ζ κ b) N)
    (AS : Admissible o (baseLayer.{u𝕜,uA,uG,uK,uX} α o p b hm) (rowCoefficient σ C .odd n ζ κ b) N) :
    (∀ g ∈ tests o M, wact (rowWeight n ζ κ) AR.rows (wact (rowWeight n ζ κ) AS.rows g) = wact (rowWeight n ζ κ) AS.rows (wact (rowWeight n ζ κ) AR.rows g)) := by
  let S := haarSetting α p hp σ hσ C
  intro g hg
  obtain ⟨F,hF,hg⟩ := exists_readFamily_test α p hp σ hσ C hg
  let R := fun {ι : Type} [Countable ι] (F : S.RegularFamily ι) => F.rFamily hS hCp hJ hL hP
  let T := fun {ι : Type} [Countable ι] (F : S.RegularFamily ι) => F.sFamily hS hCp hJ hL hP
  obtain ⟨hR,hr⟩ := read_rFamily α p hp σ hσ C hC hS hCp hJ hL hP hb hm hζ hκ F hF AR
  obtain ⟨hT,ht⟩ := read_sFamily α p hp σ hσ C hC hS hCp hJ hL hP hb hm hζ hκ F hF AS
  obtain ⟨_,hrs⟩ := read_rFamily α p hp σ hσ C hC hS hCp hJ hL hP hb hm hζ hκ (T F) hT AR
  obtain ⟨_,hsr⟩ := read_sFamily α p hp σ hσ C hC hS hCp hJ hL hP hb hm hζ hκ (R F) hR AS
  have hr' : Setting.EvalEq (R F).eval (S.R F.eval) := F.rFamily_eval hS hCp hJ hL hP
  have ht' : Setting.EvalEq (T F).eval (S.SR F.eval) := F.sFamily_eval hS hCp hJ hL hP
  have hrs' : Setting.EvalEq (R (T F)).eval (S.R (S.SR F.eval)) :=
    ((T F).rFamily_eval hS hCp hJ hL hP).trans (ht'.R S)
  have hsr' : Setting.EvalEq (T (R F)).eval (S.SR (S.R F.eval)) :=
    ((R F).sFamily_eval hS hCp hJ hL hP).trans ((hr'.R S).Q S)
  obtain ⟨hc,_⟩ := S.actual_residual_algebra hS hCp hJ hL hP F (Setting.EvalEq.refl F.eval)
  rw [← hg,← ht,← hrs,← hr,← hsr]
  exact formRow_evalEq (hrs'.trans (hc.trans hsr'.symm))

omit [IsIsometricSMul G X] in
private theorem residual_rows_square (p : M) (hp : p*p=p) (σ : X → G) (hσ : ∀ x, σ x • o=x) (C : Conn G)
    (hC : C.RespectsCosetLabels o) (hS : Good (haarSetting α p hp σ hσ C)) (hCp : C.FinitePatterns)
    (hJ : ∀ q, ∃ A₀ : ℝ, 0 ≤ A₀ ∧ ConnJointBound C q A₀)
    {L : ℝ} (hL : 1 ≤ L) (hP : ∀ m : ℕ, ((haarSetting α p hp σ hσ C).W.P (m+1)).variation.real univ ≤ L^(m+1))
    {b : ℝ} (hb : 0 ≤ b)
    (hm : Integrable (fun g => Real.exp (b*displacement o g)*‖densityMatrix.{u𝕜,uA,uG,uK} α p g‖) μ)
    {n ζ κ : ℝ} (hζ : 1 ≤ ζ*n) (hκ : 0 ≤ κ) {N : ℝ≥0}
    (AR : Admissible o (baseLayer.{u𝕜,uA,uG,uK,uX} α o p b hm) (rowCoefficient σ C .even n ζ κ b) N)
    (AS : Admissible o (baseLayer.{u𝕜,uA,uG,uK,uX} α o p b hm) (rowCoefficient σ C .odd n ζ κ b) N) :
    (∀ g ∈ tests o M, wact (rowWeight n ζ κ) AS.rows (wact (rowWeight n ζ κ) AS.rows g) + wact (rowWeight n ζ κ) AR.rows (wact (rowWeight n ζ κ) AR.rows (wact (rowWeight n ζ κ) AR.rows g)) =
        wact (rowWeight n ζ κ) AR.rows (wact (rowWeight n ζ κ) AR.rows g)) := by
  let S := haarSetting α p hp σ hσ C
  intro g hg
  obtain ⟨F,hF,hg⟩ := exists_readFamily_test α p hp σ hσ C hg
  let R := fun {ι : Type} [Countable ι] (F : S.RegularFamily ι) => F.rFamily hS hCp hJ hL hP
  let T := fun {ι : Type} [Countable ι] (F : S.RegularFamily ι) => F.sFamily hS hCp hJ hL hP
  obtain ⟨hR,hr⟩ := read_rFamily α p hp σ hσ C hC hS hCp hJ hL hP hb hm hζ hκ F hF AR
  obtain ⟨hT,ht⟩ := read_sFamily α p hp σ hσ C hC hS hCp hJ hL hP hb hm hζ hκ F hF AS
  obtain ⟨hRR,hrr⟩ := read_rFamily α p hp σ hσ C hC hS hCp hJ hL hP hb hm hζ hκ (R F) hR AR
  obtain ⟨_,hrrr⟩ := read_rFamily α p hp σ hσ C hC hS hCp hJ hL hP hb hm hζ hκ (R (R F)) hRR AR
  obtain ⟨_,htt⟩ := read_sFamily α p hp σ hσ C hC hS hCp hJ hL hP hb hm hζ hκ (T F) hT AS
  have hr' : Setting.EvalEq (R F).eval (S.R F.eval) := F.rFamily_eval hS hCp hJ hL hP
  have ht' : Setting.EvalEq (T F).eval (S.SR F.eval) := F.sFamily_eval hS hCp hJ hL hP
  have hrr' : Setting.EvalEq (R (R F)).eval (S.R (S.R F.eval)) :=
    ((R F).rFamily_eval hS hCp hJ hL hP).trans (hr'.R S)
  have hrrr' : Setting.EvalEq (R (R (R F))).eval (S.R (S.R (S.R F.eval))) :=
    ((R (R F)).rFamily_eval hS hCp hJ hL hP).trans (hrr'.R S)
  have htt' : Setting.EvalEq (T (T F)).eval (S.SR (S.SR F.eval)) :=
    ((T F).sFamily_eval hS hCp hJ hL hP).trans ((ht'.R S).Q S)
  obtain ⟨_,hs⟩ := S.actual_residual_algebra hS hCp hJ hL hP F (Setting.EvalEq.refl F.eval)
  rw [← hg,← ht,← htt,← hr,← hrr,← hrrr]
  have HH := formRow_evalEq (o := o) (htt'.trans (hs.trans (hrr'.sub hrrr').symm))
  apply eq_sub_iff_add_eq.mp
  funext y
  simpa only [formRow,Pi.sub_apply,Gr.sub_apply] using congrFun HH y

omit [IsIsometricSMul G X] in
theorem residual_rows_algebra (p : M) (hp : p*p=p) (σ : X → G) (hσ : ∀ x, σ x • o=x) (C : Conn G)
    (hC : C.RespectsCosetLabels o) (hS : Good (haarSetting α p hp σ hσ C)) (hCp : C.FinitePatterns)
    (hJ : ∀ q, ∃ A₀ : ℝ, 0 ≤ A₀ ∧ ConnJointBound C q A₀)
    {L : ℝ} (hL : 1 ≤ L) (hP : ∀ m : ℕ, ((haarSetting α p hp σ hσ C).W.P (m+1)).variation.real univ ≤ L^(m+1))
    {b : ℝ} (hb : 0 ≤ b)
    (hm : Integrable (fun g => Real.exp (b*displacement o g)*‖densityMatrix.{u𝕜,uA,uG,uK} α p g‖) μ)
    {n ζ κ : ℝ} (hζ : 1 ≤ ζ*n) (hκ : 0 ≤ κ) {N : ℝ≥0}
    (AR : Admissible o (baseLayer.{u𝕜,uA,uG,uK,uX} α o p b hm) (rowCoefficient σ C .even n ζ κ b) N)
    (AS : Admissible o (baseLayer.{u𝕜,uA,uG,uK,uX} α o p b hm) (rowCoefficient σ C .odd n ζ κ b) N) :
    (∀ g ∈ tests o M, wact (rowWeight n ζ κ) AR.rows (wact (rowWeight n ζ κ) AS.rows g) = wact (rowWeight n ζ κ) AS.rows (wact (rowWeight n ζ κ) AR.rows g)) ∧
      (∀ g ∈ tests o M, wact (rowWeight n ζ κ) AS.rows (wact (rowWeight n ζ κ) AS.rows g) + wact (rowWeight n ζ κ) AR.rows (wact (rowWeight n ζ κ) AR.rows (wact (rowWeight n ζ κ) AR.rows g)) =
        wact (rowWeight n ζ κ) AR.rows (wact (rowWeight n ζ κ) AR.rows g)) := by
  exact ⟨residual_rows_comm α p hp σ hσ C hC hS hCp hJ hL hP hb hm hζ hκ AR AS,
    residual_rows_square α p hp σ hσ C hC hS hCp hJ hL hP hb hm hζ hκ AR AS⟩

end Bost.Index
