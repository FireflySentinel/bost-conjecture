module

public import Bost.Almost.ContractionGrading
public import Bost.Almost.GraphGroup
public import Bost.Lafforgue.Poincare.Graph

@[expose] public section

noncomputable section
open MeasureTheory
open Bost.Analytic
open scoped ENNReal

namespace Bost.Lafforgue.Chart

set_option backward.isDefEq.respectTransparency false

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V] (C : Chart V Q)

theorem wGrade_frmT {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (ω : TForm V) (hω : Continuous (C.frmT ω))
    (f : C.wLp s p) (hf : f.val = C.ambOf (C.frmT ω)) :
    (C.weightedFormGrading s p f).val = C.ambOf (C.frmT ω.grade) := by
  have hg : Continuous (C.frmT ω.grade) :=
    (show C.frmT ω.grade = fun x => lamGrading V (C.frmT ω x) from funext (C.frmT_grade ω)).symm ▸
      (lamGrading V).continuous.comp hω
  apply AEEqFun.ext
  filter_upwards [C.weightedFormGrading_apply f, C.pt_coe_ambOf hω.aestronglyMeasurable,
    C.pt_coe_ambOf hg.aestronglyMeasurable] with x h1 h2 h3
  rw [h1, hf, h2, h3, C.frmT_grade]

omit [MeasurableSpace V] [BorelSpace V] in
theorem frmT_negation (ω : TForm V) : C.frmT (-ω) = -C.frmT ω := by
  have h : -ω = 0 - ω := (zero_sub ω).symm
  rw [h,C.frmT_sub,C.frmT_zero,zero_sub]

theorem wGrade_mem_Edom {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (x : C.wLp s p × C.wLp s p)
    (hx : x ∈ C.Edom s p) :
    (C.weightedFormGrading s p x.1, - C.weightedFormGrading s p x.2) ∈ C.Edom s p := by
  let T : (C.wLp s p × C.wLp s p) →L[ℂ] C.wLp s p × C.wLp s p :=
    (C.weightedFormGrading s p).prodMap (-C.weightedFormGrading s p)
  have hle : C.Edom s p ≤ (C.Edom s p).comap T.toLinearMap := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_) ?_
    · rintro y ⟨ω,hω,h1,h2⟩
      refine Submodule.le_topologicalClosure _ (Submodule.subset_span ?_)
      refine ⟨ω.grade,hω.grade,?_,?_⟩
      · exact C.wGrade_frmT ω (C.pt_isTest_continuous ω hω) y.1 h1
      · have hωd := GraphCutoff.isTest_d hω
        have h := C.wGrade_frmT ω.d (C.pt_isTest_continuous ω.d hωd) y.2 h2
        change (-(C.weightedFormGrading s p y.2)).val = C.ambOf (C.frmT ω.grade.d)
        rw [Submodule.coe_neg,h,TForm.grade_d,C.frmT_negation]
        have hc : Continuous (C.frmT ω.d.grade) := C.pt_isTest_continuous _ hωd.grade
        apply AEEqFun.ext
        filter_upwards [C.pt_coe_ambOf hc.aestronglyMeasurable,
          C.pt_coe_ambOf hc.neg.aestronglyMeasurable,
          AEEqFun.coeFn_neg (C.ambOf (C.frmT ω.d.grade))] with x h1 h2 h3
        rw [h3,Pi.neg_apply,h1,h2,Pi.neg_apply]
    · exact (C.testGraph s p).isClosed_topologicalClosure.preimage T.continuous
  exact hle hx

theorem wGrade_oneW {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.region s p) :
    C.weightedFormGrading s p (C.oneW hz) = C.oneW hz := by
  apply Subtype.ext
  rw [C.wGrade_frmT (constForm 1) (C.continuous_frmT (fun k => (GraphCutoff.smooth_constForm 1 k).continuous))
    (C.oneW hz) rfl, grade_constForm]
  rfl

def hatGrading (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    (ℂ × C.wLp s p) →L[ℂ] (ℂ × C.wLp s p) :=
  (-ContinuousLinearMap.id ℂ ℂ).prodMap (C.weightedFormGrading s p)

@[simp] theorem hatGrading_apply {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (x : ℂ × C.wLp s p) :
    C.hatGrading s p x = (-x.1,C.weightedFormGrading s p x.2) := rfl

theorem hatGrading_square {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (x : ℂ × C.wLp s p) :
    C.hatGrading s p (C.hatGrading s p x) = x :=
  Prod.ext (neg_neg _) (C.weightedFormGrading_square _)

theorem augmentedGrade_sub {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (g : X →L[ℂ] X) (a b : X) (c : ℂ) (hb : g b = b) :
    -g (a-c • b) = -g a-(-c) • b := by
  rw [map_sub,map_smul,hb,neg_sub,neg_smul,sub_neg_eq_add,sub_eq_add_neg,add_comm]

theorem hatGrading_Ehat {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.region s p)
    (x : (ℂ × C.wLp s p) × (ℂ × C.wLp s p)) (hx : x ∈ C.Ehat s p) :
    (C.hatGrading s p x.1, -C.hatGrading s p x.2) ∈ C.Ehat s p := by
  obtain ⟨h1,h2⟩ := (C.mem_Ehat_iff (s := s) (p := p) hz x).1 hx
  have h := C.wGrade_mem_Edom (s := s) (p := p) _ h2
  apply (C.mem_Ehat_iff (s := s) (p := p) hz _).2
  constructor
  · change -(-x.2.1) = 0
    rw [neg_neg,h1]
  · change (C.weightedFormGrading s p x.1.2,
      -C.weightedFormGrading s p x.2.2 - (-x.1.1) • C.oneW hz) ∈ C.Edom s p
    change (C.weightedFormGrading s p x.1.2,
      -C.weightedFormGrading s p (x.2.2 - x.1.1 • C.oneW hz)) ∈ C.Edom s p at h
    have e := augmentedGrade_sub (X := C.wLp s p) (C.weightedFormGrading s p) x.2.2 (C.oneW hz) x.1.1 (C.wGrade_oneW hz)
    exact e ▸ h

omit [MeasurableSpace V] [BorelSpace V] in
theorem lamGrading_bil (v w : Lam V) :
    Lam.bil V (lamGrading V v) w = Lam.bil V v (lamGrading V w) := by
  unfold Lam.bil
  apply Finset.sum_congr rfl
  intro k hk
  apply Finset.sum_congr rfl
  intro j hj
  change ((lamGrading V v) k).val j * (w k).val j =
      (v k).val j * ((lamGrading V w) k).val j
  rw [lamGrading_apply,lamGrading_apply]
  simp only [Submodule.coe_smul,PiLp.smul_apply,smul_eq_mul]
  ring

theorem hatGrading_pair {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
    (y : ℂ × C.wLp (-s) q) (x : ℂ × C.wLp s p) :
    C.hatPair (s := s) (p := p) (q := q) (C.hatGrading (-s) q y) x = C.hatPair (s := s) (p := p) (q := q) y (C.hatGrading s p x) := by
  rw [C.hatGrading_apply,C.hatGrading_apply]
  change -y.1 * x.1 + C.pairing ((C.weightedFormGrading (-s) q y.2).val : V → Lam V) x.2.val =
    y.1 * -x.1 + C.pairing (y.2.val : V → Lam V) (C.weightedFormGrading s p x.2).val
  rw [neg_mul,mul_neg]
  congr 1
  unfold pairing
  apply integral_congr_ae
  filter_upwards [C.weightedFormGrading_apply y.2,C.weightedFormGrading_apply x.2] with z hz1 hz2
  rw [hz1,hz2,lamGrading_bil]

theorem hatGrading_EhatLA {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
    (hz : C.region s p) (y : (ℂ × C.wLp (-s) q) × (ℂ × C.wLp (-s) q))
    (hy : y ∈ C.EhatLA s 0 p q) :
    (C.hatGrading (-s) q y.1, -C.hatGrading (-s) q y.2) ∈ C.EhatLA s 0 p q := by
  let B := C.hatPair (s := s) (p := p) (q := q)
  change ∀ x ∈ C.EhatA s 0 p, B (-C.hatGrading (-s) q y.2) x.1 = B (C.hatGrading (-s) q y.1) x.2
  intro x hx
  have h1 : (C.hatGrading s p x.1,-C.hatGrading s p x.2) ∈ C.EhatA s 0 p :=
    (C.mem_EhatA_zero_iff _).2 (C.hatGrading_Ehat hz x ((C.mem_EhatA_zero_iff x).1 hx))
  have h : B y.2 (C.hatGrading s p x.1) = B y.1 (-C.hatGrading s p x.2) := hy _ h1
  have hnL (u : ℂ × C.wLp (-s) q) (v : ℂ × C.wLp s p) : B (-u) v = -B u v := by
    rw [← neg_one_smul ℂ]
    exact (C.hatPair_smul_left (s := s) (p := p) (q := q) (-1) u v).trans (neg_one_mul _)
  have hnR (u : ℂ × C.wLp (-s) q) (v : ℂ × C.wLp s p) : B u (-v) = -B u v := by
    rw [← neg_one_smul ℂ]
    exact (C.hatPair_smul_right (s := s) (p := p) (q := q) u (-1) v).trans (neg_one_mul _)
  calc
    B (-C.hatGrading (-s) q y.2) x.1 = -B (C.hatGrading (-s) q y.2) x.1 := hnL _ _
    _ = -B y.2 (C.hatGrading s p x.1) := congrArg Neg.neg (C.hatGrading_pair y.2 x.1)
    _ = -B y.1 (-C.hatGrading s p x.2) := congrArg Neg.neg h
    _ = B y.1 (C.hatGrading s p x.2) := (congrArg Neg.neg (hnR _ _)).trans (neg_neg _)
    _ = B (C.hatGrading (-s) q y.1) x.2 := (C.hatGrading_pair y.1 x.2).symm

end Bost.Lafforgue.Chart
