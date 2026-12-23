module

public import Bost.Almost.DeRhamCorrectedDifferential
public import Bost.Almost.DeRhamGraphMatrix
public import Bost.Lafforgue.Poincare.EquivariantSmoothRegularizer

@[expose] public section

noncomputable section
open Set Filter Topology MeasureTheory ContinuousLinearMap
open scoped ENNReal

namespace Bost.Lafforgue.Chart

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]
    (C : Chart V Q) {t s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

abbrev rhoWedgeBound : ℝ := Classical.choose C.wedgeField_bound

omit [MeasurableSpace V] [BorelSpace V] in
theorem rhoWedgeBound_nonneg : 0 ≤ C.rhoWedgeBound := (Classical.choose_spec C.wedgeField_bound).1

theorem rhoWedgeOp_norm : ‖C.rhoWedgeOp t p‖ ≤ C.rhoWedgeBound := by
  exact (C.norm_wedgeMulOp_le (s := t) (p := p) _ _ _ _).trans_eq (mul_one _)

variable (hp : p ≠ ∞)

set_option backward.isDefEq.respectTransparency false in
theorem localKOp_norm (c r : ℝ) (hc : 0 ≤ c)
    (hb : ∀ f : V → Lam V, AEStronglyMeasurable f C.vol →
      eLpNorm (fun A => wt t A • C.Kraw f A) p C.vol ≤
        ENNReal.ofReal (c*Real.exp (|t| *r))*eLpNorm (fun A => wt t A • f A) p C.vol) :
    ‖C.KOp (s := t) hp‖ ≤ c*Real.exp (|t| *r) := by
  have hM : 0 ≤ c*Real.exp (|t| *r) := mul_nonneg hc (Real.exp_pos _).le
  apply opNorm_le_bound _ hM
  intro x
  have h := hb (x : C.Amb) (x : C.Amb).aestronglyMeasurable
  have he := (C.KOp_coe hp x).mono (fun z hz => congrArg (fun u : Lam V => wt t z • u) hz)
  rw [C.norm_wLp,C.norm_wLp,eLpNorm_congr_ae he]
  exact (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top x.property.eLpNorm_ne_top) h).trans_eq
    (by rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hM])

set_option backward.isDefEq.respectTransparency false in
theorem localEOp_norm (c r : ℝ) (hc : 0 ≤ c)
    (hb : ∀ f : V → Lam V, AEStronglyMeasurable f C.vol →
      eLpNorm (fun A => wt t A • C.Eraw f A) p C.vol ≤
        ENNReal.ofReal (c*Real.exp (|t| *r))*eLpNorm (fun A => wt t A • f A) p C.vol) :
    ‖C.EOp (s := t) hp‖ ≤ c*Real.exp (|t| *r) := by
  have hM : 0 ≤ c*Real.exp (|t| *r) := mul_nonneg hc (Real.exp_pos _).le
  apply opNorm_le_bound _ hM
  intro x
  have h := hb (x : C.Amb) (x : C.Amb).aestronglyMeasurable
  have he := (C.EOp_coe hp x).mono (fun z hz => congrArg (fun u : Lam V => wt t z • u) hz)
  rw [C.norm_wLp,C.norm_wLp,eLpNorm_congr_ae he]
  exact (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top x.property.eLpNorm_ne_top) h).trans_eq
    (by rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hM])

theorem localKGraphMatrix_norm_aux {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (K E : X →L[ℂ] X) : ‖graphMatrix K (1-E) (-1)‖ ≤ 1+‖E‖+2*‖K‖ := by
  refine (graphMatrix_norm_le K (1-E) (-1)).trans ?_
  have he : ‖(1 : X →L[ℂ] X)-E‖ ≤ 1+‖E‖ :=
    (norm_sub_le (1 : X →L[ℂ] X) E).trans (add_le_add_left (ContinuousLinearMap.norm_id_le : ‖ContinuousLinearMap.id ℂ X‖ ≤ 1) ‖E‖)
  rw [norm_neg,norm_one,one_add_one_eq_two]
  exact add_le_add_left he _

theorem localKGraph_norm_aux {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (D : Submodule ℂ (X × X)) (K E : X →L[ℂ] X) (T : D →L[ℂ] D)
    (h : ∀ x, (T x).val = (K x.val.1,x.val.1-E x.val.1-K x.val.2)) :
    ‖T‖ ≤ 1+‖E‖+2*‖K‖ := by
  have hG := localKGraphMatrix_norm_aux K E
  apply opNorm_le_bound _ (by positivity)
  intro x
  have he : (T x).val = graphMatrix K (1-E) (-1) x.val := by
    rw [h x,graphMatrix_apply]
    exact Prod.ext rfl (sub_eq_add_neg _ _ |>.trans (congrArg (x.val.1-E x.val.1+·) (neg_one_smul ℂ (K x.val.2)).symm))
  change ‖(T x).val‖ ≤ _
  rw [he]
  exact ((graphMatrix K (1-E) (-1)).le_opNorm x.val).trans (mul_le_mul_of_nonneg_right hG (norm_nonneg _))

theorem localKGraph_norm : ‖C.localKGraph (s := t) hp‖ ≤ 1+‖C.EOp (s := t) hp‖+2*‖C.KOp (s := t) hp‖ :=
  localKGraph_norm_aux (C.Edom t p) (C.KOp (s := t) hp) (C.EOp (s := t) hp)
    (C.localKGraph (s := t) hp) (C.localKGraph_val hp)

end Bost.Lafforgue.Chart

namespace Bost.Lafforgue.Chart

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]
    (C : Chart V Q)

theorem uniformLocalRawOpBounds (M : ℝ) :
    ∃ K E : ℝ, 0 ≤ K ∧ 0 ≤ E ∧ ∀ (t : ℝ) (p : ℝ≥0∞) (_ : Fact (1 ≤ p)) (hp : p ≠ ∞), |t| ≤ M →
      ‖C.KOp (s := t) hp‖ ≤ K ∧ ‖C.EOp (s := t) hp‖ ≤ E := by
  obtain ⟨c,r,hc,hr,hb⟩ := C.Kraw_bound
  obtain ⟨d,R,hd,hR,hB⟩ := C.Eraw_bound
  refine ⟨c*Real.exp (M*r),d*Real.exp (M*R),mul_nonneg hc (Real.exp_pos _).le,mul_nonneg hd (Real.exp_pos _).le,fun t p inst hp ht => ?_⟩
  have h₁ := C.localKOp_norm (t := t) hp c r hc (fun f hf => (hb t p f inst.out hp hf).2)
  have h₂ := C.localEOp_norm (t := t) hp d R hd (fun f hf => (hB t p f inst.out hp hf).2)
  exact ⟨h₁.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ht hr)) hc),
    h₂.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ht hR)) hd)⟩

variable {t : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

theorem graphWedge_second_aux {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (D : Submodule ℂ (X × X)) (A : X →L[ℂ] X) (d T : D →L[ℂ] D)
    (hd : ∀ x, (d x).val = (x.val.2,0))
    (hT : ∀ x, (T x).val.1 = x.val.2 + A x.val.1)
    (hsq : T*T = 0) (x : D) :
    ((T-d) x).val.2 = -A (x.val.2 + A x.val.1) := by
  have hz := congrArg (fun u : D →L[ℂ] D => (u x).val.1) hsq
  change (T (T x)).val.1 = 0 at hz
  rw [hT (T x),hT x] at hz
  change (T x).val.2 - (d x).val.2 = _
  rw [hd x,sub_zero]
  exact eq_neg_of_add_eq_zero_left hz

theorem graphWedge_norm_aux {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (D : Submodule ℂ (X × X)) (A : X →L[ℂ] X) (W : D →L[ℂ] D) (M : ℝ) (hM : 0 ≤ M)
    (hA : ‖A‖ ≤ M) (hW : ∀ x, (W x).val = (A x.val.1,-A (x.val.2+A x.val.1))) :
    ‖W‖ ≤ M*(1+M) := by
  have hB : 0 ≤ M*(1+M) := by positivity
  apply opNorm_le_bound _ hB
  intro x
  change ‖(W x).val‖ ≤ M*(1+M)*‖x.val‖
  rw [hW x,Prod.norm_def,max_le_iff,norm_neg]
  have h₁ : ‖A x.val.1‖ ≤ M*‖x.val‖ :=
    (A.le_opNorm _).trans (mul_le_mul hA (_root_.norm_fst_le _) (norm_nonneg _) hM)
  constructor
  · exact h₁.trans (mul_le_mul_of_nonneg_right (by nlinarith [mul_self_nonneg M]) (norm_nonneg _))
  · have h₂ := (norm_add_le x.val.2 (A x.val.1)).trans (add_le_add (_root_.norm_snd_le x.val) h₁)
    calc
      _ ≤ M*(‖x.val‖+M*‖x.val‖) := (A.le_opNorm _).trans (mul_le_mul hA h₂ (norm_nonneg _) hM)
      _ = _ := by ring

set_option backward.isDefEq.respectTransparency false in
theorem rhoWedgeGraph_val (x : C.Edom t p) :
    (C.rhoWedgeGraph x).val = (C.rhoWedgeOp t p x.val.1,-C.rhoWedgeOp t p (x.val.2+C.rhoWedgeOp t p x.val.1)) := by
  have hs := graphWedge_second_aux (C.Edom t p) (C.rhoWedgeOp t p)
    (C.deRhamRightGraphDifferential (s := t) (p := p)) (C.thetaGraphDifferential (t := t) (p := p) 1)
    (fun _ => rfl)
    (fun x => by simpa only [Complex.ofReal_one,one_smul] using C.thetaGraphDifferential_first (t := t) (p := p) 1 x)
    (C.thetaGraphDifferential_square (t := t) (p := p) 1) x
  exact Prod.ext (C.rhoWedgeGraph_first x) hs

theorem rhoWedgeGraph_norm : ‖C.rhoWedgeGraph (t := t) (p := p)‖ ≤ C.rhoWedgeBound*(1+C.rhoWedgeBound) :=
  graphWedge_norm_aux (C.Edom t p) (C.rhoWedgeOp t p) (C.rhoWedgeGraph (t := t) (p := p))
    C.rhoWedgeBound C.rhoWedgeBound_nonneg C.rhoWedgeOp_norm (C.rhoWedgeGraph_val (t := t) (p := p))

end Bost.Lafforgue.Chart
