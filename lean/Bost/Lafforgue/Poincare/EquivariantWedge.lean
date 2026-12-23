module

public import Bost.Lafforgue.Poincare.EquivariantMultiplier

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal BoundedContinuousFunction

namespace Bost.Lafforgue

set_option backward.isDefEq.respectTransparency false

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]

namespace Chart

variable (C : Chart V Q)

noncomputable def scalarField (m : V → ℝ) (x : V) : Lam V →L[ℂ] Lam V := (m x : ℂ) • ContinuousLinearMap.id ℂ (Lam V)

omit [MeasurableSpace V] [BorelSpace V] in
theorem scalarField_continuous {m : V → ℝ} (hm : Continuous m) : Continuous (scalarField m (V := V)) :=
  (Complex.continuous_ofReal.comp hm).smul (continuous_const : Continuous (fun _ : V => ContinuousLinearMap.id ℂ (Lam V)))

omit [MeasurableSpace V] [BorelSpace V] in
theorem scalarField_bound (m : V → ℝ) (x : V) : ‖scalarField m x‖ ≤ |m x| := by
  calc _ ≤ ‖(m x : ℂ)‖ * ‖ContinuousLinearMap.id ℂ (Lam V)‖ := ContinuousLinearMap.opNorm_smul_le _ _
    _ ≤ |m x| := by rw [Complex.norm_real,Real.norm_eq_abs]; exact mul_le_of_le_one_right (abs_nonneg _) ContinuousLinearMap.norm_id_le

noncomputable def scalarMulOp {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (m : V → ℝ) (hm : Continuous m)
    {B : ℝ} (hB : 0 ≤ B) (hMb : ∀ x, |m x| ≤ B) : C.wLp s p →L[ℂ] C.wLp s p :=
  C.pointFieldOp (scalarField m) (scalarField_continuous hm) hB (fun x => (scalarField_bound m x).trans (hMb x))

theorem scalarMulOp_coe {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (m : V → ℝ) (hm : Continuous m)
    {B : ℝ} (hB : 0 ≤ B) (hMb : ∀ x, |m x| ≤ B) (f : C.wLp s p) :
    ((C.scalarMulOp m hm hB hMb f : C.Amb) : V → Lam V) =ᵐ[C.vol] fun y => (m y : ℂ) • (f : C.Amb) y :=
  C.pointFieldOp_coe _ _ _ _ f

theorem scalarMulOp_ambOf {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (m : V → ℝ) (hm : Continuous m)
    {B : ℝ} (hB : 0 ≤ B) (hMb : ∀ x, |m x| ≤ B) (f : C.wLp s p) {u : V → Lam V}
    (hu : Continuous u) (hf : (f : C.Amb) = C.ambOf u) :
    (C.scalarMulOp m hm hB hMb f : C.Amb) = C.ambOf (fun y => (m y : ℂ) • u y) := by
  apply AEEqFun.ext
  have hco := C.pt_coe_ambOf hu.aestronglyMeasurable
  rw [← hf] at hco
  filter_upwards [hco,C.scalarMulOp_coe m hm hB hMb f,
    C.pt_coe_ambOf ((Complex.continuous_ofReal.comp hm).smul hu).aestronglyMeasurable] with y h1 h2 h3
  rw [h2,h1]
  exact h3.symm

noncomputable def wedgeRaw (β : V → V →L[ℝ] ℝ) (f : V → Lam V) : V → Lam V := C.frmT (TForm.wedge β (C.unfrm f))

omit [MeasurableSpace V] [BorelSpace V] in
theorem wedgeRaw_point (β : V → V →L[ℝ] ℝ) {f g : V → Lam V} {x : V} (h : f x = g x) :
    C.wedgeRaw β f x = C.wedgeRaw β g x := by
  have he (k : ℕ) : TForm.wedge β (C.unfrm f) k x = TForm.wedge β (C.unfrm g) k x := by
    cases k with
    | zero => rfl
    | succ j => simp only [TForm.wedge,unfrm,h]
  ext k v
  simp only [wedgeRaw,frmT,frm,PiLp.toLp_apply,he]

omit [MeasurableSpace V] [BorelSpace V] in
theorem wedgeRaw_add (β : V → V →L[ℝ] ℝ) (f g : V → Lam V) : C.wedgeRaw β (f+g) = C.wedgeRaw β f + C.wedgeRaw β g := by
  simp only [wedgeRaw,C.pt_unfrm_add,TForm.wedge_add_wa,C.pt_frmT_add]

omit [MeasurableSpace V] [BorelSpace V] in
theorem wedgeRaw_smul (β : V → V →L[ℝ] ℝ) (a : ℂ) (f : V → Lam V) : C.wedgeRaw β (a • f) = a • C.wedgeRaw β f := by
  simp only [wedgeRaw,C.pt_unfrm_smul,sch_wedge_smul,C.pt_frmT_smul]

omit [MeasurableSpace V] [BorelSpace V] in
theorem wedgeRaw_continuous {β : V → V →L[ℝ] ℝ} (hβ : Continuous β) {f : V → Lam V} (hf : Continuous f) :
    Continuous (C.wedgeRaw β f) := by
  apply C.pt_continuous_frmT
  intro k
  cases k with
  | zero => exact continuous_const
  | succ j => exact (sch_continuous_wedge1 j).comp (hβ.prodMk (C.continuous_unfrm hf j))

noncomputable def wedgeField (β : V → V →L[ℝ] ℝ) (x : V) : Lam V →L[ℂ] Lam V := by
  letI : FiniteDimensional ℂ (Lam V) := inferInstanceAs (FiniteDimensional ℂ (PiLp 2 fun k : Fin (Module.finrank ℝ V+1) => Fib V k))
  exact LinearMap.toContinuousLinearMap
    { toFun := fun f => C.wedgeRaw β (fun _ => f) x
      map_add' f g := congrFun (C.wedgeRaw_add β (fun _ => f) (fun _ => g)) x
      map_smul' a f := congrFun (C.wedgeRaw_smul β a (fun _ => f)) x }

omit [MeasurableSpace V] [BorelSpace V] in
theorem wedgeField_apply (β : V → V →L[ℝ] ℝ) (x : V) (f : V → Lam V) : C.wedgeField β x (f x) = C.wedgeRaw β f x :=
  C.wedgeRaw_point β rfl

omit [MeasurableSpace V] [BorelSpace V] in
theorem wedgeField_continuous {β : V → V →L[ℝ] ℝ} (hβ : Continuous β) : Continuous (C.wedgeField β) := by
  let : FiniteDimensional ℂ (Lam V) := inferInstanceAs (FiniteDimensional ℂ (PiLp 2 fun k : Fin (Module.finrank ℝ V+1) => Fib V k))
  refine continuous_clm_apply.2 fun f => ?_
  exact C.wedgeRaw_continuous hβ continuous_const

omit [MeasurableSpace V] [BorelSpace V] in
theorem wedgeField_bound : ∃ K : ℝ, 0 ≤ K ∧ ∀ (β : V → V →L[ℝ] ℝ) (x : V),
    ‖C.wedgeField β x‖ ≤ K * ‖(β x).comp ((C.frame x).symm : V →L[ℝ] V)‖ := by
  obtain ⟨K,hK,hKb⟩ := C.exists_norm_frmT_wedge_le_framed
  refine ⟨K,hK,fun β x => (C.wedgeField β x).opNorm_le_bound (by positivity) fun v => ?_⟩
  have h := hKb β (C.unfrm fun _ => v) x
  rw [C.frmT_unfrm] at h
  exact h.trans_eq (by ring)

noncomputable def wedgeMulOp {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (β : V → V →L[ℝ] ℝ) (hβ : Continuous β)
    {B : ℝ} (hB : 0 ≤ B) (hBb : ∀ x, ‖(β x).comp ((C.frame x).symm : V →L[ℝ] V)‖ ≤ B) : C.wLp s p →L[ℂ] C.wLp s p :=
  C.pointFieldOp (C.wedgeField β) (C.wedgeField_continuous hβ) (mul_nonneg (Classical.choose_spec C.wedgeField_bound).1 hB)
    (fun x => ((Classical.choose_spec C.wedgeField_bound).2 β x).trans (mul_le_mul_of_nonneg_left (hBb x) (Classical.choose_spec C.wedgeField_bound).1))

theorem wedgeMulOp_coe {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (β : V → V →L[ℝ] ℝ) (hβ : Continuous β)
    {B : ℝ} (hB : 0 ≤ B) (hBb : ∀ x, ‖(β x).comp ((C.frame x).symm : V →L[ℝ] V)‖ ≤ B) (f : C.wLp s p) :
    ((C.wedgeMulOp β hβ hB hBb f : C.Amb) : V → Lam V) =ᵐ[C.vol] C.wedgeRaw β (f : C.Amb) := by
  unfold wedgeMulOp
  exact (C.pointFieldOp_coe _ _ _ _ f).trans (.of_forall fun x => C.wedgeField_apply β x (f : C.Amb))

theorem wedgeMulOp_ambOf {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (β : V → V →L[ℝ] ℝ) (hβ : Continuous β)
    {B : ℝ} (hB : 0 ≤ B) (hBb : ∀ x, ‖(β x).comp ((C.frame x).symm : V →L[ℝ] V)‖ ≤ B) (f : C.wLp s p) {u : V → Lam V}
    (hu : Continuous u) (hf : (f : C.Amb) = C.ambOf u) :
    (C.wedgeMulOp β hβ hB hBb f : C.Amb) = C.ambOf (C.wedgeRaw β u) := by
  apply AEEqFun.ext
  have hco := C.pt_coe_ambOf hu.aestronglyMeasurable
  rw [← hf] at hco
  filter_upwards [hco,C.wedgeMulOp_coe β hβ hB hBb f,
    C.pt_coe_ambOf (C.wedgeRaw_continuous hβ hu).aestronglyMeasurable] with y h1 h2 h3
  rw [h2,h3,C.wedgeRaw_point β h1]

end Chart

end Bost.Lafforgue
