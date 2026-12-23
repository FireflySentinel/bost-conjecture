module

public import Bost.Lafforgue.Poincare.Forms
public import Mathlib.MeasureTheory.Function.LpSpace.Complete

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace Bost.Lafforgue

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]

noncomputable def wt (s : ℝ) (A : V) : ℝ := Real.exp (-(s * ‖A‖))

namespace Chart

variable (C : Chart V Q)

abbrev Amb : Type := V →ₘ[C.vol] Lam V

open Classical in
noncomputable def ambOf (f : V → Lam V) : C.Amb :=
  if h : AEStronglyMeasurable f C.vol then AEEqFun.mk f h else 0

noncomputable def wLp (s : ℝ) (p : ℝ≥0∞) : Submodule ℂ C.Amb where
  carrier := {f | MemLp (fun A => wt s A • (f : V → Lam V) A) p C.vol}
  add_mem' := by
    intro f g hf hg
    refine MemLp.ae_eq ?_ (MemLp.add hf hg)
    filter_upwards [AEEqFun.coeFn_add f g] with A hA
    simp [hA, smul_add]
  zero_mem' := by
    have h0 : MemLp (0 : V → Lam V) p C.vol := MemLp.zero
    refine MemLp.ae_eq ?_ h0
    filter_upwards [AEEqFun.coeFn_zero (μ := C.vol) (β := Lam V)] with A hA
    simp [hA]
  smul_mem' := by
    intro c f hf
    refine MemLp.ae_eq ?_ (MemLp.const_smul hf c)
    filter_upwards [AEEqFun.coeFn_smul c f] with A hA
    simp [hA, smul_comm c (wt s A)]

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem wt_mul_exp (s : ℝ) (A : V) : wt s A * Real.exp (s * ‖A‖) = 1 := by
  rw [wt, ← Real.exp_add, neg_add_cancel, Real.exp_zero]

theorem memLp_wt {s : ℝ} {p : ℝ≥0∞} (f : C.wLp s p) :
    MemLp (fun A => wt s A • ((f : C.Amb) : V → Lam V) A) p C.vol := f.2

noncomputable def wTo {s : ℝ} {p : ℝ≥0∞} (f : C.wLp s p) : Lp (Lam V) p C.vol :=
  (C.memLp_wt f).toLp _

theorem coeFn_wTo {s : ℝ} {p : ℝ≥0∞} (f : C.wLp s p) :
    (C.wTo f : V → Lam V) =ᵐ[C.vol] fun A => wt s A • ((f : C.Amb) : V → Lam V) A :=
  MemLp.coeFn_toLp _

theorem aestronglyMeasurable_expSmul {p : ℝ≥0∞} (s : ℝ) (g : Lp (Lam V) p C.vol) :
    AEStronglyMeasurable (fun A => Real.exp (s * ‖A‖) • (g : V → Lam V) A) C.vol := by
  have h1 : Continuous fun A : V => Real.exp (s * ‖A‖) := by fun_prop
  exact h1.aestronglyMeasurable.smul (Lp.aestronglyMeasurable g)

noncomputable def wInvAmb {p : ℝ≥0∞} (s : ℝ) (g : Lp (Lam V) p C.vol) : C.Amb :=
  AEEqFun.mk _ (C.aestronglyMeasurable_expSmul s g)

theorem coeFn_wInvAmb {p : ℝ≥0∞} (s : ℝ) (g : Lp (Lam V) p C.vol) :
    ((C.wInvAmb s g : C.Amb) : V → Lam V) =ᵐ[C.vol]
      fun A => Real.exp (s * ‖A‖) • (g : V → Lam V) A :=
  AEEqFun.coeFn_mk _ _

theorem wt_smul_wInvAmb {p : ℝ≥0∞} (s : ℝ) (g : Lp (Lam V) p C.vol) :
    (fun A => wt s A • ((C.wInvAmb s g : C.Amb) : V → Lam V) A) =ᵐ[C.vol] g := by
  filter_upwards [C.coeFn_wInvAmb s g] with A hA
  rw [hA, smul_smul, wt_mul_exp, one_smul]

noncomputable def wInv {p : ℝ≥0∞} (s : ℝ) (g : Lp (Lam V) p C.vol) : C.wLp s p :=
  ⟨C.wInvAmb s g, (Lp.memLp g).ae_eq (C.wt_smul_wInvAmb s g).symm⟩

theorem wTo_add {s : ℝ} {p : ℝ≥0∞} (f g : C.wLp s p) :
    C.wTo (f+g) = C.wTo f+C.wTo g := by
  apply Lp.ext
  filter_upwards [C.coeFn_wTo (f+g), C.coeFn_wTo f, C.coeFn_wTo g,
    Lp.coeFn_add (C.wTo f) (C.wTo g), AEEqFun.coeFn_add (f : C.Amb) (g : C.Amb)]
    with A h1 h2 h3 h4 h5
  change (((f+g : C.wLp s p) : C.Amb) : V → Lam V) A = ((f : C.Amb) : V → Lam V) A + ((g : C.Amb) : V → Lam V) A at h5
  exact h1.trans ((congrArg (fun x : Lam V => wt s A • x) h5).trans
    ((smul_add (wt s A) ((f : C.Amb) A) ((g : C.Amb) A)).trans
      ((congrArg₂ Add.add h2 h3).symm.trans h4.symm)))

theorem wTo_smul {s : ℝ} {p : ℝ≥0∞} (c : ℂ) (f : C.wLp s p) :
    C.wTo (c • f) = c • C.wTo f := by
  apply Lp.ext
  filter_upwards [C.coeFn_wTo (c • f), C.coeFn_wTo f, Lp.coeFn_smul c (C.wTo f),
    AEEqFun.coeFn_smul c (f : C.Amb)] with A h1 h2 h3 h4
  change (((c • f : C.wLp s p) : C.Amb) : V → Lam V) A =
    c • ((f : C.Amb) : V → Lam V) A at h4
  change ((c • C.wTo f : Lp (Lam V) p C.vol) : V → Lam V) A =
    c • (C.wTo f : V → Lam V) A at h3
  exact h1.trans ((congrArg (fun x : Lam V => wt s A • x) h4).trans
    ((smul_comm (wt s A) c ((f : C.Amb) A)).trans
      ((congrArg (fun x : Lam V => c • x) h2).symm.trans h3.symm)))

theorem wInv_wTo {s : ℝ} {p : ℝ≥0∞} (f : C.wLp s p) :
    C.wInv s (C.wTo f) = f := by
  apply Subtype.ext
  apply AEEqFun.ext
  filter_upwards [C.coeFn_wInvAmb s (C.wTo f), C.coeFn_wTo f] with A h1 h2
  change ((C.wInvAmb s (C.wTo f) : C.Amb) : V → Lam V) A = _
  rw [h1, h2, smul_smul, mul_comm, wt_mul_exp, one_smul]

theorem wTo_wInv {s : ℝ} {p : ℝ≥0∞} (g : Lp (Lam V) p C.vol) :
    C.wTo (C.wInv s g) = g := by
  apply Lp.ext
  exact (C.coeFn_wTo (C.wInv s g)).trans (C.wt_smul_wInvAmb s g)

noncomputable def wEquiv (s : ℝ) (p : ℝ≥0∞) : C.wLp s p ≃ₗ[ℂ] Lp (Lam V) p C.vol where
  toFun f := C.wTo f
  map_add' := C.wTo_add
  map_smul' := C.wTo_smul
  invFun g := C.wInv s g
  left_inv := C.wInv_wTo
  right_inv := C.wTo_wInv

theorem wEquiv_apply (s : ℝ) (p : ℝ≥0∞) (f : C.wLp s p) :
    (C.wEquiv s p f : V → Lam V) =ᵐ[C.vol] fun A => wt s A • ((f : C.Amb) : V → Lam V) A :=
  C.coeFn_wTo f

noncomputable instance (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] : NormedAddCommGroup (C.wLp s p) :=
  NormedAddCommGroup.induced _ _ (C.wEquiv s p).toLinearMap (C.wEquiv s p).injective

noncomputable instance (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] : NormedSpace ℂ (C.wLp s p) :=
  NormedSpace.induced ℂ _ _ (C.wEquiv s p).toLinearMap

theorem norm_wLp (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (f : C.wLp s p) :
    ‖f‖ = (eLpNorm (fun A => wt s A • ((f : C.Amb) : V → Lam V) A) p C.vol).toReal := by
  change ‖C.wEquiv s p f‖ = _
  rw [Lp.norm_def, eLpNorm_congr_ae (C.wEquiv_apply s p f)]

instance (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] : CompleteSpace (C.wLp s p) :=
  let e : C.wLp s p ≃ₗᵢ[ℂ] Lp (Lam V) p C.vol := ⟨C.wEquiv s p, fun _ => rfl⟩
  e.toIsometryEquiv.completeSpace

noncomputable def testGraph (s : ℝ) (p : ℝ≥0∞) : Submodule ℂ (C.wLp s p × C.wLp s p) :=
  Submodule.span ℂ {x | ∃ ω : TForm V, ω.IsTest ∧ (x.1 : C.Amb) = C.ambOf (C.frmT ω) ∧
    (x.2 : C.Amb) = C.ambOf (C.frmT ω.d)}

noncomputable def Edom (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Submodule ℂ (C.wLp s p × C.wLp s p) :=
  (C.testGraph s p).topologicalClosure

noncomputable def Eamb (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] : Submodule ℂ (C.Amb × C.Amb) :=
  (C.Edom s p).map ((C.wLp s p).subtype.prodMap (C.wLp s p).subtype)

end Chart

end Bost.Lafforgue
