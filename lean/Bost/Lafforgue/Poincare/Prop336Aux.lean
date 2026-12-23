module

public import Bost.Lafforgue.Poincare.Radial
public import Bost.Lafforgue.Poincare.ActionBase
public import Bost.Lafforgue.Poincare.CartanCalc

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace Bost.Lafforgue

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]

namespace Chart

variable (C : Chart V Q)

theorem p336_aesm_of_memLp_wt {s : ℝ} {p : ℝ≥0∞} {f : V → Lam V}
    (hf : MemLp (fun A => wt s A • f A) p C.vol) : AEStronglyMeasurable f C.vol := by
  have h1 : Continuous fun A : V => Real.exp (s * ‖A‖) := by fun_prop
  refine (h1.aestronglyMeasurable.smul hf.aestronglyMeasurable).congr
    (Eventually.of_forall fun A => ?_)
  change Real.exp (s * ‖A‖) • (wt s A • f A) = f A
  rw [smul_smul, mul_comm, wt_mul_exp, one_smul]

theorem p336_ambOf_mem_of_memLp {s : ℝ} {p : ℝ≥0∞} {f : V → Lam V}
    (hf : MemLp (fun A => wt s A • f A) p C.vol) : C.ambOf f ∈ C.wLp s p := by
  refine hf.ae_eq ?_
  filter_upwards [C.pt_coe_ambOf (C.p336_aesm_of_memLp_wt hf)] with A hA
  rw [hA]

theorem p336_memLp_Jraw {s : ℝ} {p : ℝ≥0∞} (hz : C.region s p) (c : ℂ) {f : V → Lam V}
    (hf : MemLp (fun A => wt s A • f A) p C.vol) :
    MemLp (fun A => wt s A • (C.Jraw (c, f)).2 A) p C.vol := by
  obtain ⟨M, hM⟩ := C.Jraw_bound {(s, p)} isCompact_singleton
    (fun z hz' => by rw [Set.mem_singleton_iff.1 hz']; exact hz)
  exact (hM (s, p) rfl c f hf).1

theorem p336_aesm_Jraw {s : ℝ} {p : ℝ≥0∞} (hz : C.region s p) (c : ℂ) {f : V → Lam V}
    (hf : MemLp (fun A => wt s A • f A) p C.vol) :
    AEStronglyMeasurable (C.Jraw (c, f)).2 C.vol :=
  C.p336_aesm_of_memLp_wt (C.p336_memLp_Jraw hz c hf)

theorem p336_memLp_wt_real {s : ℝ} {p : ℝ≥0∞} (hz : C.region s p) :
    MemLp (fun A => wt s A) p C.vol := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hz.1).ne'
  have hc : Continuous fun A : V => wt s A := by unfold wt; fun_prop
  rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top hp0 hz.2.1 hc.aestronglyMeasurable]
  refine lt_of_le_of_lt (le_of_eq (lintegral_congr fun A => ?_)) (C.lintegral_wt_lt_top hz)
  have hw : 0 ≤ wt s A := (Real.exp_pos _).le
  rw [Real.enorm_eq_ofReal hw, ENNReal.ofReal_rpow_of_nonneg hw ENNReal.toReal_nonneg]

theorem p336_memLp_wt_const {s : ℝ} {p : ℝ≥0∞} (hz : C.region s p) (c : Lam V) :
    MemLp (fun A => wt s A • c) p C.vol := by
  have hc : Continuous fun A : V => wt s A := by unfold wt; fun_prop
  refine ((C.p336_memLp_wt_real hz).const_mul ‖c‖).of_le
    (hc.smul continuous_const).aestronglyMeasurable (Eventually.of_forall fun A => ?_)
  have hw : 0 ≤ wt s A := (Real.exp_pos _).le
  rw [norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hw,
    abs_of_nonneg (mul_nonneg (norm_nonneg c) hw), mul_comm]

theorem p336_Jraw_add_amb {s : ℝ} {p : ℝ≥0∞} (hz : C.region s p) (c c' : ℂ) {a b : C.Amb}
    (ha : MemLp (fun A => wt s A • (a : V → Lam V) A) p C.vol)
    (hb : MemLp (fun A => wt s A • (b : V → Lam V) A) p C.vol) :
    (C.Jraw (c + c', ((a + b : C.Amb) : V → Lam V))).1 =
        (C.Jraw (c, (a : V → Lam V))).1 + (C.Jraw (c', (b : V → Lam V))).1 ∧
      C.ambOf (C.Jraw (c + c', ((a + b : C.Amb) : V → Lam V))).2 =
        C.ambOf (C.Jraw (c, (a : V → Lam V))).2 + C.ambOf (C.Jraw (c', (b : V → Lam V))).2 := by
  have hab : a + b ∈ C.wLp s p := add_mem ((C.pt_mem_wLp_iff a).2 ha) ((C.pt_mem_wLp_iff b).2 hb)
  obtain ⟨e1, e2⟩ := C.Jraw_congr_ae (c + c') (AEEqFun.coeFn_add a b)
  obtain ⟨a1, a2⟩ := C.Jraw_add hz c c' ha hb
  refine ⟨e1.trans a1, ?_⟩
  rw [← C.pt_ambOf_add (C.p336_aesm_Jraw hz c ha) (C.p336_aesm_Jraw hz c' hb)]
  exact C.pt_ambOf_congr (C.p336_aesm_Jraw hz _ ((C.pt_mem_wLp_iff _).1 hab)) (e2.trans a2)

theorem p336_Jraw_smul_amb {s : ℝ} {p : ℝ≥0∞} (hz : C.region s p) (a c : ℂ) {b : C.Amb}
    (hb : MemLp (fun A => wt s A • (b : V → Lam V) A) p C.vol) :
    (C.Jraw (a * c, ((a • b : C.Amb) : V → Lam V))).1 = a * (C.Jraw (c, (b : V → Lam V))).1 ∧
      C.ambOf (C.Jraw (a * c, ((a • b : C.Amb) : V → Lam V))).2 =
        a • C.ambOf (C.Jraw (c, (b : V → Lam V))).2 := by
  have hab : a • b ∈ C.wLp s p := Submodule.smul_mem _ a ((C.pt_mem_wLp_iff b).2 hb)
  obtain ⟨e1, e2⟩ := C.Jraw_congr_ae (a * c) (AEEqFun.coeFn_smul a b)
  have hs := C.Jraw_smul a c (b : V → Lam V)
  refine ⟨by rw [e1, hs, Prod.smul_fst, smul_eq_mul], ?_⟩
  rw [← C.pt_ambOf_smul a (C.p336_aesm_Jraw hz c hb)]
  refine C.pt_ambOf_congr (C.p336_aesm_Jraw hz _ ((C.pt_mem_wLp_iff _).1 hab))
    (e2.trans (EventuallyEq.of_eq ?_))
  rw [hs, Prod.smul_snd]

omit [MeasurableSpace V] [BorelSpace V] in
theorem p336_compCLM_constForm_one (k : ℕ) (A B : V) (L L' : V →L[ℝ] V) :
    ((constForm 1 : TForm V) k A).compContinuousLinearMap L =
      ((constForm 1 : TForm V) k B).compContinuousLinearMap L' := by
  cases k with
  | zero =>
    rw [CartanCalc.cclm_zero_zero, CartanCalc.cclm_zero_zero]
    rfl
  | succ m =>
    rw [show (constForm 1 : TForm V) (m + 1) = 0 from rfl]
    simp only [Pi.zero_apply, pt_zero_comp]

omit [MeasurableSpace V] [BorelSpace V] in
theorem p336_frmT_constForm_one (A : V) : C.frmT (constForm 1) A = C.frmT (constForm 1) 0 := by
  simp only [frmT, frm]
  congr 1
  funext k
  rw [p336_compCLM_constForm_one (k : ℕ) A 0 ((C.frame A).symm : V →L[ℝ] V)
    ((C.frame 0).symm : V →L[ℝ] V)]

end Chart

end Bost.Lafforgue
