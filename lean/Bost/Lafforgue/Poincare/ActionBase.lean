module

public import Bost.Lafforgue.Poincare.Ops

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace Bost.Lafforgue

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]

namespace Chart

variable (C : Chart V Q)

theorem pt_ambOf_of {f : V → Lam V} (hf : AEStronglyMeasurable f C.vol) :
    C.ambOf f = AEEqFun.mk f hf := by
  simp only [ambOf, hf, dite_true]

theorem pt_coe_ambOf {f : V → Lam V} (hf : AEStronglyMeasurable f C.vol) :
    ((C.ambOf f : C.Amb) : V → Lam V) =ᵐ[C.vol] f := by
  rw [C.pt_ambOf_of hf]
  exact AEEqFun.coeFn_mk f hf

theorem pt_ambOf_coe (f : C.Amb) : C.ambOf (f : V → Lam V) = f := by
  rw [C.pt_ambOf_of f.aestronglyMeasurable]
  exact AEEqFun.mk_coeFn f

theorem pt_ambOf_congr {f g : V → Lam V} (hf : AEStronglyMeasurable f C.vol)
    (h : f =ᵐ[C.vol] g) : C.ambOf f = C.ambOf g := by
  rw [C.pt_ambOf_of hf, C.pt_ambOf_of (hf.congr h)]
  exact AEEqFun.mk_eq_mk.2 h

theorem pt_ambOf_add {f g : V → Lam V} (hf : AEStronglyMeasurable f C.vol)
    (hg : AEStronglyMeasurable g C.vol) : C.ambOf (f + g) = C.ambOf f + C.ambOf g := by
  rw [C.pt_ambOf_of hf, C.pt_ambOf_of hg, C.pt_ambOf_of (hf.add hg)]
  exact (AEEqFun.mk_add_mk f g hf hg).symm

theorem pt_ambOf_smul (c : ℂ) {f : V → Lam V} (hf : AEStronglyMeasurable f C.vol) :
    C.ambOf (c • f) = c • C.ambOf f := by
  rw [C.pt_ambOf_of hf, C.pt_ambOf_of (hf.const_smul c), AEEqFun.smul_mk]

theorem pt_ambOf_zero : C.ambOf (0 : V → Lam V) = 0 := by
  have h0 : AEStronglyMeasurable (0 : V → Lam V) C.vol := aestronglyMeasurable_const
  rw [C.pt_ambOf_of h0]
  rfl

omit [MeasurableSpace V] [BorelSpace V] in
theorem pt_continuous_det :
    Continuous fun A : V => |LinearMap.det ((C.frame A : V →L[ℝ] V) : V →ₗ[ℝ] V)| :=
  (ContinuousLinearMap.continuous_det.comp C.contDiff_frame.continuous).abs

instance pt_isLocallyFiniteMeasure_vol : IsLocallyFiniteMeasure C.vol :=
  IsLocallyFiniteMeasure.withDensity_ofReal C.pt_continuous_det

omit [MeasurableSpace V] [BorelSpace V] in
theorem pt_frmT_add (ω η : TForm V) : C.frmT (ω + η) = C.frmT ω + C.frmT η := by
  funext A
  simp only [frmT, Pi.add_apply]
  rw [← WithLp.toLp_add]
  congr 1
  funext k
  simp only [frm, Pi.add_apply]
  rw [← map_add]
  congr 1

omit [MeasurableSpace V] [BorelSpace V] in
theorem pt_frmT_smul (c : ℂ) (ω : TForm V) : C.frmT (c • ω) = c • C.frmT ω := by
  funext A
  simp only [frmT, Pi.smul_apply]
  rw [← WithLp.toLp_smul]
  congr 1
  funext k
  simp only [frm, Pi.smul_apply]
  rw [← map_smul]
  congr 1

omit [FiniteDimensional ℝ V] in
omit [MeasurableSpace V] [BorelSpace V] in
theorem pt_zero_comp {k : ℕ} (L : V →L[ℝ] V) :
    (0 : Alt V k).compContinuousLinearMap L = 0 := by
  ext v
  simp

omit [MeasurableSpace V] [BorelSpace V] in
theorem pt_frmT_zero : C.frmT (0 : TForm V) = 0 := by
  funext A
  simp only [frmT, Pi.zero_apply]
  rw [← WithLp.toLp_zero]
  congr 1
  funext k
  simp [frm, pt_zero_comp]

omit [MeasurableSpace V] [BorelSpace V] in
theorem pt_frmT_sub (ω η : TForm V) : C.frmT (ω - η) = C.frmT ω - C.frmT η := by
  rw [sub_eq_add_neg, ← neg_one_smul ℂ η, C.pt_frmT_add, C.pt_frmT_smul, neg_one_smul,
    ← sub_eq_add_neg]

omit [MeasurableSpace V] [BorelSpace V] in
theorem pt_unfrm_add (f g : V → Lam V) : C.unfrm (f + g) = C.unfrm f + C.unfrm g := by
  funext k A
  simp only [unfrm, Pi.add_apply]
  split_ifs with hk
  · rw [WithLp.ofLp_add, Pi.add_apply, map_add]
    ext v
    simp
  · simp

omit [MeasurableSpace V] [BorelSpace V] in
theorem pt_unfrm_smul (c : ℂ) (f : V → Lam V) : C.unfrm (c • f) = c • C.unfrm f := by
  funext k A
  simp only [unfrm, Pi.smul_apply]
  split_ifs with hk
  · rw [WithLp.ofLp_smul, Pi.smul_apply, map_smul]
    ext v
    simp
  · exact (smul_zero (A := Alt V k) c).symm

omit [MeasurableSpace V] [BorelSpace V] in
theorem pt_continuous_frmT (ω : TForm V) (hω : ∀ k, Continuous (ω k)) :
    Continuous (C.frmT ω) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => ?_)
  refine continuous_induced_rng.2 ?_
  have hL : Continuous fun A : V => ((C.frame A).symm : V →L[ℝ] V) :=
    C.contDiff_frame_symm.continuous
  have h : (fun A : V => ((C.frm (ω k) A : Fib V k) :
      EuclideanSpace ℂ (Fin (k : ℕ) → Fin (Module.finrank ℝ V)))) = fun A =>
      altCoords V k ((ω k A).compContinuousLinearMap ((C.frame A).symm : V →L[ℝ] V)) := by
    funext A
    rfl
  change Continuous (fun A : V => ((C.frm (ω k) A : Fib V k) :
      EuclideanSpace ℂ (Fin (k : ℕ) → Fin (Module.finrank ℝ V))))
  rw [h]
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun s => ?_)
  refine continuous_const.mul ?_
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply]
  have hk := hω k
  fun_prop

omit [MeasurableSpace V] [BorelSpace V] in
theorem pt_hasCompactSupport_frmT (ω : TForm V) (hω : ∀ k, HasCompactSupport (ω k)) :
    HasCompactSupport (C.frmT ω) := by
  have hK : IsCompact (⋃ k : Fin (Module.finrank ℝ V + 1), tsupport (ω k)) :=
    isCompact_iUnion fun k => hω k
  refine HasCompactSupport.of_support_subset_isCompact hK ?_
  intro A hA
  by_contra hA'
  apply hA
  simp only [mem_iUnion, not_exists] at hA'
  simp only [frmT]
  rw [← WithLp.toLp_zero]
  congr 1
  funext k
  have h0 : ω k A = 0 := image_eq_zero_of_notMem_tsupport (hA' k)
  simp [frm, h0, pt_zero_comp]

omit [MeasurableSpace V] [BorelSpace V] in
theorem pt_isTest_continuous (ω : TForm V) (hω : ω.IsTest) : Continuous (C.frmT ω) :=
  C.pt_continuous_frmT ω fun k => (hω k).1.continuous

omit [MeasurableSpace V] [BorelSpace V] in
theorem pt_isTest_hasCompactSupport (ω : TForm V) (hω : ω.IsTest) :
    HasCompactSupport (C.frmT ω) :=
  C.pt_hasCompactSupport_frmT ω fun k => (hω k).2

theorem pt_test_memLp (ω : TForm V) (hω : ω.IsTest) (s : ℝ) (p : ℝ≥0∞) :
    MemLp (fun A => wt s A • C.frmT ω A) p C.vol := by
  have hc : Continuous fun A => wt s A • C.frmT ω A := by
    have := C.pt_isTest_continuous ω hω
    unfold wt
    fun_prop
  refine hc.memLp_of_hasCompactSupport ?_
  refine (C.pt_isTest_hasCompactSupport ω hω).mono ?_
  intro A hA
  simp only [Function.mem_support] at hA ⊢
  intro h0
  apply hA
  rw [h0, smul_zero]

theorem pt_mem_wLp_iff {s : ℝ} {p : ℝ≥0∞} (f : C.Amb) :
    f ∈ C.wLp s p ↔ MemLp (fun A => wt s A • (f : V → Lam V) A) p C.vol :=
  Iff.rfl

theorem pt_test_mem (ω : TForm V) (hω : ω.IsTest) (s : ℝ) (p : ℝ≥0∞) :
    C.ambOf (C.frmT ω) ∈ C.wLp s p := by
  have hm : AEStronglyMeasurable (C.frmT ω) C.vol :=
    (C.pt_isTest_continuous ω hω).aestronglyMeasurable
  have h : MemLp (fun A => wt s A • ((C.ambOf (C.frmT ω) : C.Amb) : V → Lam V) A) p C.vol := by
    refine (C.pt_test_memLp ω hω s p).ae_eq ?_
    filter_upwards [C.pt_coe_ambOf hm] with A hA
    rw [hA]
  exact (C.pt_mem_wLp_iff _).2 h

end Chart

end Bost.Lafforgue
