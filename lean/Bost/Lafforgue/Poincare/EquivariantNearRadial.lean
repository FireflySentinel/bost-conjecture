module

public import Bost.Lafforgue.Poincare.EquivariantNearCompact

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal BoundedContinuousFunction

namespace Bost.Lafforgue

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]

namespace Chart

variable (C : Chart V Q)

theorem bounded_wt_norm {s : ℝ} {p : ℝ≥0∞} (hz : C.region s p) (f : V →ᵇ Lam V) :
    MemLp (fun x => wt s x • f x) p C.vol ∧
      eLpNorm (fun x => wt s x • f x) p C.vol ≤ ‖f‖ₑ * eLpNorm (wt (V := V) s) p C.vol := by
  have hme := ((sch_continuous_wt s).smul f.continuous).aestronglyMeasurable (μ := C.vol)
  have hn (x : V) : ‖wt s x • f x‖ₑ ≤ ‖f‖ₑ * ENNReal.ofReal (wt s x) := by
    rw [sch_enorm_wt_smul, mul_comm]
    have h : ‖f x‖ₑ ≤ ‖f‖ₑ := by
      rw [← ofReal_norm, ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (f.norm_coe_le_norm x)
    gcongr
  have hp : 0 < p := zero_lt_one.trans hz.1
  have hb : eLpNorm (fun x => wt s x • f x) p C.vol ≤ ‖f‖ₑ * eLpNorm (wt (V := V) s) p C.vol := by
    calc _ ≤ eLpNorm (fun x => ‖f‖ₑ * ENNReal.ofReal (wt s x)) p C.vol :=
        eLpNorm_mono_enorm hme fun x => (hn x).trans_eq (enorm_eq_self _).symm
      _ = _ := by
        rw [eLpNorm_const_mul_ennreal_of_pos hp]
        congr 1
        exact eLpNorm_ofReal _ (.of_forall fun x => (Real.exp_pos _).le)
  exact ⟨hb.trans_lt (ENNReal.mul_lt_top enorm_lt_top (C.p336_memLp_wt_real hz)),hb⟩

theorem bounded_I_norm {s : ℝ} {p : ℝ≥0∞} (hz : C.region s p) :
    ∃ M : ℝ≥0∞, M ≠ ∞ ∧ ∀ f : V →ᵇ Lam V,
      MemLp (fun x => wt s x • C.Iraw f x) p C.vol ∧
        eLpNorm (fun x => wt s x • C.Iraw f x) p C.vol ≤ M * ‖f‖ₑ := by
  obtain ⟨MI,hMI,hIb⟩ := C.Iraw_bound {(s,p)} isCompact_singleton
    (fun z hz' => by rw [Set.mem_singleton_iff.1 hz']; exact hz)
  let W := eLpNorm (wt (V := V) s) p C.vol
  have hW : W ≠ ∞ := (C.p336_memLp_wt_real hz).eLpNorm_ne_top
  refine ⟨MI * (1 + W), ENNReal.mul_ne_top hMI (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top,hW⟩), fun f => ?_⟩
  have hbf : ∀ x : V, ‖x‖ ≤ 1 → ‖f x‖ₑ ≤ ‖f‖ₑ := fun x _ => by
    rw [← ofReal_norm, ← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (f.norm_coe_le_norm x)
  have h := hIb (s,p) rfl f ‖f‖ₑ f.continuous hbf
  have h' : eLpNorm (fun x => wt s x • C.Iraw f x) p C.vol ≤ MI * (1 + W) * ‖f‖ₑ := by
    calc _ ≤ MI * (‖f‖ₑ + eLpNorm (fun x => wt s x • f x) p C.vol) := h
      _ ≤ MI * (‖f‖ₑ + ‖f‖ₑ * W) := by gcongr; exact (C.bounded_wt_norm hz f).2
      _ = _ := by ring
  exact ⟨h'.trans_lt (ENNReal.mul_lt_top (ENNReal.mul_lt_top hMI.lt_top (ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top,hW.lt_top⟩)) enorm_lt_top),h'⟩

noncomputable def IBCFLin {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.region s p) :
    (V →ᵇ Lam V) →ₗ[ℂ] C.wLp s p where
  toFun f := ⟨C.ambOf (C.Iraw f), C.p336_ambOf_mem_of_memLp ((Classical.choose_spec (C.bounded_I_norm hz)).2 f).1⟩
  map_add' f g := by
    apply Subtype.ext
    change C.ambOf (C.Iraw (f + g : V →ᵇ Lam V)) = C.ambOf (C.Iraw f) + C.ambOf (C.Iraw g)
    rw [show ((f + g : V →ᵇ Lam V) : V → Lam V) = (f : V → Lam V) + (g : V → Lam V) from rfl,
      C.Iraw_add f.continuous g.continuous,
      C.pt_ambOf_add (C.continuous_Iraw f.continuous).aestronglyMeasurable (C.continuous_Iraw g.continuous).aestronglyMeasurable]
  map_smul' a f := by
    apply Subtype.ext
    change C.ambOf (C.Iraw (a • f : V →ᵇ Lam V)) = a • C.ambOf (C.Iraw f)
    rw [show ((a • f : V →ᵇ Lam V) : V → Lam V) = a • (f : V → Lam V) from rfl, C.Iraw_smul,
      C.pt_ambOf_smul a (C.continuous_Iraw f.continuous).aestronglyMeasurable]

noncomputable def IBCFOp {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.region s p) :
    (V →ᵇ Lam V) →L[ℂ] C.wLp s p :=
  (C.IBCFLin hz).mkContinuousOfExistsBound (by
    obtain ⟨M,hM,hb⟩ := C.bounded_I_norm hz
    refine ⟨M.toReal, fun f => ?_⟩
    rw [C.norm_wLp]
    have hcoe := C.pt_coe_ambOf (C.continuous_Iraw f.continuous).aestronglyMeasurable
    have he : eLpNorm (fun y => wt s y • ((C.IBCFLin hz f : C.wLp s p) : C.Amb) y) p C.vol =
        eLpNorm (fun y => wt s y • C.Iraw f y) p C.vol := by
      apply eLpNorm_congr_ae
      exact hcoe.mono fun y hy => by
        change wt s y • (C.ambOf (C.Iraw f)) y = wt s y • C.Iraw f y
        rw [hy]
    rw [he, ← toReal_enorm, ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top hM enorm_ne_top) (hb f).2)

theorem IBCFOp_apply {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.region s p) (f : V →ᵇ Lam V) :
    (C.IBCFOp hz f : C.Amb) = C.ambOf (C.Iraw f) := rfl

end Chart

end Bost.Lafforgue
