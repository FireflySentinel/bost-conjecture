module

public import Bost.Lafforgue.Poincare.EquivariantKernelWeighted

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal BoundedContinuousFunction

namespace Bost.Lafforgue

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]

namespace Chart

variable (C : Chart V Q)

theorem Kraw_memLp {s : ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ ∞) {f : V → Lam V}
    (hf : MemLp (fun z => wt s z • f z) p C.vol) : MemLp (fun z => wt s z • C.Kraw f z) p C.vol := by
  obtain ⟨c,r,hc,hr,hb⟩ := C.Kraw_bound
  have h := hb s p f hp hpt (C.aesm_of_memLp_wt hf)
  exact h.2.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.eLpNorm_lt_top)

noncomputable def KLin {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ∞) : C.wLp s p →ₗ[ℂ] C.wLp s p where
  toFun f := ⟨C.ambOf (C.Kraw (f : C.Amb)), C.p336_ambOf_mem_of_memLp (C.Kraw_memLp Fact.out hpt f.2)⟩
  map_add' f g := by
    apply Subtype.ext
    change C.ambOf (C.Kraw (↑(f+g) : C.Amb)) = C.ambOf (C.Kraw (f : C.Amb)) + C.ambOf (C.Kraw (g : C.Amb))
    rw [← C.pt_ambOf_add (C.aesm_of_memLp_wt (C.Kraw_memLp Fact.out hpt f.2)) (C.aesm_of_memLp_wt (C.Kraw_memLp Fact.out hpt g.2))]
    apply C.pt_ambOf_congr (C.aesm_of_memLp_wt (C.Kraw_memLp Fact.out hpt (f+g).2))
    rw [Submodule.coe_add,C.Kraw_congr_ae (AEEqFun.coeFn_add (f : C.Amb) (g : C.Amb))]
    exact C.Kraw_add s p Fact.out f.2 g.2
  map_smul' c f := by
    apply Subtype.ext
    change C.ambOf (C.Kraw (↑(c • f) : C.Amb)) = c • C.ambOf (C.Kraw (f : C.Amb))
    rw [Submodule.coe_smul,C.Kraw_congr_ae (AEEqFun.coeFn_smul c (f : C.Amb)),C.Kraw_smul,
      C.pt_ambOf_smul c (C.aesm_of_memLp_wt (C.Kraw_memLp Fact.out hpt f.2))]

theorem KLin_coe {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ∞) (f : C.wLp s p) :
    ((C.KLin hpt f : C.Amb) : V → Lam V) =ᵐ[C.vol] C.Kraw (f : C.Amb) :=
  C.pt_coe_ambOf (C.aesm_of_memLp_wt (C.Kraw_memLp Fact.out hpt f.2))

noncomputable def KOp {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ∞) : C.wLp s p →L[ℂ] C.wLp s p :=
  (C.KLin hpt).mkContinuousOfExistsBound (by
    obtain ⟨c,r,hc,hr,hb⟩ := C.Kraw_bound
    refine ⟨c*Real.exp (|s| * r),fun f => ?_⟩
    have h := (hb s p (f : C.Amb) Fact.out hpt (f : C.Amb).aestronglyMeasurable).2
    rw [C.norm_wLp,C.norm_wLp, eLpNorm_congr_ae ((C.KLin_coe hpt f).mono fun z hz => by rw [hz])]
    exact (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top f.2.eLpNorm_ne_top) h).trans_eq
      (by rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)]))

theorem KOp_coe {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ∞) (f : C.wLp s p) :
    ((C.KOp hpt f : C.Amb) : V → Lam V) =ᵐ[C.vol] C.Kraw (f : C.Amb) := C.KLin_coe hpt f

theorem KrawSet_split {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1) {f : V → Lam V}
    (hf : StronglyMeasurable f) (hfl : LocallyIntegrable f C.vol) :
    C.Kraw f =ᵐ[C.vol] C.KrawSet (Ioc 0 b) f + C.KrawSet (Ioc b 1) f := by
  filter_upwards [C.KlocFrom_split hb hb' (C.sch_sm_unfrm hf) (C.sch_local_unfrm hfl)] with y hy
  change C.frmT (C.Kloc (C.unfrm f)) y = _
  have he := C.pt_frmT_add (C.KlocFrom (fun x => C.avgHomSet (Ioc 0 b) x (C.unfrm f)))
    (C.KlocFrom (fun x => C.avgHomSet (Ioc b 1) x (C.unfrm f)))
  change _ = (C.frmT (C.KlocFrom (fun x => C.avgHomSet (Ioc 0 b) x (C.unfrm f))) +
    C.frmT (C.KlocFrom (fun x => C.avgHomSet (Ioc b 1) x (C.unfrm f)))) y
  rw [← he]
  ext k v
  simp only [frmT,frm,PiLp.toLp_apply,Pi.add_apply,hy]

end Chart

end Bost.Lafforgue
