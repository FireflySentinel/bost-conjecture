module

public import Bost.Almost.DeRhamFieldAction
public import Bost.Almost.DeRhamFieldDifferential
public import Bost.Almost.ThetaGraphTransport
public import Bost.Lafforgue.Poincare.EquivariantKOp
public import Bost.Lafforgue.Poincare.Weil
public import Bost.Lafforgue.Poincare.EquivariantGraphDefect

@[expose] public section

noncomputable section
open Set Filter Topology MeasureTheory ContinuousLinearMap
open scoped ENNReal

namespace Bost.Lafforgue.Chart

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V] (C : Chart V Q)

theorem Eraw_memLp {s : ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ ∞) {f : V → Lam V}
    (hf : MemLp (fun z => wt s z • f z) p C.vol) : MemLp (fun z => wt s z • C.Eraw f z) p C.vol := by
  obtain ⟨c,r,hc,hr,hb⟩ := C.Eraw_bound
  have h := hb s p f hp hpt (C.aesm_of_memLp_wt hf)
  exact h.2.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.eLpNorm_lt_top)

noncomputable def ELin {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ∞) : C.wLp s p →ₗ[ℂ] C.wLp s p where
  toFun f := ⟨C.ambOf (C.Eraw (f : C.Amb)), C.p336_ambOf_mem_of_memLp (C.Eraw_memLp Fact.out hpt f.2)⟩
  map_add' f g := by
    apply Subtype.ext
    change C.ambOf (C.Eraw (↑(f+g) : C.Amb)) = C.ambOf (C.Eraw (f : C.Amb)) + C.ambOf (C.Eraw (g : C.Amb))
    rw [← C.pt_ambOf_add (C.aesm_of_memLp_wt (C.Eraw_memLp Fact.out hpt f.2)) (C.aesm_of_memLp_wt (C.Eraw_memLp Fact.out hpt g.2))]
    apply C.pt_ambOf_congr (C.aesm_of_memLp_wt (C.Eraw_memLp Fact.out hpt (f+g).2))
    rw [Submodule.coe_add,C.Eraw_congr_ae (AEEqFun.coeFn_add (f : C.Amb) (g : C.Amb))]
    exact Eventually.of_forall (congrFun (C.Eraw_add s p Fact.out f.2 g.2))
  map_smul' c f := by
    apply Subtype.ext
    change C.ambOf (C.Eraw (↑(c • f) : C.Amb)) = c • C.ambOf (C.Eraw (f : C.Amb))
    rw [Submodule.coe_smul,C.Eraw_congr_ae (AEEqFun.coeFn_smul c (f : C.Amb)),C.Eraw_smul,
      C.pt_ambOf_smul c (C.aesm_of_memLp_wt (C.Eraw_memLp Fact.out hpt f.2))]

theorem ELin_coe {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ∞) (f : C.wLp s p) :
    ((C.ELin hpt f : C.Amb) : V → Lam V) =ᵐ[C.vol] C.Eraw (f : C.Amb) :=
  C.pt_coe_ambOf (C.aesm_of_memLp_wt (C.Eraw_memLp Fact.out hpt f.2))

noncomputable def EOp {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ∞) : C.wLp s p →L[ℂ] C.wLp s p :=
  (C.ELin hpt).mkContinuousOfExistsBound (by
    obtain ⟨c,r,hc,hr,hb⟩ := C.Eraw_bound
    refine ⟨c*Real.exp (|s| * r),fun f => ?_⟩
    have h := (hb s p (f : C.Amb) Fact.out hpt (f : C.Amb).aestronglyMeasurable).2
    rw [C.norm_wLp,C.norm_wLp, eLpNorm_congr_ae ((C.ELin_coe hpt f).mono fun z hz => by rw [hz])]
    exact (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top f.2.eLpNorm_ne_top) h).trans_eq
      (by rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)]))

theorem EOp_coe {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ∞) (f : C.wLp s p) :
    ((C.EOp hpt f : C.Amb) : V → Lam V) =ᵐ[C.vol] C.Eraw (f : C.Amb) := C.ELin_coe hpt f


def localKTest (ω : testFormSubmodule (V := V)) : testFormSubmodule (V := V) :=
  ⟨C.Kloc ω.val,C.isTest_Kloc ω.val ω.property⟩

def localETest (ω : testFormSubmodule (V := V)) : testFormSubmodule (V := V) :=
  ⟨C.Eloc ω.val,C.isTest_Eloc ω.val ω.property⟩

variable {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)

theorem KOp_testForm (ω : testFormSubmodule (V := V)) :
    C.KOp (s := s) hp (C.testFormWeighted ω) = C.testFormWeighted (C.localKTest ω) := by
  apply Subtype.ext
  change C.ambOf (C.Kraw (C.ambOf (C.frmT ω.val) : C.Amb)) = C.ambOf (C.frmT (C.Kloc ω.val))
  rw [C.Kraw_congr_ae (C.pt_coe_ambOf (C.pt_isTest_continuous ω.val ω.property).aestronglyMeasurable),Kraw,C.unfrm_frmT]

theorem EOp_testForm (ω : testFormSubmodule (V := V)) :
    C.EOp (s := s) hp (C.testFormWeighted ω) = C.testFormWeighted (C.localETest ω) := by
  apply Subtype.ext
  change C.ambOf (C.Eraw (C.ambOf (C.frmT ω.val) : C.Amb)) = C.ambOf (C.frmT (C.Eloc ω.val))
  rw [C.Eraw_congr_ae (C.pt_coe_ambOf (C.pt_isTest_continuous ω.val ω.property).aestronglyMeasurable),Eraw,C.unfrm_frmT]

theorem localKTest_derivative (ω : testFormSubmodule (V := V)) :
    testFormDerivative (C.localKTest ω) = ω - C.localETest ω - C.localKTest (testFormDerivative ω) := by
  apply Subtype.ext
  change (C.Kloc ω.val).d = ω.val-C.Eloc ω.val-C.Kloc ω.val.d
  exact eq_sub_of_add_eq (C.Kloc_homotopy ω.val ω.property)

def localKGraphMap : (C.wLp s p × C.wLp s p) →L[ℂ] (C.wLp s p × C.wLp s p) :=
  let K := C.KOp (s := s) hp
  let E := C.EOp (s := s) hp
  (K.comp (ContinuousLinearMap.fst ℂ _ _)).prod
    ((1-E).comp (ContinuousLinearMap.fst ℂ _ _) - K.comp (ContinuousLinearMap.snd ℂ _ _))

@[simp] theorem localKGraphMap_apply (x : C.wLp s p × C.wLp s p) : C.localKGraphMap hp x =
  (C.KOp (s := s) hp x.1,x.1-C.EOp hp x.1-C.KOp (s := s) hp x.2) := rfl

theorem localKGraphMap_core (ω : testFormSubmodule (V := V)) :
    C.localKGraphMap hp (C.testFormGraphEmb (s := s) (p := p) ω).val =
      (C.testFormGraphEmb (s := s) (p := p) (C.localKTest ω)).val := by
  apply Prod.ext
  · exact C.KOp_testForm hp ω
  · let e := C.testFormAmbientEmb s p
    change e ω-C.EOp hp (e ω)-C.KOp hp (e (testFormDerivative ω)) = e (testFormDerivative (C.localKTest ω))
    have h₁ := C.EOp_testForm (s := s) hp ω
    have h₂ := C.KOp_testForm (s := s) hp (testFormDerivative ω)
    have h₃ := (e.map_sub (ω-C.localETest ω) (C.localKTest (testFormDerivative ω))).trans
      (congrArg (fun u => u-e (C.localKTest (testFormDerivative ω))) (e.map_sub ω (C.localETest ω)))
    exact (congrArg₂ (fun u v => e ω-u-v) h₁ h₂).trans (h₃.symm.trans
      (congrArg e (C.localKTest_derivative ω).symm))

omit [MeasurableSpace V] [BorelSpace V] in
theorem closedGraphMap_of_core {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (D : Submodule ℂ X) (hD : IsClosed (D : Set X)) (G : X →L[ℂ] X)
    {Y : Type*} (e : Y → D) (hd : DenseRange e) (he : ∀ y, G (e y).val ∈ D) :
    ∀ x ∈ D, G x ∈ D := by
  have hc : IsClosed {x : D | G x.val ∈ D} := hD.preimage (G.continuous.comp continuous_subtype_val)
  have hr : Set.range e ⊆ {x : D | G x.val ∈ D} := Set.range_subset_iff.mpr he
  exact fun x hx => closure_minimal hr hc (hd ⟨x,hx⟩)

theorem localKGraph_mem : AnticommutatorOn (C.Edom s p) (C.KOp (s := s) hp) (1-C.EOp hp) :=
  closedGraphMap_of_core (C.Edom s p) (C.testGraph s p).isClosed_topologicalClosure
    (C.localKGraphMap (s := s) hp) (C.testFormGraphEmb (s := s) (p := p)) C.testFormGraphEmb_dense
    (fun ω => (C.localKGraphMap_core hp ω).symm ▸ (C.testFormGraphEmb (s := s) (p := p) (C.localKTest ω)).property)

def localKGraph : C.Edom s p →L[ℂ] C.Edom s p :=
  ((C.localKGraphMap (s := s) hp).comp (C.Edom s p).subtypeL).codRestrict _
      (fun x => C.localKGraph_mem hp x.val x.property)

@[simp] theorem localKGraph_val (x : C.Edom s p) : (C.localKGraph hp x).val =
  (C.KOp (s := s) hp x.val.1,x.val.1-C.EOp hp x.val.1-C.KOp (s := s) hp x.val.2) := rfl

end Bost.Lafforgue.Chart
