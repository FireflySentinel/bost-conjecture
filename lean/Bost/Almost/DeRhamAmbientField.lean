module
public import Bost.Almost.DeRhamLocalDualField
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory ContinuousLinearMap
open scoped ENNReal
namespace Bost.Lafforgue.Chart

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V] (C : Chart V Q)
    {Z : Type*} [TopologicalSpace Z] (ρ : Z → ℝ × Ioi (0:ℝ)) (hρ : Continuous ρ)
    [∀ z, Fact (1 ≤ ENNReal.ofReal (ρ z).2.val)]

def deRhamAmbientField : BanachField Z where
  Fiber z := C.wLp (ρ z).1 (ENNReal.ofReal (ρ z).2.val)
  complete z := inferInstance
  Core := testFormSubmodule (V := V)
  emb z := C.testFormAmbientEmb (ρ z).1 (ENNReal.ofReal (ρ z).2.val)
  continuous_norm y := by
    have h := (C.continuous_testWeightedNorm (C.pt_isTest_continuous y.val y.property)
      (C.pt_isTest_hasCompactSupport y.val y.property)).comp hρ
    exact h.congr (fun z => (C.testFormWeighted_norm y).symm)

theorem deRhamAmbientField_dense (z : Z) : DenseRange ((C.deRhamAmbientField ρ hρ).emb z) := by
  intro x
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨u,hu,h⟩ := Metric.mem_closure_iff.mp (C.dense_test (s := (ρ z).1) (p := ENNReal.ofReal (ρ z).2.val)
    ENNReal.ofReal_ne_top x) ε hε
  obtain ⟨ω,hω,hEq⟩ := hu
  let y : testFormSubmodule (V := V) := ⟨ω,hω⟩
  have he : (C.deRhamAmbientField ρ hρ).emb z y = u := Subtype.ext hEq.symm
  exact ⟨u,⟨y,he⟩,h⟩

local notation "F" => C.deRhamAmbientField ρ hρ

variable (hp1 : ∀ z, 1 ≤ (ρ z).2.val)

def ambientRawTest (y : testFormSubmodule (V := V)) : C.WeightedRawSection ρ :=
  WeightedRawSection.const (C.frmT y.val)
    (fun _ => ⟨univ,isOpen_univ,mem_univ _,fun w _ _ => C.pt_test_memLp y.val y.property (w.1/w.2) (ENNReal.ofReal w.2)⟩)

theorem ambientField_raw_core_continuous (T : ∀ z, (F).Fiber z →L[ℂ] (F).Fiber z)
    (A : testFormSubmodule (V := V) → C.WeightedRawSection ρ)
    (hA : ∀ y z, ((T z ((F).emb z y) : C.Amb) : V → Lam V) =ᵐ[C.vol] (A y).raw z)
    (y d : testFormSubmodule (V := V)) (z₀ : Z) :
    Tendsto (fun z => ‖T z ((F).emb z y)-(F).emb z d‖) (𝓝 z₀)
      (𝓝 ‖T z₀ ((F).emb z₀ y)-(F).emb z₀ d‖) := by
  let U := (A y).sub (C.ambientRawTest ρ d) hρ hp1
  have he (z : Z) : ‖T z ((F).emb z y)-(F).emb z d‖ = C.testWeightedNorm (U.raw z) (ρ z) := by
    have hd := C.pt_coe_ambOf (C.pt_isTest_continuous d.val d.property).aestronglyMeasurable
    exact (C.weightedRaw_norm (C.weightedRaw_sub_ae (hA y z) hd)).trans
      (congrArg (fun f => C.testWeightedNorm f (ρ z)) (C.raw_sub_eq_aux (A y) (C.ambientRawTest ρ d) hρ hp1 z).symm)
  exact (he z₀).symm ▸ (U.norm_tendsto hρ hp1 z₀).congr' (Eventually.of_forall fun z => (he z).symm)

theorem ambientField_raw_core_approx (T : ∀ z, (F).Fiber z →L[ℂ] (F).Fiber z)
    (A : testFormSubmodule (V := V) → C.WeightedRawSection ρ)
    (hA : ∀ y z, ((T z ((F).emb z y) : C.Amb) : V → Lam V) =ᵐ[C.vol] (A y).raw z)
    (y : testFormSubmodule (V := V)) (z₀ : Z) (ε : ℝ) (hε : 0 < ε) :
    ∃ d : testFormSubmodule (V := V), ∀ᶠ z in 𝓝 z₀, ‖T z ((F).emb z y)-(F).emb z d‖ < ε :=
  rightField_core_approx_aux (F) T (C.deRhamAmbientField_dense ρ hρ)
    (C.ambientField_raw_core_continuous ρ hρ hp1 T A hA) y z₀ ε hε

variable [CompactSpace Z] [T2Space Z]

def ambientField_raw_op (T : ∀ z, (F).Fiber z →L[ℂ] (F).Fiber z)
    (A : testFormSubmodule (V := V) → C.WeightedRawSection ρ)
    (hA : ∀ y z, ((T z ((F).emb z y) : C.Amb) : V → Lam V) =ᵐ[C.vol] (A y).raw z)
    (M : ℝ) (hM : 0 ≤ M) (hT : ∀ z, ‖T z‖ ≤ M) : (F).sections →L[ℂ] (F).sections :=
  (F).fieldOp T M hM hT (C.ambientField_raw_core_approx ρ hρ hp1 T A hA)

end Bost.Lafforgue.Chart
