module
public import Bost.Almost.DeRhamLocalDualMoments
public import Bost.Almost.DeRhamLocalDualGraph
public import Bost.Almost.DeRhamLeftFieldOperator
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal
namespace Bost.Lafforgue.Chart

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V] (C : Chart V Q)
    {Z : Type*} [TopologicalSpace Z] (t p q : Z → ℝ) (ht : Continuous t) (hq : Continuous q)
    (hp1 : ∀ z, 1 < p z) (hq1 : ∀ z, 1 < q z)
    [∀ z, Fact (1 ≤ ENNReal.ofReal (p z))] [∀ z, Fact (1 ≤ ENNReal.ofReal (q z))]
    [∀ z, (ENNReal.ofReal (p z)).HolderConjugate (ENNReal.ofReal (q z))]

local notation "P" => fun z => ENNReal.ofReal (p z)
local notation "Q₀" => fun z => ENNReal.ofReal (q z)
local notation "σ" => leftJWeight t q hq1
local notation "hσ" => continuous_leftJWeight t q ht hq hq1
local notation "hQ" => fun z => le_of_lt (hq1 z)
local notation "hP" => fun z => ENNReal.one_lt_ofReal.mpr (hp1 z)
local notation "K" => fun z => C.localKTransposeRaw (s := t z) (p := P z) (q := Q₀ z) (hP z) ENNReal.ofReal_ne_top
local notation "E" => fun z => C.localETransposeRaw (s := t z) (p := P z) (q := Q₀ z) (hP z) ENNReal.ofReal_ne_top

omit [∀ z, Fact (1 ≤ ENNReal.ofReal (q z))] in
theorem constRawSection_diff {f : Z → V → Lam V} (h : ∀ z w, f z=f w) (z₀ : Z) :
    Tendsto (fun z => C.testWeightedNorm (f z-f z₀) (σ z)) (𝓝 z₀) (𝓝 0) := by
  have he : (fun z => C.testWeightedNorm (f z-f z₀) (σ z))=fun _ : Z => (0:ℝ) := by
    funext z
    rw [h z z₀,sub_self]
    simp only [testWeightedNorm,Pi.zero_apply,smul_zero]
    exact congrArg ENNReal.toReal eLpNorm_zero
  rw [he]
  exact tendsto_const_nhds

def localKRawSection (y : testFormSubmodule (V := V)) : C.WeightedRawSection σ where
  raw z := K z y
  frozen z := C.openWeightedMem_of_all_exponents (K z y) (σ z) (hq1 z)
    (C.localKTransposeRaw_mem (s := t z) (p := P z) (q := Q₀ z) (hP z) ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top y)
  diff z₀ := C.constRawSection_diff t q hq1 (fun z z' =>
    congrArg (fun f : C.Amb => (f : V → Lam V))
      (C.localKTranspose_test_independent (s := t z) (t := t z') (p := P z) (q := Q₀ z) (r := P z') (v := Q₀ z')
        (hP z) ENNReal.ofReal_ne_top (hP z') ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top y)) z₀

def localERawSection (y : testFormSubmodule (V := V)) : C.WeightedRawSection σ where
  raw z := E z y
  frozen z := C.openWeightedMem_of_all_exponents (E z y) (σ z) (hq1 z)
    (C.localETransposeRaw_mem (s := t z) (p := P z) (q := Q₀ z) (hP z) ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top y)
  diff z₀ := C.constRawSection_diff t q hq1 (fun z z' =>
    congrArg (fun f : C.Amb => (f : V → Lam V))
      (C.localETranspose_test_independent (s := t z) (t := t z') (p := P z) (q := Q₀ z) (r := P z') (v := Q₀ z')
        (hP z) ENNReal.ofReal_ne_top (hP z') ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top y)) z₀

def localKRawSecond (y : C.testDualCore) : C.WeightedRawSection σ :=
  ((C.rawTestConstant t q hq1 y.val.1).sub (C.localERawSection t p q hp1 hq1 y.val.1) hσ hQ).sub
    (C.localKRawSection t p q hp1 hq1 y.val.2) hσ hQ

set_option backward.isDefEq.respectTransparency false in
def localWedgeRawFirst (y : testFormSubmodule (V := V)) : C.WeightedRawSection σ :=
  (C.rawTestConstant t q hq1 y).pointMap C.rhoWedgeAdjointField C.rhoWedgeAdjointField_smooth.continuous
    C.rhoWedgeAdjointBound_nonneg C.rhoWedgeAdjointField_bound hσ

set_option backward.isDefEq.respectTransparency false in
def localWedgeRawSecond (y : C.testDualCore) : C.WeightedRawSection σ :=
  (((C.rawTestConstant t q hq1 y.val.2).add (C.localWedgeRawFirst t q ht hq hq1 y.val.1) hσ hQ).pointMap
    C.rhoWedgeAdjointField C.rhoWedgeAdjointField_smooth.continuous C.rhoWedgeAdjointBound_nonneg C.rhoWedgeAdjointField_bound hσ).neg

end Bost.Lafforgue.Chart
