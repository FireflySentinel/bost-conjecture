module

public import Bost.Almost.DeRhamLeftFieldOperator
public import Bost.Almost.DeRhamLocalDualField
public import Bost.Almost.DeRhamFieldGrade
public import Bost.Almost.DeRhamFieldAction
public import Bost.Almost.FieldCycle
public import Bost.Almost.DeRhamFieldOperatorAlgebra

@[expose] public noncomputable section

open Set Filter Topology MeasureTheory ContinuousLinearMap
open scoped ENNReal
open Bost.Analytic Bost.Analytic.BanachPair Bost.LocallyCompact

namespace Bost.Lafforgue.Chart

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V] (C : Chart V Q)
    {Z : Type} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
    (t a p q : Z → ℝ) (ht : Continuous t) (ha : Continuous a) (hp : Continuous p) (hq : Continuous q)
    (hp1 : ∀ z, 1 < p z) (hq1 : ∀ z, 1 < q z)
    [∀ z, Fact (1 ≤ ENNReal.ofReal (p z))] [∀ z, Fact (1 ≤ ENNReal.ofReal (q z))]
    [∀ z, (ENNReal.ofReal (p z)).HolderConjugate (ENNReal.ofReal (q z))]
    (hz : ∀ z, C.regionA (t z) (a z) (ENNReal.ofReal (p z)))

local notation "P" => fun z => ENNReal.ofReal (p z)
local notation "Q₀" => fun z => ENNReal.ofReal (q z)
local notation "ρ" => leftJRightWeight t p hp1
local notation "hρ" => ht.prodMk (hp.subtype_mk (fun z => zero_lt_one.trans (hp1 z)))
local notation "σ" => leftJWeight t q hq1
local notation "hσ" => continuous_leftJWeight t q ht hq hq1
local notation "hσρ" => fun _ : Z => rfl

theorem graphPairing_module {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] (B : Y →L[ℂ] X →L[ℂ] ℂ) (D : Submodule ℂ (X × X))
    (E : Submodule ℂ (Y × Y)) (T : D →L[ℂ] D) (T' : E →L[ℂ] E) (K : X →L[ℂ] X) (K' : Y →L[ℂ] Y)
    (hT : ∀ x, (T x).val.1 = K x.val.1) (hT' : ∀ y, (T' y).val.1 = K' y.val.1)
    (h : ∀ y x, B (K' y) x = B y (K x)) (y : E) (x : D) :
    graphPairingCLM B D E (T' y) x = graphPairingCLM B D E y (T x) := by
  change B (T' y).val.1 x.val.1 = B y.val.1 (T x).val.1
  rw [hT,hT',h]

local instance expP : ∀ z, Fact (1 ≤ ENNReal.ofReal ((ρ z).2.val)) :=
  fun z => ⟨ENNReal.one_le_ofReal.mpr (hp1 z).le⟩

local instance expQ : ∀ z, Fact (1 ≤ ENNReal.ofReal ((σ z).2.val)) :=
  fun z => ⟨ENNReal.one_le_ofReal.mpr (hq1 z).le⟩

local instance expHolder : ∀ z, (ENNReal.ofReal ((ρ z).2.val)).HolderConjugate (ENNReal.ofReal ((σ z).2.val)) :=
  fun z => inferInstanceAs ((P z).HolderConjugate (Q₀ z))

local instance expMixed : ∀ z, (ENNReal.ofReal (p z)).HolderConjugate (ENNReal.ofReal ((σ z).2.val)) :=
  fun z => inferInstanceAs ((P z).HolderConjugate (Q₀ z))

local notation "F" => C.deRhamFieldPair ρ σ hρ hσ hσρ
local notation "E" => FieldPair.toBanachPair F
local notation "Ef" z => FieldPair.fiberPair F z
local notation "hP" z => ENNReal.one_lt_ofReal.mpr (hp1 z)

abbrev deRhamChainField := F

abbrev deRhamChainJFiber (z : Z) : (Ef z).Operator :=
  (C.thetaLeftContraction (q := Q₀ z) (hz z), C.deRhamThetaJ (a z) (hz z))

def deRhamChainJ : (E).Operator :=
  (C.deRhamLeftJSectionOp t a p q ht ha hp hq hp1 hq1 hz,
    C.deRhamRightJSectionOp ρ a hρ ha hz)

theorem deRhamChainJ_eval :
    (F).Evaluates (C.deRhamChainJ t a p q ht ha hp hq hp1 hq1 hz)
      (C.deRhamChainJFiber t a p q ht hp hq hp1 hq1 hz) :=
  ⟨fun _ _ => rfl, fun _ _ => rfl⟩

omit [CompactSpace Z] [T2Space Z] in
theorem deRhamChainJFiber_module (z : Z) :
    (Ef z).IsModuleOperator (C.deRhamChainJFiber t a p q ht hp hq hp1 hq1 hz z) where
  left_linear := fun c y => (C.deRhamChainJFiber t a p q ht hp hq hp1 hq1 hz z).1.map_smul c y
  right_linear := fun c x => (C.deRhamChainJFiber t a p q ht hp hq hp1 hq1 hz z).2.map_smul c x
  pairing := C.thetaContraction_pair (hz z)

abbrev deRhamChainKFiber (z : Z) : (Ef z).Operator :=
  (C.localKDualGraph (q := Q₀ z) (hP z) ENNReal.ofReal_ne_top,
    C.localKGraph (s := t z) (p := P z) ENNReal.ofReal_ne_top)

abbrev deRhamChainWFiber (z : Z) : (Ef z).Operator :=
  (C.wedgeDualGraph (q := Q₀ z) (hP z) ENNReal.ofReal_ne_top,
    C.rhoWedgeGraph (t := t z) (p := P z))

omit [CompactSpace Z] [T2Space Z] in
theorem deRhamChainKFiber_module (z : Z) :
    (Ef z).IsModuleOperator (C.deRhamChainKFiber t p q ht hp hq hp1 hq1 z) where
  left_linear := fun c y => (C.deRhamChainKFiber t p q ht hp hq hp1 hq1 z).1.map_smul c y
  right_linear := fun c x => (C.deRhamChainKFiber t p q ht hp hq hp1 hq1 z).2.map_smul c x
  pairing := graphPairing_module (C.formBilinear (s := t z) (p := P z) (q := Q₀ z)) (C.Edom (t z) (P z))
    (C.EdomDual (s := t z) (p := P z) (q := Q₀ z))
    (C.localKGraph (s := t z) (p := P z) ENNReal.ofReal_ne_top)
    (C.localKDualGraph (s := t z) (p := P z) (q := Q₀ z) (hP z) ENNReal.ofReal_ne_top)
    (C.KOp (s := t z) (p := P z) ENNReal.ofReal_ne_top)
    (C.formTranspose (q := Q₀ z) (hP z) ENNReal.ofReal_ne_top (C.KOp (s := t z) (p := P z) ENNReal.ofReal_ne_top))
    (fun x => congrArg Prod.fst (C.localKGraph_val ENNReal.ofReal_ne_top x))
    (fun y => congrArg Prod.fst (C.localKDualGraph_val (hP z) ENNReal.ofReal_ne_top y))
    (C.formTranspose_pair (hP z) ENNReal.ofReal_ne_top (C.KOp (s := t z) (p := P z) ENNReal.ofReal_ne_top))

omit [CompactSpace Z] [T2Space Z] in
theorem deRhamChainWFiber_module (z : Z) :
    (Ef z).IsModuleOperator (C.deRhamChainWFiber t p q ht hp hq hp1 hq1 z) where
  left_linear := fun c y => (C.deRhamChainWFiber t p q ht hp hq hp1 hq1 z).1.map_smul c y
  right_linear := fun c x => (C.deRhamChainWFiber t p q ht hp hq hp1 hq1 z).2.map_smul c x
  pairing := graphPairing_module (C.formBilinear (s := t z) (p := P z) (q := Q₀ z)) (C.Edom (t z) (P z))
    (C.EdomDual (s := t z) (p := P z) (q := Q₀ z))
    (C.rhoWedgeGraph (t := t z) (p := P z))
    (C.wedgeDualGraph (s := t z) (p := P z) (q := Q₀ z) (hP z) ENNReal.ofReal_ne_top)
    (C.rhoWedgeOp (t z) (P z))
    (C.formTranspose (q := Q₀ z) (hP z) ENNReal.ofReal_ne_top (C.rhoWedgeOp (t z) (P z)))
    (fun x => congrArg Prod.fst (C.rhoWedgeGraph_val x))
    (fun y => congrArg Prod.fst (C.wedgeDualGraph_val (hP z) ENNReal.ofReal_ne_top y))
    (C.formTranspose_pair (hP z) ENNReal.ofReal_ne_top (C.rhoWedgeOp (t z) (P z)))

def deRhamChainK : (E).Operator := by
  let h := C.localKDualGraph_uniform t p q ht hp1
  exact (((F).L).fieldOp (fun z => (C.deRhamChainKFiber t p q ht hp hq hp1 hq1 z).1)
    h.choose h.choose_spec.1 h.choose_spec.2
    (C.localKDualGraph_core_approx t p q ht hq hp1 hq1),
    C.deRhamLocalKRightSectionOp ρ hρ)

def deRhamChainW : (E).Operator :=
  (((F).L).fieldOp (fun z => (C.deRhamChainWFiber t p q ht hp hq hp1 hq1 z).1)
    (C.rhoWedgeBound*(1+C.rhoWedgeBound))
    (mul_nonneg C.rhoWedgeBound_nonneg (by have := C.rhoWedgeBound_nonneg; positivity))
    (C.localWedgeDualGraph_uniform t p q hp1)
    (C.localWedgeDualGraph_core_approx t p q ht hq hp1 hq1),
    C.deRhamWedgeRightSectionOp ρ hρ hp1)

theorem deRhamChainK_eval :
    (F).Evaluates (C.deRhamChainK t p q ht hp hq hp1 hq1)
      (C.deRhamChainKFiber t p q ht hp hq hp1 hq1) :=
  ⟨fun _ _ => rfl, fun _ _ => rfl⟩

theorem deRhamChainW_eval :
    (F).Evaluates (C.deRhamChainW t p q ht hp hq hp1 hq1)
      (C.deRhamChainWFiber t p q ht hp hq hp1 hq1) :=
  ⟨fun _ _ => rfl, fun _ _ => rfl⟩

abbrev deRhamChainDFiber := C.deRhamFiberDifferential ρ σ hρ hσ hσρ

abbrev deRhamChainD := C.deRhamFieldDifferential ρ σ hρ hσ hσρ

omit [∀ z, Fact (1 ≤ ENNReal.ofReal (q z))] in
theorem deRhamChainD_eval :
    (F).Evaluates (C.deRhamChainD t p q ht hp hq hp1 hq1)
      (C.deRhamChainDFiber t p q ht hp hq hp1 hq1) :=
  ⟨fun _ _ => rfl, fun _ _ => rfl⟩

omit [CompactSpace Z] [T2Space Z] [∀ z, Fact (1 ≤ ENNReal.ofReal (q z))] in
theorem deRhamChainDFiber_module (z : Z) :
    (Ef z).IsModuleOperator (C.deRhamChainDFiber t p q ht hp hq hp1 hq1 z) where
  left_linear := fun c y => (C.deRhamChainDFiber t p q ht hp hq hp1 hq1 z).1.map_smul c y
  right_linear := fun c x => (C.deRhamChainDFiber t p q ht hp hq hp1 hq1 z).2.map_smul c x
  pairing y x := y.property x.val x.property

def deRhamJFiberFamily : (F).OperatorFamily :=
  ⟨C.deRhamChainJ t a p q ht ha hp hq hp1 hq1 hz,
    C.deRhamChainJFiber t a p q ht hp hq hp1 hq1 hz,
    C.deRhamChainJ_eval t a p q ht ha hp hq hp1 hq1 hz,
    C.deRhamChainJFiber_module t a p q ht hp hq hp1 hq1 hz⟩

def deRhamKFiberFamily : (F).OperatorFamily :=
  ⟨C.deRhamChainK t p q ht hp hq hp1 hq1,
    C.deRhamChainKFiber t p q ht hp hq hp1 hq1,
    C.deRhamChainK_eval t p q ht hp hq hp1 hq1,
    C.deRhamChainKFiber_module t p q ht hp hq hp1 hq1⟩

def deRhamWFiberFamily : (F).OperatorFamily :=
  ⟨C.deRhamChainW t p q ht hp hq hp1 hq1,
    C.deRhamChainWFiber t p q ht hp hq hp1 hq1,
    C.deRhamChainW_eval t p q ht hp hq hp1 hq1,
    C.deRhamChainWFiber_module t p q ht hp hq hp1 hq1⟩

def deRhamDFiberFamily : (F).OperatorFamily :=
  ⟨C.deRhamChainD t p q ht hp hq hp1 hq1,
    C.deRhamChainDFiber t p q ht hp hq hp1 hq1,
    C.deRhamChainD_eval t p q ht hp hq hp1 hq1,
    C.deRhamChainDFiber_module t p q ht hp hq hp1 hq1⟩

def deRhamGammaFiberFamily : (F).OperatorFamily :=
  ⟨C.deRhamFieldGrade ρ σ hρ hσ hσρ,
    C.deRhamFiberGrade ρ σ hρ hσ hσρ,
    ⟨fun _ _ => rfl,fun _ _ => rfl⟩,
    C.deRhamFiberGrade_module ρ σ hρ hσ hσρ⟩

end Bost.Lafforgue.Chart
