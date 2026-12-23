module

public import Bost.Almost.DeRhamFieldCorrectedBase

@[expose] public noncomputable section

open Set Filter Topology MeasureTheory ContinuousLinearMap MulOpposite
open scoped ENNReal
open Bost.Analytic Bost.Analytic.BanachPair Bost.LocallyCompact

namespace Bost.Lafforgue.Chart

set_option backward.isDefEq.respectTransparency false

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V] (C : Chart V Q)
    {Z : Type} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
    (t a p q : Z → ℝ) (ht : Continuous t) (ha : Continuous a) (hp : Continuous p) (hq : Continuous q)
    (hp1 : ∀ z, 1 < p z) (hq1 : ∀ z, 1 < q z)
    [∀ z, Fact (1 ≤ ENNReal.ofReal (p z))] [∀ z, Fact (1 ≤ ENNReal.ofReal (q z))]
    [∀ z, (ENNReal.ofReal (p z)).HolderConjugate (ENNReal.ofReal (q z))]
    (hz : ∀ z, C.regionA (t z) (a z) (ENNReal.ofReal (p z)))

theorem familyComp_right {Z : Type} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z] {P : FieldPair Z}
    (A B : P.OperatorFamily) (z : Z) : ((A.comp B).fiber z).2 = (A.fiber z).2*(B.fiber z).2 := rfl

theorem familyAdd_coeff_right {Z : Type} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z] {P : FieldPair Z}
    (A B : P.OperatorFamily) (c : C(Z,ℂ)) (z : Z) :
    ((A.add ((FieldPair.OperatorFamily.coeff c).comp B)).fiber z).2 = (A.fiber z).2+c z • (B.fiber z).2 := by
  change (A.fiber z).2+(c z • (1 : (P.fiberPair z).Right →L[ℂ] (P.fiberPair z).Right))*(B.fiber z).2 = _
  rw [smul_mul_assoc,one_mul]

theorem familyPow_right {Z : Type} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z] {P : FieldPair Z}
    (A : P.OperatorFamily) (m : ℕ) (z : Z) : ((A.pow m).fiber z).2 = (A.fiber z).2^m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ',← ih]
    rfl

theorem orderedStepUnits_const {R : Type*} [Ring R] (T : Rˣ) (m : ℕ) :
    orderedStepUnits (fun _ => T) m = T^m := by
  induction m with
  | zero =>
    rw [pow_zero]
    rfl
  | succ m ih => rw [orderedStepUnits,ih,pow_succ']

theorem familyOnePlus_right {Z : Type} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z] {P : FieldPair Z}
    (A : P.OperatorFamily) {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1) (hA : ∀ z, ‖A.fiber z‖ ≤ r) (z : Z)
    (T : ((P.fiberPair z).Right →L[ℂ] (P.fiberPair z).Right)ˣ)
    (hT : ((FieldPair.OperatorFamily.id.add A).fiber z).2 = T.val) :
    ((A.onePlusUnit hr0 hr hA).fiber z).2 = T⁻¹.val := by
  have h : ((A.onePlusUnit hr0 hr hA).fiber z).2*((FieldPair.OperatorFamily.id.add A).fiber z).2 = 1 :=
    congrArg Prod.snd (A.onePlusUnit_fiber_right hr0 hr hA z)
  rw [hT] at h
  calc
    _ = ((A.onePlusUnit hr0 hr hA).fiber z).2*(T.val*T⁻¹.val) := by rw [T.mul_inv,mul_one]
    _ = _ := by rw [← mul_assoc,h,one_mul]

theorem familyOnePlusPow_right {Z : Type} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z] {P : FieldPair Z}
    (A : P.OperatorFamily) {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1) (hA : ∀ z, ‖A.fiber z‖ ≤ r) (z : Z)
    (T : ((P.fiberPair z).Right →L[ℂ] (P.fiberPair z).Right)ˣ)
    (hT : ((FieldPair.OperatorFamily.id.add A).fiber z).2 = T.val) (m : ℕ) :
    (((A.onePlusUnit hr0 hr hA).pow m).fiber z).2 = (orderedStepUnits (fun _ => T) m)⁻¹.val := by
  rw [familyPow_right,familyOnePlus_right A hr0 hr hA z T hT,orderedStepUnits_const,← inv_pow,
    Units.val_pow_eq_pow_val]

local notation "F" => C.deRhamChainField t p q ht hp hq hp1 hq1
local notation "d" => C.deRhamDFiberFamily t p q ht hp hq hp1 hq1
local notation "K" => C.deRhamKFiberFamily t p q ht hp hq hp1 hq1
local notation "W" => C.deRhamWFiberFamily t p q ht hp hq hp1 hq1
local notation "J" => C.deRhamJFiberFamily t a p q ht ha hp hq hp1 hq1 hz

local notation "n" => C.deRhamCorrectionCount t a p q ht ha hp hq hp1 hq1
local notation "r" => C.deRhamCorrectionBound t a p q ht ha hp hq hp1 hq1
local notation "H" => Exists.choose_spec (And.right (Exists.choose_spec (C.deRhamChainStep_uniform t a p q ht ha hp hq hp1 hq1)))
local notation "A" => C.deRhamChainStep t a p q ht ha hp hq hp1 hq1 n

local notation "Endo" z => C.Edom (t z) (ENNReal.ofReal (p z)) →L[ℂ] C.Edom (t z) (ENNReal.ofReal (p z))
local notation "hG" z => C.deRhamFieldGraphBound t a p q ht ha hp hq hp1 hq1 z
local notation "U" => C.deRhamFieldCorrection t a p q ht ha hp hq hp1 hq1
local notation "Uinv" => C.deRhamFieldCorrectionInv t a p q ht ha hp hq hp1 hq1
local notation "D" => C.deRhamFieldCorrectedDifferential t a p q ht ha hp hq hp1 hq1
local notation "j" => C.deRhamFieldCorrectedContraction t a p q ht ha hp hq hp1 hq1 hz
local notation "S" z => C.deRhamCorrectionGraph (t := t z) (p := ENNReal.ofReal (p z))
  ENNReal.ofReal_ne_top (a z) n (hG z)

theorem deRhamFieldThetaDifferential_right (z : Z) :
    (((C.deRhamFieldThetaDifferential t a p q ht ha hp hq hp1 hq1).fiber z).2 : Endo z) =
      C.thetaGraphDifferential (t := t z) (p := ENNReal.ofReal (p z)) (a z) := by
  have hc : realPathCoeff a ha 1 z = (a z : ℂ) := by
    change ((a z/(1:ℕ):ℝ):ℂ) = _
    rw [Nat.cast_one,div_one]
  unfold deRhamFieldThetaDifferential
  rw [familyAdd_coeff_right,hc,
    C.thetaGraphDifferential_formula (ENNReal.one_lt_ofReal.mpr (hp1 z)) ENNReal.ofReal_ne_top]
  rfl

private theorem deRhamFieldGraphStep_right (z : Z) :
    (((FieldPair.OperatorFamily.id.add A).fiber z).2 : Endo z) =
      (C.deRhamCorrectionGraphStep (t := t z) (p := ENNReal.ofReal (p z))
        ENNReal.ofReal_ne_top (a z/n) (hG z)).val := by
  refine (familyAdd_coeff_right FieldPair.OperatorFamily.id ((W).comp K) (realPathCoeff a ha n) z).trans ?_
  refine Eq.trans ?_ (differentialStepUnit_val _ _ (hG z)).symm
  exact congrArg (1+·) (smul_mul_assoc _ _ _).symm

theorem deRhamFieldCorrection_right (z : Z) : (((U).fiber z).2 : Endo z) = (S z).val := by
  have hM := C.deRhamFieldGraphStep_right t a p q ht ha hp hq hp1 hq1 z
  refine (familyPow_right (FieldPair.OperatorFamily.id.add A) n z).trans ((congrArg (fun u => u^n) hM).trans ?_)
  exact (Units.val_pow_eq_pow_val _ n).symm.trans (congrArg Units.val (orderedStepUnits_const _ n).symm)

theorem deRhamFieldCorrectionInv_right (z : Z) : (((Uinv).fiber z).2 : Endo z) = (S z)⁻¹.val :=
  familyOnePlusPow_right (A) H.1 H.2.1 H.2.2.1 z
    (C.deRhamCorrectionGraphStep (t := t z) (p := ENNReal.ofReal (p z)) ENNReal.ofReal_ne_top (a z/n) (hG z))
    (C.deRhamFieldGraphStep_right t a p q ht ha hp hq hp1 hq1 z) n

theorem deRhamFieldCorrectedDifferential_right (z : Z) :
    (((D).fiber z).2 : Endo z) = C.deRhamCorrectedD ENNReal.ofReal_ne_top (a z) n (hG z) := by
  refine (familyComp_right _ _ z).trans ((congrArg₂ (fun u v => u*v)
    (C.deRhamFieldCorrectionInv_right t a p q ht ha hp hq hp1 hq1 z)
    ((familyComp_right _ _ z).trans (congrArg₂ (fun u v => u*v)
      (C.deRhamFieldThetaDifferential_right t a p q ht ha hp hq hp1 hq1 z)
      (C.deRhamFieldCorrection_right t a p q ht ha hp hq hp1 hq1 z)))).trans ?_)
  exact (mul_assoc _ _ _).symm

theorem deRhamFieldCorrectedContraction_right (z : Z) :
    (((j).fiber z).2 : Endo z) = C.deRhamCorrectedJ ENNReal.ofReal_ne_top (a z) n (hG z) (hz z) := by
  have hJ : (((J).fiber z).2 : Endo z) = C.deRhamThetaJ (a z) (hz z) := rfl
  refine (familyComp_right _ _ z).trans ((congrArg₂ (fun u v => u*v)
    (C.deRhamFieldCorrectionInv_right t a p q ht ha hp hq hp1 hq1 z)
    ((familyComp_right _ _ z).trans (congrArg₂ (fun u v => u*v) hJ
      (C.deRhamFieldCorrection_right t a p q ht ha hp hq hp1 hq1 z)))).trans ?_)
  exact (mul_assoc _ _ _).symm

end Bost.Lafforgue.Chart
