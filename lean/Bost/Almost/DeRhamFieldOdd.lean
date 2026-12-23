module

public import Bost.Almost.DeRhamFieldSquare
public import Bost.Almost.DeRhamCorrectedOdd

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

local instance expLeftOdd : ∀ z, Fact (1 ≤ ENNReal.ofReal ((leftJWeight t q hq1 z).2.val)) :=
  fun z => ⟨ENNReal.one_le_ofReal.mpr (hq1 z).le⟩

local instance expMixedOdd : ∀ z, (ENNReal.ofReal (p z)).HolderConjugate
    (ENNReal.ofReal ((leftJWeight t q hq1 z).2.val)) :=
  fun z => inferInstanceAs ((ENNReal.ofReal (p z)).HolderConjugate (ENNReal.ofReal (q z)))

local instance expPairOdd : ∀ z, (ENNReal.ofReal ((leftJRightWeight t p hp1 z).2.val)).HolderConjugate
    (ENNReal.ofReal ((leftJWeight t q hq1 z).2.val)) :=
  fun z => inferInstanceAs ((ENNReal.ofReal (p z)).HolderConjugate (ENNReal.ofReal (q z)))

local notation "D" => C.deRhamFieldCorrectedDifferential t a p q ht ha hp hq hp1 hq1
local notation "J" => C.deRhamFieldCorrectedContraction t a p q ht ha hp hq hp1 hq1 hz
local notation "Γ" => C.deRhamGammaFiberFamily t p q ht hp hq hp1 hq1
local notation "T" => C.deRhamFieldFredholm t a p q ht ha hp hq hp1 hq1 hz
local notation "n" => C.deRhamCorrectionCount t a p q ht ha hp hq hp1 hq1
local notation "hG" z => C.deRhamFieldGraphBound t a p q ht ha hp hq hp1 hq1 z
local notation "hA" z => C.deRhamFieldAmbientBound t a p q ht ha hp hq hp1 hq1 z
local notation "F" => C.deRhamChainField t p q ht hp hq hp1 hq1

theorem odd_perturbation {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (g d j : X →L[ℂ] X) (hd : g*d=-(d*g)) (hj : g*j=-(j*g)) :
    g*(d+j*(d*j)) = -((d+j*(d*j))*g) := by
  have hprod : g*(j*(d*j)) = -(j*(d*j)*g) := by
    calc
      _ = (g*j)*d*j := by noncomm_ring
      _ = -(j*(g*d)*j) := by rw [hj]; noncomm_ring
      _ = j*d*(g*j) := by rw [hd]; noncomm_ring
      _ = _ := by rw [hj]; noncomm_ring
  rw [mul_add,hd,hprod,add_mul,neg_add]

theorem deRhamFieldD_odd (z : Z) :
    composeOperator ((Γ).fiber z) ((D).fiber z) = -composeOperator ((D).fiber z) ((Γ).fiber z) := by
  refine ((Γ).comp D).eq_fiber_of_right ((D).comp Γ).neg z
    (C.deRhamField_left_separates t p q ht hp hq hp1 hq1 z) ?_
  let G₀ : C.Edom (t z) (ENNReal.ofReal (p z)) →L[ℂ] C.Edom (t z) (ENNReal.ofReal (p z)) :=
    C.deRhamRightGrade (s := t z) (p := ENNReal.ofReal (p z))
  have e := C.deRhamFieldCorrectedDifferential_right t a p q ht ha hp hq hp1 hq1 z
  have h := C.deRhamCorrectedD_odd (ENNReal.one_lt_ofReal.mpr (hp1 z)) ENNReal.ofReal_ne_top (a z) n (hG z) (hA z)
  refine (congrArg (fun x => G₀.comp x) e).trans (Eq.trans ?_ (congrArg (fun x => -(x.comp G₀)) e).symm)
  exact ((neg_neg _).symm.trans (congrArg Neg.neg h.symm))

theorem deRhamFieldJ_odd (z : Z) :
    composeOperator ((Γ).fiber z) ((J).fiber z) = -composeOperator ((J).fiber z) ((Γ).fiber z) := by
  refine ((Γ).comp J).eq_fiber_of_right ((J).comp Γ).neg z
    (C.deRhamField_left_separates t p q ht hp hq hp1 hq1 z) ?_
  let G₀ : C.Edom (t z) (ENNReal.ofReal (p z)) →L[ℂ] C.Edom (t z) (ENNReal.ofReal (p z)) :=
    C.deRhamRightGrade (s := t z) (p := ENNReal.ofReal (p z))
  have e := C.deRhamFieldCorrectedContraction_right t a p q ht ha hp hq hp1 hq1 hz z
  have h := C.deRhamCorrectedJ_odd (ENNReal.one_lt_ofReal.mpr (hp1 z)) ENNReal.ofReal_ne_top (a z) n (hG z) (hA z) (hz z)
  refine (congrArg (fun x => G₀.comp x) e).trans (Eq.trans ?_ (congrArg (fun x => -(x.comp G₀)) e).symm)
  exact ((neg_neg _).symm.trans (congrArg Neg.neg h.symm))

theorem deRhamFieldFredholm_odd (z : Z) :
    composeOperator ((Γ).fiber z) ((T).fiber z) = -composeOperator ((T).fiber z) ((Γ).fiber z) := by
  refine ((Γ).comp T).eq_fiber_of_right ((T).comp Γ).neg z
    (C.deRhamField_left_separates t p q ht hp hq hp1 hq1 z) ?_
  let d : C.Edom (t z) (ENNReal.ofReal (p z)) →L[ℂ] C.Edom (t z) (ENNReal.ofReal (p z)) := ((D).fiber z).2
  let j : C.Edom (t z) (ENNReal.ofReal (p z)) →L[ℂ] C.Edom (t z) (ENNReal.ofReal (p z)) := ((J).fiber z).2
  let g : C.Edom (t z) (ENNReal.ofReal (p z)) →L[ℂ] C.Edom (t z) (ENNReal.ofReal (p z)) := ((Γ).fiber z).2
  have hd : g*d=-(d*g) := congrArg Prod.snd (C.deRhamFieldD_odd t a p q ht ha hp hq hp1 hq1 z)
  have hj : g*j=-(j*g) := congrArg Prod.snd (C.deRhamFieldJ_odd t a p q ht ha hp hq hp1 hq1 hz z)
  exact odd_perturbation g d j hd hj

omit [∀ z, Fact (1 ≤ ENNReal.ofReal (q z))] in
theorem deRhamChainGrade_square (z : Z) :
    composeOperator ((Γ).fiber z) ((Γ).fiber z) = operatorId ((F).fiberPair z) := by
  let ρ := leftJRightWeight t p hp1
  let σ := leftJWeight t q hq1
  have h := C.deRhamFiberGrade_square ρ σ (ht.prodMk (hp.subtype_mk fun z => zero_lt_one.trans (hp1 z)))
    (continuous_leftJWeight t q ht hq hq1) (fun _ => rfl) z
  exact Prod.ext h.1 h.2

variable {M : ℝ} (hM : 0 ≤ M) (ht₁ : ∀ z, 0 ≤ t z) (ht₂ : ∀ z, t z ≤ M)

local notation "A" => C.deRhamFieldAction (leftJRightWeight t p hp1) (leftJWeight t q hq1)
  (ht.prodMk (hp.subtype_mk fun z => zero_lt_one.trans (hp1 z))) (continuous_leftJWeight t q ht hq hq1)
  (fun _ => rfl) hM ht₁ ht₂

private theorem deRhamGrade_commutes (s : ℝ) (r : ℝ≥0∞) [Fact (1 ≤ r)] (g : Q) (x : C.wLp s r) :
    C.chartAct s r g (C.weightedFormGrading s r x) = C.weightedFormGrading s r (C.chartAct s r g x) :=
  congrArg Prod.snd (C.hatGrading_act g (0,x))

theorem deRhamChainGrade_translate (g : Q) (z : Z) :
    ((A).fiberGroup (F) z).translate g ((Γ).fiber z) = (Γ).fiber z := by
  let W := (A).fiberGroup (F) z
  have hL (x : (F).L.Fiber z) : W.leftAction.action g (((Γ).fiber z).1 x) =
      ((Γ).fiber z).1 (W.leftAction.action g x) := by
    apply Subtype.ext
    refine Prod.ext (C.deRhamGrade_commutes (-t z) (ENNReal.ofReal (q z)) g x.val.1) ?_
    change C.chartAct (-t z) (ENNReal.ofReal (q z)) g
      (-C.weightedFormGrading (-t z) (ENNReal.ofReal (q z)) x.val.2) =
      -C.weightedFormGrading (-t z) (ENNReal.ofReal (q z))
        (C.chartAct (-t z) (ENNReal.ofReal (q z)) g x.val.2)
    exact (map_neg _ _).trans (congrArg Neg.neg (C.deRhamGrade_commutes (-t z) (ENNReal.ofReal (q z)) g x.val.2))
  have hR (x : (F).R.Fiber z) : W.rightAction.action g (((Γ).fiber z).2 x) =
      ((Γ).fiber z).2 (W.rightAction.action g x) := by
    apply Subtype.ext
    refine Prod.ext (C.deRhamGrade_commutes (t z) (ENNReal.ofReal (p z)) g x.val.1) ?_
    change C.chartAct (t z) (ENNReal.ofReal (p z)) g
      (-C.weightedFormGrading (t z) (ENNReal.ofReal (p z)) x.val.2) =
      -C.weightedFormGrading (t z) (ENNReal.ofReal (p z))
        (C.chartAct (t z) (ENNReal.ofReal (p z)) g x.val.2)
    rw [map_neg,C.deRhamGrade_commutes]
  apply Prod.ext <;> apply ContinuousLinearMap.ext
  · intro x
    rw [W.translate_left,hL,map_inv]
    exact congrArg _ (ContinuousLinearEquiv.apply_symm_apply _ _)
  · intro x
    rw [W.translate_right,hR,map_inv]
    exact congrArg _ (ContinuousLinearEquiv.apply_symm_apply _ _)

end Bost.Lafforgue.Chart
