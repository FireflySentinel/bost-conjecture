module

public import Bost.Almost.DeRhamCorrectedContraction
public import Bost.Almost.DeRhamCorrectedTFinal
public import Bost.Almost.DeRhamCorrectionContinuity
public import Bost.Almost.DeRhamFieldAction

@[expose] public noncomputable section

open Set Filter Topology MeasureTheory ContinuousLinearMap
open scoped ENNReal
open Bost.Analytic Bost.Analytic.BanachPair

namespace Bost.Lafforgue.Chart

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V] (C : Chart V Q)
    {t : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp₁ : 1 < p) (hp : p ≠ ∞)
    (a : ℝ) (n : ℕ)
    (hG : ‖((a/n:ℝ):ℂ) • C.rhoWedgeGraph (t := t) (p := p)*C.localKGraph (s := t) hp‖ < 1)
    (hA : ‖((a/n:ℝ):ℂ) • C.rhoWedgeOp t p*C.KOp (s := t) hp‖ < 1)

local notation "Y" => C.wLp t p
local notation "X" => C.Edom t p
local notation "D" => C.deRhamCorrectedD hp a n hG
local notation "B" => C.deRhamCorrectedT hp a n hA
local notation "φ" => C.chartConjugation (s := t) (p := p)

def deRhamDifferentialGroupFirst (g : Q) : Y →L[ℂ] Y :=
  φ g B-B

def deRhamDifferentialGroupSecond (g : Q) : Y →L[ℂ] Y :=
  B*B-(φ g B)*(φ g B)

include hp₁ in
theorem deRhamDifferentialGroupFirst_compact (g : Q) :
    IsCompactOperator (C.deRhamDifferentialGroupFirst hp a n hA g) :=
  C.correctedT_groupCompact hp₁ hp a n hA g

include hp₁ in
theorem deRhamDifferentialGroupSecond_compact (g : Q) :
    IsCompactOperator (C.deRhamDifferentialGroupSecond hp a n hA g) := by
  have h := C.deRhamDifferentialGroupFirst_compact hp₁ hp a n hA g
  have e : C.deRhamDifferentialGroupSecond hp a n hA g = -((φ g B)*(φ g B)-B*B) := (neg_sub _ _).symm
  rw [e]
  exact (compact_difference_mul h h).neg

variable (ht : 0 ≤ t) (hn : n ≠ 0)

local notation "U" => Analytic.WeightedAction.action (C.deRhamRightActionAt ht hp)

theorem chartConjugation_intertwine (g : Q) (T : Y →L[ℂ] Y) (x : Y) :
    C.chartAct t p g (T x) = (φ g T) (C.chartAct t p g x) := by
  have h := (C.chartActEquiv t p g).symm_apply_apply x
  change C.chartAct t p g (T x)=C.chartAct t p g (T (C.chartAct t p g⁻¹ (C.chartAct t p g x)))
  exact (congrArg (fun u => C.chartAct t p g (T u)) h).symm

theorem deRhamDifferentialGroup_translate_first (g : Q) (x y : X)
    (hy : (y.val : Y × Y) = (C.chartAct t p g⁻¹ x.val.1,C.chartAct t p g⁻¹ x.val.2)) :
    C.chartAct t p g (y.val.2+B y.val.1) = x.val.2+(φ g B) x.val.1 := by
  have h₁ : C.chartAct t p g y.val.1 = x.val.1 :=
    (congrArg (fun w : Y × Y => C.chartAct t p g w.1) hy).trans ((C.chartActEquiv t p g).apply_symm_apply x.val.1)
  have h₂ : C.chartAct t p g y.val.2 = x.val.2 :=
    (congrArg (fun w : Y × Y => C.chartAct t p g w.2) hy).trans ((C.chartActEquiv t p g).apply_symm_apply x.val.2)
  refine ((C.chartAct t p g).map_add _ _).trans ?_
  refine congrArg₂ (fun v w => v+w) h₂ ?_
  refine (C.chartConjugation_intertwine g B y.val.1).trans ?_
  refine congrArg _ ?_
  exact h₁

theorem deRhamDifferentialGroup_translate_second (g : Q) (x y : X)
    (hy : (y.val : Y × Y) = (C.chartAct t p g⁻¹ x.val.1,C.chartAct t p g⁻¹ x.val.2)) :
    C.chartAct t p g (-B (y.val.2+B y.val.1)) = -(φ g B) (x.val.2+(φ g B) x.val.1) := by
  refine ((C.chartAct t p g).map_neg _).trans (congrArg Neg.neg ?_)
  refine (C.chartConjugation_intertwine g B (y.val.2+B y.val.1)).trans ?_
  refine congrArg _ ?_
  exact C.deRhamDifferentialGroup_translate_first hp a n hA g x y hy

theorem deRhamDifferentialGroup_translate_of_value (g : Q) (x y z : X)
    (hy : (y.val : Y × Y) = (C.chartAct t p g⁻¹ x.val.1,C.chartAct t p g⁻¹ x.val.2))
    (hz : (z.val : Y × Y) = (y.val.2+B y.val.1,-B (y.val.2+B y.val.1))) :
    ((U g z).val : Y × Y) = (x.val.2+(φ g B) x.val.1,-(φ g B) (x.val.2+(φ g B) x.val.1)) := by
  have hu : ((U g z).val : Y × Y) = (C.chartAct t p g z.val.1,C.chartAct t p g z.val.2) := rfl
  refine hu.trans (Prod.ext ?_ ?_)
  · exact (congrArg (fun w : Y × Y => C.chartAct t p g w.1) hz).trans
      (C.deRhamDifferentialGroup_translate_first hp a n hA g x y hy)
  · exact (congrArg (fun w : Y × Y => C.chartAct t p g w.2) hz).trans
      (C.deRhamDifferentialGroup_translate_second hp a n hA g x y hy)


include hp₁ hn in
theorem deRhamDifferentialGroup_value (y : X) :
    ((D y).val : Y × Y) = (y.val.2+B y.val.1,-B (y.val.2+B y.val.1)) :=
  C.deRhamCorrectedD_val hp a n hG hA hp₁ hn y


end Bost.Lafforgue.Chart
