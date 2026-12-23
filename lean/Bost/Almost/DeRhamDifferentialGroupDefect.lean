module

public import Bost.Almost.DeRhamDifferentialGroupBase

@[expose] public noncomputable section

open Set Filter Topology MeasureTheory ContinuousLinearMap
open scoped ENNReal
open Bost.Analytic Bost.Analytic.BanachPair

namespace Bost.Lafforgue.Chart

theorem correctedPair_difference {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (B Bc F S : Y →L[ℂ] Y) (hF : F = Bc-B) (hS : S = B*B-Bc*Bc) (x y : Y) :
    (y+Bc x,-Bc (y+Bc x))-(y+B x,-B (y+B x)) = (F x,S x-F y) := by
  subst hF hS
  refine Prod.ext ?_ ?_
  · change y+Bc x-(y+B x) = Bc x-B x
    abel
  · change -Bc (y+Bc x)- -B (y+B x) = (B (B x)-Bc (Bc x))-(Bc y-B y)
    rw [map_add,map_add]
    abel

theorem deRhamDifferentialGroup_translate {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V] (C : Chart V Q)
    {t : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp₁ : 1 < p) (hp : p ≠ ∞) (a : ℝ) (n : ℕ)
    (hG : ‖((a/n:ℝ):ℂ) • C.rhoWedgeGraph (t := t) (p := p)*C.localKGraph (s := t) hp‖ < 1)
    (hA : ‖((a/n:ℝ):ℂ) • C.rhoWedgeOp t p*C.KOp (s := t) hp‖ < 1)
    (ht : 0 ≤ t) (hn : n ≠ 0)
    (g : Q) (x y : C.Edom t p)
    (hy : (y.val : (C.wLp t p) × (C.wLp t p)) = (C.chartAct t p g⁻¹ x.val.1,C.chartAct t p g⁻¹ x.val.2)) :
    (((C.deRhamRightActionAt ht hp).action g ((C.deRhamCorrectedD hp a n hG) y)).val : (C.wLp t p) × (C.wLp t p)) = (x.val.2+(C.chartConjugation (s := t) (p := p) g (C.deRhamCorrectedT hp a n hA)) x.val.1,-(C.chartConjugation (s := t) (p := p) g (C.deRhamCorrectedT hp a n hA)) (x.val.2+(C.chartConjugation (s := t) (p := p) g (C.deRhamCorrectedT hp a n hA)) x.val.1)) :=
  C.deRhamDifferentialGroup_translate_of_value hp a n hA ht g x y (C.deRhamCorrectedD hp a n hG y) hy
    (C.deRhamDifferentialGroup_value hp₁ hp a n hG hA hn y)

theorem deRhamDifferentialGroup_matrix {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V] (C : Chart V Q)
    {t : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp₁ : 1 < p) (hp : p ≠ ∞) (a : ℝ) (n : ℕ)
    (hG : ‖((a/n:ℝ):ℂ) • C.rhoWedgeGraph (t := t) (p := p)*C.localKGraph (s := t) hp‖ < 1)
    (hA : ‖((a/n:ℝ):ℂ) • C.rhoWedgeOp t p*C.KOp (s := t) hp‖ < 1)
    (ht : 0 ≤ t) (hn : n ≠ 0)
    (g : Q) (x : C.Edom t p) :
    ((((C.deRhamRightActionAt ht hp).action g).toContinuousLinearMap*(C.deRhamCorrectedD hp a n hG)*((C.deRhamRightActionAt ht hp).action g⁻¹).toContinuousLinearMap-(C.deRhamCorrectedD hp a n hG)) x).val =
      (C.deRhamDifferentialGroupFirst hp a n hA g x.val.1,
        C.deRhamDifferentialGroupSecond hp a n hA g x.val.1-C.deRhamDifferentialGroupFirst hp a n hA g x.val.2) := by
  have h : ((((C.deRhamRightActionAt ht hp).action g).toContinuousLinearMap*(C.deRhamCorrectedD hp a n hG)*((C.deRhamRightActionAt ht hp).action g⁻¹).toContinuousLinearMap-(C.deRhamCorrectedD hp a n hG)) x).val =
      (((C.deRhamRightActionAt ht hp).action g ((C.deRhamCorrectedD hp a n hG) ((C.deRhamRightActionAt ht hp).action g⁻¹ x))).val : (C.wLp t p) × (C.wLp t p))-(((C.deRhamCorrectedD hp a n hG) x).val : (C.wLp t p) × (C.wLp t p)) := rfl
  refine h.trans ((congrArg₂ (fun u v : (C.wLp t p) × (C.wLp t p) => u-v)
    (C.deRhamDifferentialGroup_translate hp₁ hp a n hG hA ht hn g x ((C.deRhamRightActionAt ht hp).action g⁻¹ x) rfl)
    (C.deRhamDifferentialGroup_value hp₁ hp a n hG hA hn x)).trans ?_)
  exact correctedPair_difference (C.deRhamCorrectedT hp a n hA) (C.chartConjugation (s := t) (p := p) g (C.deRhamCorrectedT hp a n hA)) (C.deRhamDifferentialGroupFirst hp a n hA g)
    (C.deRhamDifferentialGroupSecond hp a n hA g) rfl rfl x.val.1 x.val.2

end Bost.Lafforgue.Chart
