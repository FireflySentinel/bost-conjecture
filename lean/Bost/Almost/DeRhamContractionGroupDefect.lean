module

public import Bost.Almost.DeRhamDifferentialGroupDefect
public import Bost.Lafforgue.Poincare.EquivariantThetaGraph
public import Bost.Lafforgue.Poincare.EquivariantParameterResidual
public import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension

@[expose] public noncomputable section

open Set Filter Topology MeasureTheory ContinuousLinearMap
open scoped ENNReal

namespace Bost.Lafforgue.Chart

theorem contractionSecond_compact {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (j jc B Bc P Pc : Y →L[ℂ] Y) (hJ : IsCompactOperator (↑(jc-j) : Y → Y))
    (hT : IsCompactOperator (↑(Bc-B) : Y → Y)) (hP : IsCompactOperator P) (hP' : IsCompactOperator Pc) :
    IsCompactOperator (↑((j*B-jc*Bc)+(P-Pc)+(B*j-Bc*jc)) : Y → Y) := by
  have e : (j*B-jc*Bc)+(P-Pc)+(B*j-Bc*jc) = -(jc*Bc-j*B)+(P-Pc)+-(Bc*jc-B*j) := by
    rw [neg_sub,neg_sub]
  rw [e]
  exact (((compact_difference_mul hJ hT).neg).add (hP.sub hP')).add (compact_difference_mul hT hJ).neg

theorem contractionTranslate_aux {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (u j B P jc Bc Pc : Y →L[ℂ] Y) (hj : ∀ w, u (j w) = jc (u w)) (hB : ∀ w, u (B w) = Bc (u w))
    (hP : ∀ w, u (P w) = Pc (u w)) (x₁ x₂ y₁ y₂ : Y) (h₁ : u y₁ = x₁) (h₂ : u y₂ = x₂) (w : Y × Y)
    (hw : w = (j y₁,y₁-j (y₂+B y₁)-P y₁-B (j y₁))) :
    (u w.1,u w.2) = (jc x₁,x₁-jc (x₂+Bc x₁)-Pc x₁-Bc (jc x₁)) := by
  subst hw
  refine Prod.ext ?_ ?_
  · change u (j y₁) = jc x₁
    rw [hj,h₁]
  · change u (y₁-j (y₂+B y₁)-P y₁-B (j y₁)) = x₁-jc (x₂+Bc x₁)-Pc x₁-Bc (jc x₁)
    simp only [map_sub,map_add,hj,hB,hP,h₁,h₂]

theorem contractionPair_difference {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (j k B C P Q F S : Y →L[ℂ] Y) (hF : F = j-k) (hS : S = (k*C-j*B)+(Q-P)+(C*k-B*j)) (x y : Y) :
    (j x,x-j (y+B x)-P x-B (j x))-(k x,x-k (y+C x)-Q x-C (k x)) = (F x,S x-F y) := by
  subst hF hS
  refine Prod.ext rfl ?_
  change (x-j (y+B x)-P x-B (j x))-(x-k (y+C x)-Q x-C (k x)) =
    (k (C x)-j (B x))+(Q x-P x)+(C (k x)-B (j x))-(j y-k y)
  rw [map_add,map_add]
  abel

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V] (C : Chart V Q)
    {t : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (a : ℝ) (n : ℕ)
    (hG : ‖((a/n:ℝ):ℂ) • C.rhoWedgeGraph (t := t) (p := p)*C.localKGraph (s := t) hp‖ < 1)
    (hA : ‖((a/n:ℝ):ℂ) • C.rhoWedgeOp t p*C.KOp (s := t) hp‖ < 1)
    (hz : C.regionA t a p)

local notation "Y" => C.wLp t p
local notation "X" => C.Edom t p
local notation "j" => C.deRhamCorrectedJForm hp a n hA
local notation "B" => C.deRhamCorrectedT hp a n hA
local notation "P" => C.deRhamCorrectedPForm hp a n hA hz
local notation "φ" => C.chartConjugation (s := t) (p := p)
local notation "U" => C.deRhamCorrectionAmbient (t := t) hp a n hA

theorem deRhamThetaJForm_group_difference (g : Q) :
    φ g (C.deRhamThetaJForm (t := t) (p := p) a)-C.deRhamThetaJForm a =
      (ContinuousLinearMap.snd ℂ ℂ Y).comp ((C.hatJAResidualOp hz g).comp (ContinuousLinearMap.inr ℂ ℂ Y)) := by
  apply ContinuousLinearMap.ext
  intro x
  rfl

include hz in
theorem deRhamThetaJForm_group_compact (g : Q) :
    IsCompactOperator (↑(φ g (C.deRhamThetaJForm (t := t) (p := p) a)-C.deRhamThetaJForm (t := t) (p := p) a) : Y → Y) := by
  rw [C.deRhamThetaJForm_group_difference a hz g]
  exact ((C.hatJAResidual_compact hz g).comp_clm (ContinuousLinearMap.inr ℂ ℂ Y)).clm_comp
    (ContinuousLinearMap.snd ℂ ℂ Y)

include hz in
theorem deRhamCorrectedJForm_group_compact (g : Q) :
    IsCompactOperator (↑(φ g j-j) : Y → Y) := by
  have hU := C.deRhamCorrectionAmbient_groupCompact hz.2.2.1 hp g a n hA
  have hI := C.deRhamCorrectionAmbient_inv_groupCompact hz.2.2.1 hp g a n hA
  have hJ := C.deRhamThetaJForm_group_compact a hz g
  exact compact_difference_conj_mul (φ g) ((U)⁻¹.val*C.deRhamThetaJForm a) (U).val
    (compact_difference_conj_mul (φ g) (U)⁻¹.val (C.deRhamThetaJForm a) hI hJ) hU

theorem deRhamCorrectedPForm_compact : IsCompactOperator P := by
  have hI : IsCompactOperator (ContinuousLinearMap.id ℂ ℂ) :=
    (isCompactOperator_id_iff_finiteDimensional (𝕜 := ℂ)).mpr inferInstance
  let f := C.deRhamThetaAugCoeff (t := t) (p := p) a
  let k := ContinuousLinearMap.toSpanSingleton ℂ (C.deRhamThetaOne a hz)
  have hk : IsCompactOperator (scalarRankMap f (C.deRhamThetaOne a hz)) :=
    (hI.comp_clm f).clm_comp k
  exact (hk.comp_clm (U).val).clm_comp (U)⁻¹.val

def deRhamContractionGroupFirst (g : Q) : Y →L[ℂ] Y := φ g j-j

def deRhamContractionGroupSecond (g : Q) : Y →L[ℂ] Y :=
  (j*B-(φ g j)*(φ g B))+(P-φ g P)+(B*j-(φ g B)*(φ g j))

include hz in
theorem deRhamContractionGroupFirst_compact (g : Q) :
    IsCompactOperator (C.deRhamContractionGroupFirst hp a n hA g) :=
  C.deRhamCorrectedJForm_group_compact hp a n hA hz g

theorem deRhamContractionGroupSecond_compact (g : Q) :
    IsCompactOperator (C.deRhamContractionGroupSecond hp a n hA hz g) := by
  have hT := C.correctedT_groupCompact hz.2.2.1 hp a n hA g
  have hJ := C.deRhamCorrectedJForm_group_compact hp a n hA hz g
  have hP := C.deRhamCorrectedPForm_compact hp a n hA hz
  have hP' : IsCompactOperator (φ g P) :=
    ((hP.comp_clm (C.chartAct t p g⁻¹)).clm_comp (C.chartAct t p g))
  exact contractionSecond_compact (C.deRhamCorrectedJForm hp a n hA) (φ g j) (C.deRhamCorrectedT hp a n hA) (φ g B)
    (C.deRhamCorrectedPForm hp a n hA hz) (φ g P) hJ hT hP hP'

theorem deRhamContractionGroup_value {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V] (C : Chart V Q)
    {t : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) (a : ℝ) (n : ℕ)
    (hG : ‖((a/n:ℝ):ℂ) • C.rhoWedgeGraph (t := t) (p := p)*C.localKGraph (s := t) hp‖ < 1)
    (hA : ‖((a/n:ℝ):ℂ) • C.rhoWedgeOp t p*C.KOp (s := t) hp‖ < 1)
    (hz : C.regionA t a p) (hn : n ≠ 0)
    (y : (C.Edom t p)) :
    (((C.deRhamCorrectedJ hp a n hG hz) y).val : (C.wLp t p) × (C.wLp t p)) = ((C.deRhamCorrectedJForm hp a n hA) y.val.1,y.val.1-(C.deRhamCorrectedJForm hp a n hA) (y.val.2+(C.deRhamCorrectedT hp a n hA) y.val.1)-
        (C.deRhamCorrectedPForm hp a n hA hz) y.val.1-(C.deRhamCorrectedT hp a n hA) ((C.deRhamCorrectedJForm hp a n hA) y.val.1)) :=
  C.deRhamCorrectedJ_val hp a n hG hA hz hn y

theorem deRhamContractionGroup_translate_of_value {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q]
    [MulAction Q V] (C : Chart V Q) {t : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) (a : ℝ) (n : ℕ)
    (hA : ‖((a/n:ℝ):ℂ) • C.rhoWedgeOp t p*C.KOp (s := t) hp‖ < 1) (hz : C.regionA t a p)
    (g : Q) (x y z : (C.Edom t p)) (hy : (y.val : (C.wLp t p) × (C.wLp t p)) = ((C.chartAct t p g⁻¹) x.val.1,(C.chartAct t p g⁻¹) x.val.2))
    (hv : (z.val : (C.wLp t p) × (C.wLp t p)) = ((C.deRhamCorrectedJForm hp a n hA) y.val.1,y.val.1-(C.deRhamCorrectedJForm hp a n hA) (y.val.2+(C.deRhamCorrectedT hp a n hA) y.val.1)-
        (C.deRhamCorrectedPForm hp a n hA hz) y.val.1-(C.deRhamCorrectedT hp a n hA) ((C.deRhamCorrectedJForm hp a n hA) y.val.1))) :
    (((C.deRhamRightActionAt (And.left hz) hp).action g z).val : (C.wLp t p) × (C.wLp t p)) = ((C.chartConjugation (s := t) (p := p) g (C.deRhamCorrectedJForm hp a n hA)) x.val.1,x.val.1-(C.chartConjugation (s := t) (p := p) g (C.deRhamCorrectedJForm hp a n hA)) (x.val.2+(C.chartConjugation (s := t) (p := p) g (C.deRhamCorrectedT hp a n hA)) x.val.1)-
        (C.chartConjugation (s := t) (p := p) g (C.deRhamCorrectedPForm hp a n hA hz)) x.val.1-(C.chartConjugation (s := t) (p := p) g (C.deRhamCorrectedT hp a n hA)) ((C.chartConjugation (s := t) (p := p) g (C.deRhamCorrectedJForm hp a n hA)) x.val.1)) := by
  have hu : (((C.deRhamRightActionAt (And.left hz) hp).action g z).val : (C.wLp t p) × (C.wLp t p)) = ((C.chartAct t p g) z.val.1,(C.chartAct t p g) z.val.2) := rfl
  have hcancel (w : (C.wLp t p)) : (C.chartAct t p g) ((C.chartAct t p g⁻¹) w) = w := (C.chartActEquiv t p g).apply_symm_apply w
  refine hu.trans (contractionTranslate_aux (C.chartAct t p g) (C.deRhamCorrectedJForm hp a n hA) (C.deRhamCorrectedT hp a n hA) (C.deRhamCorrectedPForm hp a n hA hz) (C.chartConjugation (s := t) (p := p) g (C.deRhamCorrectedJForm hp a n hA)) (C.chartConjugation (s := t) (p := p) g (C.deRhamCorrectedT hp a n hA)) (C.chartConjugation (s := t) (p := p) g (C.deRhamCorrectedPForm hp a n hA hz))
    (C.chartConjugation_intertwine g (C.deRhamCorrectedJForm hp a n hA)) (C.chartConjugation_intertwine g (C.deRhamCorrectedT hp a n hA))
    (C.chartConjugation_intertwine g (C.deRhamCorrectedPForm hp a n hA hz)) x.val.1 x.val.2 y.val.1 y.val.2 ?_ ?_ z.val hv)
  · exact (congrArg (fun w : (C.wLp t p) × (C.wLp t p) => (C.chartAct t p g) w.1) hy).trans (hcancel x.val.1)
  · exact (congrArg (fun w : (C.wLp t p) × (C.wLp t p) => (C.chartAct t p g) w.2) hy).trans (hcancel x.val.2)

theorem deRhamContractionGroup_translate {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V] (C : Chart V Q)
    {t : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) (a : ℝ) (n : ℕ)
    (hG : ‖((a/n:ℝ):ℂ) • C.rhoWedgeGraph (t := t) (p := p)*C.localKGraph (s := t) hp‖ < 1)
    (hA : ‖((a/n:ℝ):ℂ) • C.rhoWedgeOp t p*C.KOp (s := t) hp‖ < 1)
    (hz : C.regionA t a p) (hn : n ≠ 0)
    (g : Q) (x : (C.Edom t p)) :
    (((C.deRhamRightActionAt (And.left hz) hp).action g ((C.deRhamCorrectedJ hp a n hG hz) ((C.deRhamRightActionAt (And.left hz) hp).action g⁻¹ x))).val : (C.wLp t p) × (C.wLp t p)) =
      ((C.chartConjugation (s := t) (p := p) g (C.deRhamCorrectedJForm hp a n hA)) x.val.1,x.val.1-(C.chartConjugation (s := t) (p := p) g (C.deRhamCorrectedJForm hp a n hA)) (x.val.2+(C.chartConjugation (s := t) (p := p) g (C.deRhamCorrectedT hp a n hA)) x.val.1)-
        (C.chartConjugation (s := t) (p := p) g (C.deRhamCorrectedPForm hp a n hA hz)) x.val.1-(C.chartConjugation (s := t) (p := p) g (C.deRhamCorrectedT hp a n hA)) ((C.chartConjugation (s := t) (p := p) g (C.deRhamCorrectedJForm hp a n hA)) x.val.1)) :=
  C.deRhamContractionGroup_translate_of_value hp a n hA hz g x ((C.deRhamRightActionAt (And.left hz) hp).action g⁻¹ x) ((C.deRhamCorrectedJ hp a n hG hz) ((C.deRhamRightActionAt (And.left hz) hp).action g⁻¹ x)) rfl
    (C.deRhamContractionGroup_value hp a n hG hA hz hn ((C.deRhamRightActionAt (And.left hz) hp).action g⁻¹ x))

theorem deRhamContractionGroup_matrix {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V] (C : Chart V Q)
    {t : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) (a : ℝ) (n : ℕ)
    (hG : ‖((a/n:ℝ):ℂ) • C.rhoWedgeGraph (t := t) (p := p)*C.localKGraph (s := t) hp‖ < 1)
    (hA : ‖((a/n:ℝ):ℂ) • C.rhoWedgeOp t p*C.KOp (s := t) hp‖ < 1)
    (hz : C.regionA t a p) (hn : n ≠ 0)
    (g : Q) (x : (C.Edom t p)) :
    (((((C.deRhamRightActionAt (And.left hz) hp).action g).toContinuousLinearMap*(C.deRhamCorrectedJ hp a n hG hz)*((C.deRhamRightActionAt (And.left hz) hp).action g⁻¹).toContinuousLinearMap-(C.deRhamCorrectedJ hp a n hG hz)) x).val : (C.wLp t p) × (C.wLp t p)) =
      (C.deRhamContractionGroupFirst hp a n hA g x.val.1,
        C.deRhamContractionGroupSecond hp a n hA hz g x.val.1-C.deRhamContractionGroupFirst hp a n hA g x.val.2) := by
  have h : (((((C.deRhamRightActionAt (And.left hz) hp).action g).toContinuousLinearMap*(C.deRhamCorrectedJ hp a n hG hz)*((C.deRhamRightActionAt (And.left hz) hp).action g⁻¹).toContinuousLinearMap-(C.deRhamCorrectedJ hp a n hG hz)) x).val : (C.wLp t p) × (C.wLp t p)) =
      (((C.deRhamRightActionAt (And.left hz) hp).action g ((C.deRhamCorrectedJ hp a n hG hz) ((C.deRhamRightActionAt (And.left hz) hp).action g⁻¹ x))).val : (C.wLp t p) × (C.wLp t p))-(((C.deRhamCorrectedJ hp a n hG hz) x).val : (C.wLp t p) × (C.wLp t p)) := rfl
  refine h.trans ((congrArg₂ (fun u v : (C.wLp t p) × (C.wLp t p) => u-v)
    (C.deRhamContractionGroup_translate hp a n hG hA hz hn g x)
    (C.deRhamContractionGroup_value hp a n hG hA hz hn x)).trans ?_)
  exact contractionPair_difference (C.chartConjugation (s := t) (p := p) g (C.deRhamCorrectedJForm hp a n hA)) (C.deRhamCorrectedJForm hp a n hA) (C.chartConjugation (s := t) (p := p) g (C.deRhamCorrectedT hp a n hA)) (C.deRhamCorrectedT hp a n hA) (C.chartConjugation (s := t) (p := p) g (C.deRhamCorrectedPForm hp a n hA hz)) (C.deRhamCorrectedPForm hp a n hA hz)
    (C.deRhamContractionGroupFirst hp a n hA g) (C.deRhamContractionGroupSecond hp a n hA hz g) rfl rfl
    x.val.1 x.val.2

end Bost.Lafforgue.Chart
