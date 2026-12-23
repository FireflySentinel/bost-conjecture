module

public import Bost.Lafforgue.Poincare.EquivariantWeightedResidual
public import Mathlib.Tactic.IrreducibleDef

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace Bost.Lafforgue

set_option backward.isDefEq.respectTransparency false

theorem AnticommutatorOn.transport {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] {D : Submodule ℂ (X × X)} {E : Submodule ℂ (Y × Y)}
    {I : X →L[ℂ] Y} {O : Y →L[ℂ] X} {S B : Y →L[ℂ] Y}
    (hI : ∀ x ∈ D, (I x.1,I x.2) ∈ E) (hO : ∀ y ∈ E, (O y.1,O y.2) ∈ D)
    (h : AnticommutatorOn E S B) : AnticommutatorOn D (O.comp (S.comp I)) (O.comp (B.comp I)) := by
  intro x hx
  have he := hO _ (h _ (hI x hx))
  change (O (S (I x.1)),O (B (I x.1)-S (I x.2))) ∈ D at he
  rwa [O.map_sub] at he

theorem CommutatorOn.transport {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] {D : Submodule ℂ (X × X)} {E : Submodule ℂ (Y × Y)}
    {I : X →L[ℂ] Y} {O : Y →L[ℂ] X} {A : X →L[ℂ] X} {B F : Y →L[ℂ] Y}
    (hI : ∀ x ∈ D, (I x.1,I x.2) ∈ E) (hO : ∀ y ∈ E, (O y.1,O y.2) ∈ D)
    (hA : ∀ x, O (B (I x)) = A x) (h : CommutatorOn E B F) :
    CommutatorOn D A (O.comp (F.comp I)) := by
  intro x hx
  have he := hO _ (h _ (hI x hx))
  change (O (B (I x.1)),O (B (I x.2)+F (I x.1))) ∈ D at he
  rwa [O.map_add,hA,hA] at he

theorem CommutatorOn.comp_chain {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {D : Submodule ℂ (X × X)} {M B A : X →L[ℂ] X}
    (hM : CommutatorOn D M B) (hA : ∀ x ∈ D, (A x.1,A x.2) ∈ D) : CommutatorOn D (M.comp A) (B.comp A) :=
  fun x hx => hM _ (hA x hx)

theorem theta_conjugation_sub {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (I : X →L[ℂ] Y) (O : Y →L[ℂ] X) (A Ai J : X →L[ℂ] X) (B Bi K M Mi : Y →L[ℂ] Y)
    (hI : ∀ x, O (I x) = x) (hA : ∀ x, I (A x) = Mi (B (I x))) (hAi : ∀ x, I (Ai x) = Bi (M (I x)))
    (hJ : ∀ x, I (J x) = K (I x)) :
    A.comp (J.comp Ai)-J = O.comp ((Mi.comp ((B.comp (K.comp Bi)).comp M)-K).comp I) := by
  apply ContinuousLinearMap.ext
  intro x
  change A (J (Ai x))-J x = O (Mi (B (K (Bi (M (I x))))) - K (I x))
  rw [← hAi x,← hJ,← hA,← hJ,← I.map_sub,hI]

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]

namespace Chart

variable (C : Chart V Q)

noncomputable irreducible_def thetaInOp (t α : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    (ℂ × C.wLp t p) →L[ℂ] (ℂ × C.wLp (t+α) p) :=
  (C.th_thIn t α p).mkContinuous (Real.exp |α|) C.th_norm_thIn

noncomputable irreducible_def thetaOutOp (t α : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    (ℂ × C.wLp (t+α) p) →L[ℂ] (ℂ × C.wLp t p) :=
  (C.th_thOut t α p).mkContinuous (Real.exp |α|) C.th_norm_thOut

theorem thetaInOp_eval {t α : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (x : ℂ × C.wLp t p) :
    C.thetaInOp t α p x = C.th_thIn t α p x := by
  rw [thetaInOp_def, LinearMap.mkContinuous_apply]

theorem thetaOutOp_eval {t α : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (x : ℂ × C.wLp (t+α) p) :
    C.thetaOutOp t α p x = C.th_thOut t α p x := by
  rw [thetaOutOp_def, LinearMap.mkContinuous_apply]

theorem thetaInOut (t α : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (x : ℂ × C.wLp (t+α) p) :
    C.thetaInOp t α p (C.thetaOutOp t α p x) = x := by
  rw [C.thetaInOp_eval,C.thetaOutOp_eval]
  exact C.th_thIn_thOut x

theorem thetaOutIn (t α : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (x : ℂ × C.wLp t p) :
    C.thetaOutOp t α p (C.thetaInOp t α p x) = x := by
  rw [C.thetaOutOp_eval,C.thetaInOp_eval]
  rw [C.th_thOut_apply,C.th_thIn_apply]
  refine Prod.ext rfl (Subtype.ext ?_)
  dsimp only
  rw [C.th_coe_thetaL,C.th_coe_thetaL]
  simpa only [neg_neg] using C.thetaAmb_neg (-α) (x.2 : C.Amb)

theorem thetaInOp_coe {t α : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (x : ℂ × C.wLp t p) :
    (((C.thetaInOp t α p x).2 : C.Amb) : V → Lam V) =ᵐ[C.vol] thetaRaw (-α) (x.2 : C.Amb) := by
  rw [C.thetaInOp_eval,C.th_thIn_apply,C.th_coe_thetaL]
  exact C.th_coe_thetaAmb (-α) (x.2 : C.Amb)

theorem thetaOutOp_coe {t α : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (x : ℂ × C.wLp (t+α) p) :
    (((C.thetaOutOp t α p x).2 : C.Amb) : V → Lam V) =ᵐ[C.vol] thetaRaw α (x.2 : C.Amb) := by
  rw [C.thetaOutOp_eval,C.th_thOut_apply,C.th_coe_thetaL]
  exact C.th_coe_thetaAmb α (x.2 : C.Amb)

theorem thetaInOp_amb {t α : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (x : ℂ × C.wLp t p) :
    ((C.thetaInOp t α p x).2 : C.Amb) = C.thetaAmb (-α) x.2 := by
  rw [C.thetaInOp_eval,C.th_thIn_apply,C.th_coe_thetaL]

theorem thetaOutOp_amb {t α : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (x : ℂ × C.wLp (t+α) p) :
    ((C.thetaOutOp t α p x).2 : C.Amb) = C.thetaAmb α x.2 := by
  rw [C.thetaOutOp_eval,C.th_thOut_apply,C.th_coe_thetaL]

theorem hatActOp_amb {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hs : 0 ≤ s) (g : Q) (x : ℂ × C.wLp s p) :
    ((C.hatActOp s p hs g x).2 : C.Amb) = C.actAmb g x.2 := rfl

theorem thetaInOp_fst {t α : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (x : ℂ × C.wLp t p) :
    (C.thetaInOp t α p x).1 = x.1 := by rw [C.thetaInOp_eval,C.th_thIn_apply]

theorem thetaOutOp_fst {t α : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (x : ℂ × C.wLp (t+α) p) :
    (C.thetaOutOp t α p x).1 = x.1 := by rw [C.thetaOutOp_eval,C.th_thOut_apply]

theorem hatActOp_fst {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hs : 0 ≤ s) (g : Q) (x : ℂ × C.wLp s p) :
    (C.hatActOp s p hs g x).1 = x.1 := rfl

theorem thetaAct_fst {t α : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (ht : 0 ≤ t) (g : Q) (x : ℂ × C.wLp (t+α) p) :
    (C.thetaInOp t α p (C.hatActOp t p ht g (C.thetaOutOp t α p x))).1 = x.1 := by
  rw [C.thetaInOp_fst,C.hatActOp_fst,C.thetaOutOp_fst]

theorem thetaAct_coe {t α : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (ht : 0 ≤ t) (g : Q) (x : ℂ × C.wLp (t+α) p) :
    (((C.thetaInOp t α p (C.hatActOp t p ht g (C.thetaOutOp t α p x))).2 : C.Amb) : V → Lam V) =ᵐ[C.vol]
    (C.thetaAmb (-α) (C.actAmb g (C.thetaAmb α x.2)) : V → Lam V) := by
  rw [C.thetaInOp_amb,C.hatActOp_amb,C.thetaOutOp_amb]

theorem thetaInGraph {t α : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (x : (ℂ × C.wLp t p) × (ℂ × C.wLp t p))
    (hx : x ∈ C.EhatA t α p) : (C.thetaInOp t α p x.1,C.thetaInOp t α p x.2) ∈ C.Ehat (t+α) p := by
  rw [C.thetaInOp_eval,C.thetaInOp_eval]
  exact (C.th_mem_EhatA_iff x).1 hx

theorem thetaOutGraph {t α : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (x : (ℂ × C.wLp (t+α) p) × (ℂ × C.wLp (t+α) p))
    (hx : x ∈ C.Ehat (t+α) p) : (C.thetaOutOp t α p x.1,C.thetaOutOp t α p x.2) ∈ C.EhatA t α p := by
  apply (C.th_mem_EhatA_iff _).2
  rw [← C.thetaInOp_eval,← C.thetaInOp_eval]
  have he : (C.thetaInOp t α p (C.thetaOutOp t α p x.1),C.thetaInOp t α p (C.thetaOutOp t α p x.2)) = x :=
    Prod.ext (C.thetaInOut t α p x.1) (C.thetaInOut t α p x.2)
  exact he.symm ▸ hx

theorem thetaActAmb_coe (α : ℝ) (g : Q) (f : C.Amb) :
    (C.thetaAmb (-α) (C.actAmb g (C.thetaAmb α f)) : V → Lam V) =ᵐ[C.vol]
      fun y => C.weightRatio (-α) g y • C.actRaw g (f : V → Lam V) y := by
  have h1 := (C.pt_coe_actAmb g (C.thetaAmb α f)).trans (C.pt_actRaw_congr g (C.th_coe_thetaAmb α f))
  have h2 := (C.th_coe_thetaAmb (-α) (C.actAmb g (C.thetaAmb α f))).trans (C.thetaRaw_congr_ae (-α) h1)
  rwa [C.actRaw_thetaRaw,th_thetaRaw_neg] at h2

theorem thetaActInvAmb_coe (α : ℝ) (g : Q) (f : C.Amb) :
    (C.thetaAmb (-α) (C.actAmb g⁻¹ (C.thetaAmb α f)) : V → Lam V) =ᵐ[C.vol]
      C.actRaw g⁻¹ (fun y => C.weightRatio α g y • f y) := by
  have h1 := (C.pt_coe_actAmb g⁻¹ (C.thetaAmb α f)).trans (C.pt_actRaw_congr g⁻¹ (C.th_coe_thetaAmb α f))
  have h2 := (C.th_coe_thetaAmb (-α) (C.actAmb g⁻¹ (C.thetaAmb α f))).trans (C.thetaRaw_congr_ae (-α) h1)
  rwa [C.thetaRaw_actRaw_inv,th_thetaRaw_neg] at h2

theorem hatPoint_ext {s : ℝ} {p : ℝ≥0∞} (x y : ℂ × C.wLp s p) (h1 : x.1 = y.1)
    (h2 : ((x.2 : C.Amb) : V → Lam V) =ᵐ[C.vol] ((y.2 : C.Amb) : V → Lam V)) : x = y :=
  (Prod.ext (x := x) (y := y) h1 (Subtype.ext (AEEqFun.ext h2)))

theorem thetaInActOut {t α : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.regionA t α p) (g : Q) (x : ℂ × C.wLp (t+α) p) :
    C.thetaInOp t α p (C.hatActOp t p hz.1 g (C.thetaOutOp t α p x)) =
      C.hatWeightOp (-α) g (C.hatActOp (t+α) p hz.2.2.2.2.1.le g x) := by
  let B := C.hatActOp (t+α) p hz.2.2.2.2.1.le g x
  have hB : ((B.2 : C.Amb) : V → Lam V) =ᵐ[C.vol] C.actRaw g (x.2 : C.Amb) := by
    rw [show (B.2 : C.Amb) = C.actAmb g x.2 from C.hatActOp_amb hz.2.2.2.2.1.le g x]
    exact C.pt_coe_actAmb g (x.2 : C.Amb)
  have hM := (C.hatWeightOp_coe (s := t+α) (p := p) (-α) g B).2.trans
    (hB.mono fun y hy => congrArg (fun v : Lam V => C.weightRatio (-α) g y • v) hy)
  have he := (C.thetaAct_coe (t := t) (α := α) (p := p) hz.1 g x).trans
    ((C.thetaActAmb_coe α g x.2).trans hM.symm)
  have hf := ((C.hatWeightOp_coe (s := t+α) (p := p) (-α) g B).1).trans
    (C.hatActOp_fst hz.2.2.2.2.1.le g x)
  exact C.hatPoint_ext (s := t+α) (p := p) (C.thetaInOp t α p (C.hatActOp t p hz.1 g (C.thetaOutOp t α p x)))
    (C.hatWeightOp (s := t+α) (p := p) (-α) g B) ((C.thetaAct_fst hz.1 g x).trans hf.symm) he

theorem thetaInActInvOut {t α : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.regionA t α p) (g : Q) (x : ℂ × C.wLp (t+α) p) :
    C.thetaInOp t α p (C.hatActOp t p hz.1 g⁻¹ (C.thetaOutOp t α p x)) =
      C.hatActOp (t+α) p hz.2.2.2.2.1.le g⁻¹ (C.hatWeightOp α g x) := by
  let B := C.hatWeightOp (s := t+α) (p := p) α g x
  have hB := (C.hatWeightOp_coe (s := t+α) (p := p) α g x).2
  have he := (C.thetaAct_coe (t := t) (α := α) (p := p) hz.1 g⁻¹ x).trans ((C.thetaActInvAmb_coe α g x.2).trans
    ((C.pt_coe_actAmb g⁻¹ (B.2 : C.Amb)).trans (C.pt_actRaw_congr g⁻¹ hB)).symm)
  have hf := (C.hatActOp_fst hz.2.2.2.2.1.le g⁻¹ B).trans (C.hatWeightOp_coe (s := t+α) (p := p) α g x).1
  refine C.hatPoint_ext (s := t+α) (p := p) (C.thetaInOp t α p (C.hatActOp t p hz.1 g⁻¹ (C.thetaOutOp t α p x)))
    (C.hatActOp (t+α) p hz.2.2.2.2.1.le g⁻¹ B)
    ((C.thetaAct_fst hz.1 g⁻¹ x).trans hf.symm) ?_
  rw [C.hatActOp_amb]
  exact he

noncomputable def hatJAActDefect {t α : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.regionA t α p) (g : Q) :
    (ℂ × C.wLp t p) →L[ℂ] (ℂ × C.wLp t p) :=
  (C.thetaOutOp t α p).comp (((C.hatWeightDefect hz.2.2 (-α) g).comp
    (C.hatActOp (t+α) p hz.2.2.2.2.1.le g)).comp (C.thetaInOp t α p))

theorem hatJAAct_graph {t α : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.regionA t α p) (g : Q) :
    CommutatorOn (C.EhatA t α p) (C.hatActOp t p hz.1 g) (C.hatJAActDefect hz g) := by
  let I := C.thetaInOp t α p
  let O := C.thetaOutOp t α p
  let A := C.hatActOp t p hz.1 g
  let B := C.hatActOp (t+α) p hz.2.2.2.2.1.le g
  let M := C.hatWeightOp (s := t+α) (p := p) (-α) g
  let W := C.hatWeightDefect hz.2.2 (-α) g
  let E := C.Ehat (t+α) p
  have hA (x : ℂ × C.wLp t p) : O ((M.comp B) (I x)) = A x := by
    have h : I (A (O (I x))) = M (B (I x)) := C.thetaInActOut hz g (I x)
    exact (congrArg O h).symm.trans ((C.thetaOutIn t α p (A (O (I x)))).trans (congrArg A (C.thetaOutIn t α p x)))
  have hM : CommutatorOn E M W := C.hatWeight_graph hz.2.2 (-α) g
  have hB (x : (ℂ × C.wLp (t+α) p) × (ℂ × C.wLp (t+α) p)) (hx : x ∈ E) : (B x.1,B x.2) ∈ E :=
    C.hatActOp_mem_Ehat hz.2.2 g x hx
  have hMB : CommutatorOn E (M.comp B) (W.comp B) := CommutatorOn.comp_chain (D := E) (M := M) (B := W) (A := B) hM hB
  exact CommutatorOn.transport (I := I) (O := O) (A := A) (B := M.comp B) (F := W.comp B)
    (C.thetaInGraph (t := t) (α := α) (p := p)) (C.thetaOutGraph (t := t) (α := α) (p := p)) hA hMB

noncomputable def hatJAResidualOp {t α : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.regionA t α p) (g : Q) :
    (ℂ × C.wLp t p) →L[ℂ] (ℂ × C.wLp t p) :=
  (C.hatActOp t p hz.1 g).comp ((C.JAop t α p).comp (C.hatActOp t p hz.1 g⁻¹)) - C.JAop t α p

theorem hatJAResidual_eq {t α : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.regionA t α p) (g : Q) :
    C.hatJAResidualOp hz g = (C.thetaOutOp t α p).comp ((C.weightedResidualOp hz.2.2 α g).comp (C.thetaInOp t α p)) := by
  let I := C.thetaInOp t α p
  let O := C.thetaOutOp t α p
  let A := C.hatActOp t p hz.1 g
  let Ai := C.hatActOp t p hz.1 g⁻¹
  let J := C.JAop t α p
  let B := C.hatActOp (t+α) p hz.2.2.2.2.1.le g
  let Bi := C.hatActOp (t+α) p hz.2.2.2.2.1.le g⁻¹
  let M := C.hatWeightOp (s := t+α) (p := p) α g
  let Mi := C.hatWeightOp (s := t+α) (p := p) (-α) g
  have hA (y : ℂ × C.wLp t p) : I (A y) = Mi (B (I y)) := by
    exact (congrArg (fun z => I (A z)) (C.thetaOutIn t α p y)).symm.trans (C.thetaInActOut hz g (I y))
  have hAi (y : ℂ × C.wLp t p) : I (Ai y) = Bi (M (I y)) := by
    exact (congrArg (fun z => I (Ai z)) (C.thetaOutIn t α p y)).symm.trans (C.thetaInActInvOut hz g (I y))
  have hJ (y : ℂ × C.wLp t p) : I (J y) = C.Jop (t+α) p (I y) := by
    dsimp only [I,J]
    rw [C.thetaInOp_eval,C.thetaInOp_eval]
    exact C.th_thIn_JAop hz y
  exact theta_conjugation_sub I O A Ai J B Bi (C.Jop (t+α) p) M Mi (C.thetaOutIn t α p) hA hAi hJ

noncomputable def hatJAResidualDefect {t α : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.regionA t α p) (g : Q) :
    (ℂ × C.wLp t p) →L[ℂ] (ℂ × C.wLp t p) :=
  (C.thetaOutOp t α p).comp ((C.weightedResidualDefect hz.2.2 α g).comp (C.thetaInOp t α p))

theorem hatJAResidual_compact {t α : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.regionA t α p) (g : Q) :
    IsCompactOperator (C.hatJAResidualOp hz g) := by
  rw [C.hatJAResidual_eq hz g]
  exact ((C.weightedResidual_compact hz.2.2 α g).comp_clm (C.thetaInOp t α p)).clm_comp (C.thetaOutOp t α p)

theorem hatJAResidualDefect_compact {t α : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.regionA t α p) (g : Q) :
    IsCompactOperator (C.hatJAResidualDefect hz g) :=
  ((C.weightedResidualDefect_compact hz.2.2 α g).comp_clm (C.thetaInOp t α p)).clm_comp (C.thetaOutOp t α p)

theorem hatJAResidual_graph {t α : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.regionA t α p) (g : Q) :
    AnticommutatorOn (C.EhatA t α p) (C.hatJAResidualOp hz g) (C.hatJAResidualDefect hz g) := by
  rw [C.hatJAResidual_eq hz g]
  exact AnticommutatorOn.transport (C.thetaInGraph (t := t) (α := α) (p := p))
    (C.thetaOutGraph (t := t) (α := α) (p := p)) (C.weightedResidual_graph hz.2.2 α g)

end Chart

end Bost.Lafforgue
