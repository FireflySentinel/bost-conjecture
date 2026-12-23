module

public import Bost.LocallyCompact.HaarFrameProjection
public import Bost.LocallyCompact.HaarPathDomain
public import Bost.LocallyCompact.HaarStateCorner
public import Bost.LocallyCompact.HaarSmoothFrames
public import Bost.LocallyCompact.HaarStateContinuity
public import Mathlib.Analysis.Normed.Algebra.TrivSqZeroExt

@[expose] public section

noncomputable section
open Set Filter Function MeasureTheory MeasureTheory.Measure Bost.Analytic

namespace Bost.LocallyCompact.HaarWords

open Bost.An Bost.An.Ops
open Bost.An.Rows

variable {𝕜 A V : Type*} {G : Type} [RCLike 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [NormedSpace ℝ A] [IsScalarTower ℝ 𝕜 A]
  [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A]
  [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedSpace ℝ V] [IsScalarTower ℝ 𝕜 V] [CompleteSpace V]
  (α : IsometricAction 𝕜 G A) [α.StronglyContinuous] {μ : Measure G} [SigmaFinite μ] [IsMulLeftInvariant μ]

local notation "B" => BanachUnitization 𝕜 (HaarCrossedProduct α μ)
local notation "D" => TrivSqZeroExt ℝ V

private def realOppositeUnop : ℝᵐᵒᵖ →+* ℝ where
  toFun := MulOpposite.unop
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' r s := mul_comm (MulOpposite.unop s) (MulOpposite.unop r)

scoped instance : Module ℝᵐᵒᵖ V := Module.compHom V realOppositeUnop

scoped instance : IsBoundedSMul ℝᵐᵒᵖ V := .of_norm_smul_le fun r x => by
  change ‖MulOpposite.unop r • x‖ ≤ ‖r‖*‖x‖
  exact norm_smul_le _ _

scoped instance : SMulCommClass ℝ ℝᵐᵒᵖ V where
  smul_comm r s x := by
    change r • (MulOpposite.unop s • x) = MulOpposite.unop s • (r • x)
    rw [smul_smul,smul_smul,mul_comm]

scoped instance : IsScalarTower ℝ ℝᵐᵒᵖ V where
  smul_assoc r s x := by
    change (r*MulOpposite.unop s) • x = r • (MulOpposite.unop s • x)
    exact mul_smul _ _ _

variable (P : CovariantRepresentation (unitizationAction α) V) [P.StronglyContinuous]

def frameInr : V →L[ℝ] D :=
  (TrivSqZeroExt.inrHom (R := ℝ) (M := V)).mkContinuous 1 (fun v => by simp [TrivSqZeroExt.norm_inr])

def frameSnd : D →L[ℝ] V :=
  (TrivSqZeroExt.sndHom (R := ℝ) (M := V)).mkContinuous 1
    (fun x => by rw [one_mul,TrivSqZeroExt.norm_def]; exact le_add_of_nonneg_left (norm_nonneg _))

def frameStateWeight (p : B) (_ : G) (g : HaarLabel G) : D →L[ℝ] D :=
  frameInr.comp (((P.homogeneous (HaarLabel.groupValue g) (taggedCoefficient α p g)).restrictScalars ℝ).comp frameSnd)

def frameStateFamilyWeight (p : B) : HaarFamilyWeight (ι := G) (A := D) (HaarLabel.measure μ)
    (∫ g, ‖taggedCoefficient α p g‖ ∂HaarLabel.measure μ) where
  act := frameStateWeight α P p
  measured c d := frameInr.continuous.comp_stronglyMeasurable ((taggedFamilyWeight α (ι := G) P p).measured c (frameSnd d))
  bound _ g := ‖taggedCoefficient α p g‖
  integrable _ := (integrable_taggedCoefficient α p).norm
  nonneg := integral_nonneg (fun _ => norm_nonneg _)
  mass_le _ := le_rfl
  op_norm_le c g := by
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro d
    change ‖frameInr (P.homogeneous (HaarLabel.groupValue g) (taggedCoefficient α p g) (frameSnd d))‖ ≤ _
    have hd : ‖frameSnd d‖ ≤ ‖d‖ := by
      change ‖d.snd‖ ≤ ‖d‖
      rw [TrivSqZeroExt.norm_def]
      exact le_add_of_nonneg_left (norm_nonneg _)
    rw [show ‖frameInr (P.homogeneous (HaarLabel.groupValue g) (taggedCoefficient α p g) (frameSnd d))‖ =
      ‖P.homogeneous (HaarLabel.groupValue g) (taggedCoefficient α p g) (frameSnd d)‖ from TrivSqZeroExt.norm_inr _]
    exact ((P.homogeneous (HaarLabel.groupValue g) (taggedCoefficient α p g)).le_opNorm _).trans
      (mul_le_mul (P.homogeneous_bound _ _) hd (norm_nonneg _) (norm_nonneg _))

omit [CompleteSpace V] in
theorem frameStateFamilyWeight_snd (p : B) (c : G) (g : HaarLabel G) (d : D) :
    ((frameStateFamilyWeight α P p).act c g d).snd =
      P.homogeneous (HaarLabel.groupValue g) (taggedCoefficient α p g) d.snd := rfl

theorem frameStateFamilyWeight_fst (p : B) (c : G) (g : HaarLabel G) (d : D) :
    ((frameStateFamilyWeight α P p).act c g d).fst = 0 := rfl

def projectedFrameState (p : B) (F : State G V) : State G D :=
  fun x c v => ⟨fun I => frameInr (frameProjection α P p (fun g => F x g v I) c)⟩

theorem projectedFrameState_haarCorner (p : B) (hp : p*p = p) (F : State G V)
    (hF : ∀ x v I, Continuous fun g => F x g v I)
    (hB : ∀ x v I, ∃ M, ∀ g, ‖F x g v I‖ ≤ M) :
    HaarCorner nextFrame (frameStateFamilyWeight α P p) (projectedFrameState α P p F) := by
  intro x c v I
  let f := fun g => F x g v I
  let T := frameProjection α P p f
  obtain ⟨M,hM⟩ := hB x v I
  have hI : Integrable (fun g => P.homogeneous (HaarLabel.groupValue g)
      (taggedCoefficient α p g) (T (nextFrame c g))) (HaarLabel.measure μ) :=
    integrable_taggedFrameDensity α P p (continuous_frameProjection α P p (hF _ _ _) hM)
      (norm_frameProjection_le α P p (hF _ _ _) hM) c
  have he (g : HaarLabel G) : (frameStateFamilyWeight α P p).act c g
      (projectedFrameState α P p F x (nextFrame c g) v I) =
        frameInr (P.homogeneous (HaarLabel.groupValue g) (taggedCoefficient α p g) (T (nextFrame c g))) := rfl
  simp_rw [he]
  refine ⟨frameInr.integrable_comp hI,?_⟩
  rw [frameInr.integral_comp_comm hI]
  exact congrArg frameInr (frameProjection_idem α P p hp (hF _ _ _) hM c)

theorem projectedFrameState_corner (p : B) (hp : p*p = p) (F : State G V)
    (hF : ∀ x v I, Continuous fun g => F x g v I)
    (hB : ∀ x v I, ∃ M, ∀ g, ‖F x g v I‖ ≤ M) (j : Row G) :
    let Q := projectedFrameState α P p F
    Integrable (fun g => frameStateWeight α P p j.c g (Q j.x (nextFrame j.c g) j.v j.I)) (HaarLabel.measure μ) ∧
      (∫ g, frameStateWeight α P p j.c g (Q j.x (nextFrame j.c g) j.v j.I) ∂HaarLabel.measure μ) = Q.read j :=
  projectedFrameState_haarCorner α P p hp F hF hB j.x j.c j.v j.I

theorem projectedFrameState_face (p : B) (F : State G V)
    (hF : ∀ x v I, Continuous fun g => F x g v I)
    (hB : ∀ x v I, ∃ M, ∀ g, ‖F x g v I‖ ≤ M)
    (hface : ∀ (j : Row G) g c,
      let v := Function.update j.v 1 (j.v 0) ∘ Gr.Reidx.shift 1
      let x := j.x.next g
      F x c v (j.I.image (· - 1)) +
        (if 0 ∈ j.I then F x c v ((insert 1 (j.I.erase 0)).image (· - 1)) else 0) = F j.x c j.v j.I)
    (j : Row G) (g : G) :
    let Q := projectedFrameState α P p F
    seam (Q.front j.x g) j.v j.I = Q j.x g j.v j.I := by
  dsimp only
  let v := Function.update j.v 1 (j.v 0) ∘ Gr.Reidx.shift 1
  let x := j.x.next g
  let U := j.I.image (· - 1)
  let W := (insert 1 (j.I.erase 0)).image (· - 1)
  let f := fun c => F x c v U
  let q := fun c => F x c v W
  let f₀ := fun c => F j.x c j.v j.I
  simp only [seam,State.front,Gr.pull,Gr.push_shift_apply,projectedFrameState,Gr.mk_apply]
  change frameInr (frameProjection α P p f g) + (if 0 ∈ j.I then frameInr (frameProjection α P p q g) else 0) =
    frameInr (frameProjection α P p f₀ g)
  by_cases hi : 0 ∈ j.I
  · have he : (fun c => f c+q c) = f₀ := by
      funext c
      simpa only [hi,ite_true] using hface j g c
    obtain ⟨M,hM⟩ := hB x v U
    obtain ⟨N,hN⟩ := hB x v W
    rw [ite_eq_left hi,← map_add,← frameProjection_add α P p (hF x v U) (hF x v W) hM hN,he]
  · have he : f = f₀ := by
      funext c
      simpa only [hi,ite_false,add_zero] using hface j g c
    rw [ite_eq_right hi,add_zero,he]

theorem projectedFrameState_cov (p : B) (C : Conn G) (F : State G V) (j : Row G)
    (hF : ∀ v I, Continuous fun g => F j.x g v I)
    (hpd : ∀ i ∈ j.I, Continuous fun g => Gr.pd i (fun v => F j.x g v (j.I.erase i)) j.v)
    (hd : ∀ i ∈ j.I, ∀ s g, DifferentiableAt ℝ (fun t => F j.x g (update j.v i t) (j.I.erase i)) s)
    (hM : ∀ i ∈ j.I, ∃ M, ∀ s g, ‖F j.x g (update j.v i s) (j.I.erase i)‖ ≤ M)
    (hD : ∀ i ∈ j.I, ∃ M, ∀ s g, ‖Gr.pd i (fun v => F j.x g v (j.I.erase i)) (update j.v i s)‖ ≤ M) :
    cov (C.liftForm D j.x.b 0) (fun v => projectedFrameState α P p F j.x j.c v) j.v j.I =
      (∑ i ∈ j.I, ((-1:ℤ)^(j.I.filter (· < i)).card) • frameInr
        (frameProjection α P p (fun g => Gr.pd i (fun v => F j.x g v (j.I.erase i)) j.v) j.c)) +
      ∑ i ∈ j.I, ((-1:ℤ)^(j.I.filter (· < i)).card) • frameInr
        (C.endpoint j.x.b j.v 0 i • frameProjection α P p (fun g => F j.x g j.v (j.I.erase i)) j.c) := by
  have hcommute (i : ℤ) (hi : i ∈ j.I) :
      Gr.pd i (fun v => projectedFrameState α P p F j.x j.c v (j.I.erase i)) j.v =
        frameInr (frameProjection α P p (fun g => Gr.pd i (fun v => F j.x g v (j.I.erase i)) j.v) j.c) := by
    obtain ⟨M,hM⟩ := hM i hi
    obtain ⟨N,hN⟩ := hD i hi
    let f (s : ℝ) (g : G) := F j.x g (update j.v i s) (j.I.erase i)
    let f' (s : ℝ) (g : G) := Gr.pd i (fun v => F j.x g v (j.I.erase i)) (update j.v i s)
    have hF' : Continuous (f' (j.v i)) := by simpa only [f',update_eq_self] using hpd i hi
    have hder (s : ℝ) (g : G) : HasDerivAt (fun t => f t g) (f' s g) s := by
      simpa only [f,f',Gr.pd,update_idem,update_self] using (hd i hi s g).hasDerivAt
    have h := hasDerivAt_frameProjection α P p f f' j.c (j.v i) (fun s => hF _ _) hF' hder hM hN
    have hh := (frameInr (V := V)).hasFDerivAt.comp_hasDerivAt (j.v i) h
    simpa only [Gr.pd,projectedFrameState,Gr.mk_apply,f,f',update_eq_self] using hh.deriv
  rw [cov,Gr.add_apply,d_apply,Conn.liftForm,Conn.form,mapHom_oneForm,oneForm_mul_apply]
  congr 1
  · exact Finset.sum_congr rfl fun i hi => congrArg (((-1:ℤ)^(j.I.filter (· < i)).card) • ·) (hcommute i hi)
  · simp only [projectedFrameState,Gr.mk_apply,← Algebra.smul_def,map_smul]

theorem haarAdvance_eq_projectedFrameState (p : B) (C : Conn G) (F : State G D) (L : ℝ)
    (hm : ∀ x v I, Continuous fun g => frameSnd (F.segment C L x g v I))
    (hB : ∀ x v I, ∃ M, ∀ g, ‖frameSnd (F.segment C L x g v I)‖ ≤ M) :
    let J : State G V := fun x g v => ⟨fun I => if 1 ∈ I then 0 else frameSnd (F.segment C L x g v I)⟩
    haarAdvance C nextFrame (frameStateFamilyWeight α P p) F L = projectedFrameState α P p J := by
  dsimp only
  funext x c v
  ext I
  by_cases hi : 1 ∈ I
  · simp only [haarAdvance,projectedFrameState,Gr.mk_apply,ite_eq_left hi,frameProjection_zero,map_zero]
  · obtain ⟨M,hM⟩ := hB x v I
    have hI := integrable_taggedFrameDensity α P p (hm x v I) hM c
    simp only [haarAdvance,projectedFrameState,Gr.mk_apply,ite_eq_right hi,frameStateFamilyWeight,frameStateWeight,frameProjection]
    exact frameInr.integral_comp_comm hI

theorem haarAdvance_haarCorner (p : B) (hp : p*p=p) (C : Conn G) (F : State G D) (L : ℝ)
    (hm : ∀ x v I, Continuous fun g => frameSnd (F.segment C L x g v I))
    (hB : ∀ x v I, ∃ M, ∀ g, ‖frameSnd (F.segment C L x g v I)‖ ≤ M) :
    HaarCorner nextFrame (frameStateFamilyWeight α P p)
      (haarAdvance C nextFrame (frameStateFamilyWeight α P p) F L) := by
  rw [haarAdvance_eq_projectedFrameState α P p C F L hm hB]
  apply projectedFrameState_haarCorner α P p hp
  · intro x v I
    simp only [Gr.mk_apply]
    by_cases hi : 1 ∈ I
    · simpa only [ite_eq_left hi] using (continuous_const : Continuous (fun _ : G => (0:V)))
    · simpa only [ite_eq_right hi] using hm x v I
  · intro x v I
    simp only [Gr.mk_apply]
    by_cases hi : 1 ∈ I
    · exact ⟨0,fun _ => by simp only [ite_eq_left hi,norm_zero,le_refl]⟩
    · simpa only [ite_eq_right hi] using hB x v I

theorem haarAdvance_corner (p : B) (hp : p*p=p) (C : Conn G) (F : State G D) (L : ℝ)
    (hm : ∀ x v I, Continuous fun g => frameSnd (F.segment C L x g v I))
    (hB : ∀ x v I, ∃ M, ∀ g, ‖frameSnd (F.segment C L x g v I)‖ ≤ M) (j : Row G) :
    let Q := haarAdvance C nextFrame (frameStateFamilyWeight α P p) F L
    Integrable (fun g => frameStateWeight α P p j.c g (Q j.x (nextFrame j.c g) j.v j.I)) (HaarLabel.measure μ) ∧
      (∫ g, frameStateWeight α P p j.c g (Q j.x (nextFrame j.c g) j.v j.I) ∂HaarLabel.measure μ) = Q.read j :=
  haarAdvance_haarCorner α P p hp C F L hm hB j.x j.c j.v j.I

structure AdmissibleFrameState (p : B) (F : State G D) : Prop where
  smooth : SmoothState F
  supported : Supported F
  faces : Faces F
  continuous : ContinuousPathState F
  corner : HaarCorner nextFrame (frameStateFamilyWeight α P p) F

namespace AdmissibleFrameState

variable {α P} {p : (BanachUnitization 𝕜 (HaarCrossedProduct α μ))} {F : State G (TrivSqZeroExt ℝ V)} {L : ℝ} {C : Conn G}
  {X : Type} [TopologicalSpace X] [DiscreteTopology X] [MulAction G X] [ContinuousSMul G X] {o : X}
  (h : AdmissibleFrameState α P p F)

theorem restart : AdmissibleFrameState α P p F.restart :=
  ⟨h.smooth.restart h.supported,h.supported.restart,h.faces.restart h.supported,
    h.continuous.restart h.supported,h.corner.restart⟩

theorem diff (hC : C.RespectsCosetLabels o) (hp : C.FinitePatterns) :
    AdmissibleFrameState α P p (F.diff C) :=
  ⟨h.smooth.diff hp,h.supported.diff C,h.faces.diff h.smooth C,
    h.continuous.diff hC h.supported h.smooth,h.corner.diff h.smooth C⟩

private theorem segment_measurable (hC : C.RespectsCosetLabels o) :
    ∀ x c v I, StronglyMeasurable fun g => F.segment C L x (nextFrame c g) v I :=
  fun x c v I => h.continuous.segment_stronglyMeasurable hC
    (fun c => (continuous_nextFrame c).comp_stronglyMeasurable HaarLabel.stronglyMeasurable_id) x c v I L

theorem advance (hC : C.RespectsCosetLabels o) (hp : C.FinitePatterns) (hid : p*p = p) (hL : TopCut F L) :
    AdmissibleFrameState α P p (haarAdvance C nextFrame (frameStateFamilyWeight α P p) F L) := by
  have hm := h.segment_measurable (L := L) hC
  refine ⟨smooth_haarAdvance h.smooth hp hm,supported_haarAdvance h.supported,
    faces_haarAdvance h.faces h.smooth hp hL hm,?_,?_⟩
  · apply h.continuous.haarAdvance hC h.smooth h.supported hp
      (fun _ => continuous_id.mul continuous_const)
      (fun c => (continuous_nextFrame c).comp_stronglyMeasurable HaarLabel.stronglyMeasurable_id)
    · intro t
      exact (frameStateWeight α P p 1 t).continuous.comp continuous_snd
    · exact fun t => ‖taggedCoefficient α p t‖
    · exact (integrable_taggedCoefficient α p).norm
    · exact (frameStateFamilyWeight α P p).op_norm_le
  · refine haarAdvance_haarCorner α P p hid C F L (fun x v I => ?_) (fun x v I => ?_)
    · exact frameSnd.continuous.comp (h.continuous.segment hC (fun _ : G => x) id (fun _ => v)
        x.tame.toFinset (fun _ i hi => x.tame.mem_toFinset.mpr hi) (fun _ => continuous_const)
        continuous_id (fun _ => continuous_const) L I)
    · obtain ⟨M,hM⟩ := (h.smooth.fixed_segment hp x L I).bound v
      exact ⟨‖frameSnd (V := V)‖*M,fun g => (frameSnd.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (hM g) (norm_nonneg _))⟩

theorem test (hC : C.RespectsCosetLabels o) (hp : C.FinitePatterns) (hL : TopCut F L) :
    HaarPathTest C (HaarLabel.measure μ) nextFrame (frameStateFamilyWeight α P p).act F L
      F.read (F.diff C).read (haarAdvance C nextFrame (frameStateFamilyWeight α P p) F L).read :=
  haarPathTest_of_smoothState h.smooth h.supported hp hL (h.segment_measurable hC)
    (fun j => h.corner j.x j.c j.v j.I) (fun j g => h.faces.seam h.supported j (nextFrame j.c g))

theorem stable (hC : C.RespectsCosetLabels o) (hp : C.FinitePatterns) (hid : p*p = p) (hL : TopCut F L) :
    HaarPathStable C (HaarLabel.measure μ) nextFrame (frameStateFamilyWeight α P p).act F.read := by
  let U := {q : State G D × ℝ // AdmissibleFrameState α P p q.1 ∧ TopCut q.1 q.2}
  let step : Option Bool → U → U
    | none, u => ⟨(u.val.1.restart,3),u.property.1.restart,restart_top _⟩
    | some false, u => ⟨(u.val.1.diff C,u.val.2+1),u.property.1.diff hC hp,u.property.2.diff C⟩
    | some true, u => ⟨(haarAdvance C nextFrame (frameStateFamilyWeight α P p) u.val.1 u.val.2,u.val.2),
        u.property.1.advance hC hp hid u.property.2,u.property.2.haarAdvance⟩
  let start : U := ⟨(F,L),h,hL⟩
  refine ⟨fun w => (w.foldr step start).val.1.read,rfl,fun w => ?_⟩
  let u := w.foldr step start
  exact ⟨u.val.1,u.val.2,u.property.1.test hC hp u.property.2,u.property.1.supported.reset⟩

end AdmissibleFrameState

def projectedScalarState (p : B) (F : State G ℝ) (u : V) : State G D :=
  projectedFrameState α P p (fun x c v => ⟨fun I => F x c v I • u⟩)

theorem projectedScalarState_topCut (p : B) {F : State G ℝ} {L : ℝ} (u : V)
    (hL : TopCut F L) : TopCut (projectedScalarState α P p F u) L := by
  intro x c v hv
  ext I
  simp only [projectedScalarState,projectedFrameState,Gr.mk_apply,frameProjection,hL x _ v hv,
    Gr.zero_apply,zero_smul,map_zero,integral_zero]

theorem projectedScalarState_admissible (p : B) (hp : p*p=p) (F : State G ℝ) (u : V)
    (hs : SmoothState F) (hS : Supported F) (hface : Faces F) (hc : ContinuousPathState F) :
    AdmissibleFrameState α P p (projectedScalarState α P p F u) := by
  let f (x : History G) (v : ℤ → ℝ) (I : Finset ℤ) (c : G) := F x c v I • u
  let L := (ContinuousLinearMap.id ℝ ℝ).smulRight u
  have hf (x : History G) (v : ℤ → ℝ) (I : Finset ℤ) : Continuous (f x v I) :=
    (hc (fun _ : G => x) id (fun _ => v) x.tame.toFinset
      (fun _ i hi => x.tame.mem_toFinset.mpr hi) (fun _ => continuous_const)
      continuous_id (fun _ => continuous_const) I).smul continuous_const
  have hb (x : History G) (v : ℤ → ℝ) (I : Finset ℤ) : ∃ M, ∀ g, ‖f x v I g‖ ≤ M := by
    obtain ⟨M,hM⟩ := (hs.fixed x I).bound v
    refine ⟨M*‖u‖,fun g => ?_⟩
    exact (norm_smul _ _).trans_le (mul_le_mul_of_nonneg_right (hM g) (norm_nonneg _))
  refine ⟨⟨?_⟩,?_,?_,?_,projectedFrameState_haarCorner α P p hp _ hf hb⟩
  · intro T x c s hx I
    have hsm : SmoothFamily (fun (q : T × G) v => F (x q.1) q.2 v I) :=
      hs.family (x ∘ Prod.fst) Prod.snd s (fun q => hx q.1) I
    have hsm' := smoothFamily_mapContinuousLinear L hsm
    exact smoothFamily_mapContinuousLinear frameInr
      (smooth_frameProjection_family α P p c (fun q v => L (F (x q.1) q.2 v I)) hsm' (fun v t => hf (x t) v I))
  · intro x c
    constructor
    · intro v v' he
      ext I
      simp only [projectedScalarState,projectedFrameState,Gr.mk_apply,(hS x _).eq v v' he]
    · intro v I i hi hnot
      simp only [projectedScalarState,projectedFrameState,Gr.mk_apply,frameProjection,
        (hS x _).zero v I i hi hnot,zero_smul,map_zero,integral_zero]
  · intro x y k h c v hv I hI
    let S := (collapse k).lifts I
    have hint (J : Finset ℤ) (_ : J ∈ S) :=
      integrable_taggedFrameDensity α P p (hf y (v ∘ collapse k) J) (hb y (v ∘ collapse k) J).choose_spec c
    simp only [projectedScalarState,projectedFrameState,pull,push_apply,Gr.mk_apply,← map_sum,frameProjection]
    congr 1
    rw [← integral_finsetSum S hint]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    simp only [← map_sum,← Finset.sum_smul]
    exact congrArg (fun r : ℝ => P.homogeneous (HaarLabel.groupValue t) (taggedCoefficient α p t) (r • u))
      (hface h (nextFrame c t) v hv I hI)
  · intro T _ _ x c v s hx hc₁ hc₂ hv I
    let S := insert (0:ℤ) s
    let v' (t : T) (i : S) := v t i.val
    have hv' : Continuous v' := continuous_pi fun i => hv i.val
    have hS' (t : T) : (x t).cuts ⊆ S := fun i hi =>
      Finset.mem_insert.mpr ((History.mem_cuts.mp hi).imp_right (hx t i))
    have hsm : SmoothFamily (fun (q : T × G) v => F (x q.1) q.2 v I) :=
      hs.family (x ∘ Prod.fst) Prod.snd s (fun q => hx q.1) I
    obtain ⟨f',hf',he⟩ := hsm.run (updateFinset (fun _ => 0) S) (Gr.contDiff_updateFinset_apply S _)
    have he' (t : T) (g : G) : F (x t) g (v t) I = atLabel (t,g) (f' (v' t)) := by
      rw [he]
      apply congrArg (fun q : Gr ℝ => q I)
      exact (hS (x t) g).eq _ _ fun i hi => by simp [updateFinset,hS' t hi,v']
    simp only [projectedScalarState,projectedFrameState,Gr.mk_apply]
    apply frameInr.continuous.comp
    change Continuous fun t => frameProjection α P p (f (x t) (v t) I) (c t)
    rw [continuous_iff_continuousAt]
    intro t₀
    let B₀ := ‖f' (v' t₀)‖+1
    have hB₀ : ∀ᶠ t in 𝓝 t₀, ∀ g, ‖f (x t) (v t) I g‖ ≤ B₀*‖u‖ := by
      filter_upwards [((hf'.continuous.comp hv').norm.continuousAt.eventually
        (gt_mem_nhds (lt_add_one ‖f' (v' t₀)‖)))] with t ht g
      have hle : ‖F (x t) g (v t) I‖ ≤ B₀ := by
        rw [he' t g]
        exact (BoundedContinuousFunction.norm_coe_le_norm _ _).trans ht.le
      exact (norm_smul _ _).trans_le (mul_le_mul_of_nonneg_right hle (norm_nonneg _))
    unfold frameProjection
    apply continuousAt_of_dominated (bound := fun g => ‖taggedCoefficient α p g‖*(B₀*‖u‖))
      (Eventually.of_forall fun t => (integrable_taggedFrameDensity α P p (hf _ _ _) (hb _ _ _).choose_spec (c t)).aestronglyMeasurable)
    · filter_upwards [hB₀] with t ht
      refine ae_of_all _ fun g => ?_
      exact ((P.homogeneous _ _).le_opNorm _).trans
        (mul_le_mul (P.homogeneous_bound _ _) (ht (nextFrame (c t) g)) (norm_nonneg _) (norm_nonneg _))
    · exact (integrable_taggedCoefficient α p).norm.mul_const _
    · refine ae_of_all _ fun g => ?_
      have hnext : Continuous fun t => nextFrame (c t) g := hc₂.mul continuous_const
      have hinput := hc x (fun t => nextFrame (c t) g) v s hx hc₁ hnext hv I
      exact ((P.homogeneous (HaarLabel.groupValue g) (taggedCoefficient α p g)).continuous.comp
        (hinput.smul continuous_const)).continuousAt

end Bost.LocallyCompact.HaarWords
