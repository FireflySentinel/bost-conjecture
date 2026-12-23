module

public import Bost.LocallyCompact.HaarCylinderPolynomial
public import Bost.LocallyCompact.HaarReadoutExterior

@[expose] public section

noncomputable section
open Set MeasureTheory Bost.An Bost.An.Ops Bost.An.Cn
open scoped ContDiff BoundedContinuousFunction

namespace Bost.LocallyCompact

open Timeline

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace X] [DiscreteTopology X] [MulAction G X] [ContinuousSMul G X] [DecidableEq X]

def windowWedgeState {d : ℕ} (φ : Fin d → ℝ → ℝ) (a : Fin d → X) (o : X) : State G ℝ :=
  fun x c v => (List.ofFn fun j => Gr.d (cosetCylinderState (cylinderPrimitive (φ j)) o (a j) x c) v).prod

omit [DecidableEq X] in
theorem scalarChartTest_windowWedge {d : ℕ} (φ : Fin d → ℝ → ℝ) (a : Fin d → X) (o : X)
    (hφ : ∀ j, ContDiff ℝ ∞ (φ j)) : ScalarChartTest (windowWedgeState (G := G) φ a o) := by
  let F : Fin d → State G ℝ := fun j x c => Gr.d (cosetCylinderState (cylinderPrimitive (φ j)) o (a j) x c)
  have hF (j : Fin d) : ScalarChartTest (F j) :=
    (scalarChartTest_cylinder (contDiff_cylinderPrimitive (hφ j)) (cylinderPrimitive_zero _) o (a j)).exterior
  unfold windowWedgeState
  simpa only [List.map_ofFn,Function.comp_def,id_eq,F] using scalarChartTest_prod F hF (List.ofFn id)

omit [TopologicalSpace G] in
omit [IsTopologicalGroup G] in
theorem RecentScalarTest.prod {ι : Type*} (F : ι → State G ℝ) (hF : ∀ j, RecentScalarTest (F j))
    (l : List ι) : RecentScalarTest (fun x c v => (l.map fun j => F j x c v).prod) := by
  induction l with
  | nil => simpa only [List.map_nil,List.prod_nil,Gr.one_eq_scalar] using (RecentScalarTest.const (G := G) 1)
  | cons j js ih => simpa only [List.map_cons,List.prod_cons] using (hF j).mul ih

omit [TopologicalSpace G] in
omit [IsTopologicalGroup G] [TopologicalSpace X] [DiscreteTopology X] [ContinuousSMul G X] in
omit [DecidableEq X] in
theorem recentScalarTest_windowWedge {d : ℕ} (φ : Fin d → ℝ → ℝ) (a : Fin d → X) (o : X)
    (hφ : ∀ j, Continuous (φ j)) (hφs : ∀ j, Function.support (φ j) ⊆ Ioo (-1:ℝ) 0) :
    RecentScalarTest (windowWedgeState (G := G) φ a o) := by
  let F : Fin d → State G ℝ := fun j x c => Gr.d (cosetCylinderState (cylinderPrimitive (φ j)) o (a j) x c)
  have hF (j : Fin d) : RecentScalarTest (F j) :=
    recentScalarTest_dCylinder_of_support _ (fun s => (hasDerivAt_cylinderPrimitive (hφ j) s).differentiableAt)
      (support_deriv_cylinderPrimitive (hφ j) (hφs j)) o (a j)
  unfold windowWedgeState
  simpa only [List.map_ofFn,Function.comp_def,id_eq,F] using RecentScalarTest.prod F hF (List.ofFn id)

private theorem prod_oneForm_zero_of_card_ne {d : ℕ} (f : Fin d → ℤ → ℝ)
    (I : Finset ℤ) (hI : I.card ≠ d) : (List.ofFn fun j => Gr.oneForm (f j)).prod I = 0 := by
  induction d generalizing I with
  | zero =>
    have h : I ≠ ∅ := fun he => hI (Finset.card_eq_zero.mpr he)
    simp only [List.ofFn_zero,List.prod_nil,Gr.one_apply,ite_eq_right h]
  | succ d ih =>
    rw [List.ofFn_succ,List.prod_cons,Gr.mul_apply]
    refine Finset.sum_eq_zero fun J hJ => ?_
    by_cases h : J.card = 1
    · have he := Finset.card_sdiff_add_card_eq_card (Finset.mem_powerset.mp hJ)
      have h' : (I \ J).card ≠ d := by omega
      rw [ih (fun j => f j.succ) _ h',mul_zero,smul_zero]
    · rw [Gr.oneForm_of_card_ne _ h,zero_mul,smul_zero]

omit [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace X] [DiscreteTopology X]
    [ContinuousSMul G X] in
theorem windowWedgeState_windowRow {d : ℕ} (φ : Fin d → ℝ → ℝ) (a : Fin d → X)
    (hφ : ∀ j, Continuous (φ j)) (o : X) (w : ReducedWindow o) (J : Finset ℕ)
    (hJ : J ⊆ Finset.range w.val.2.1) (lift : X → G) (hLift : ∀ x, lift x • o = x) :
    let r := windowRow o w J hJ lift
    windowWedgeState φ a o r.x r.c r.v r.I = windowExterior φ a (w.val,J) := by
  intro r
  let move := fun j : ℕ => (j:ℤ)-(w.val.2.1:ℤ)
  have hI : r.I = J.image move := rfl
  have hC : r.I.card = J.card := by
    rw [hI,Finset.card_image_of_injective]
    intro i j h
    dsimp only [move] at h
    omega
  have hOld (i : ℤ) (hi : i ∈ r.I) : i ≠ 0 := by
    rw [hI] at hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
    have hj' := Finset.mem_range.mp (hJ hj)
    dsimp only [move]
    omega
  by_cases hJd : J.card = d
  · let jd := J.orderEmbOfFin hJd
    have hId := hC.trans hJd
    have he : (r.I.orderEmbOfFin hId : Fin d → ℤ) = fun j => move (jd j) := by
      symm
      apply Finset.orderEmbOfFin_unique hId (fun i => ?_) (fun i j hij => ?_)
      · rw [hI]
        exact Finset.mem_image_of_mem _ (J.orderEmbOfFin_mem hJd i)
      · have h := (J.orderEmbOfFin hJd).strictMono hij
        dsimp only [move,jd]
        exact sub_lt_sub_right (by exact_mod_cast h) _
    rw [windowWedgeState,dCylinderWedge_entry _ (fun j s => (hasDerivAt_cylinderPrimitive (hφ j) s).differentiableAt)
      o a r.x r.c r.v r.I hId hOld,windowExterior,dite_eq_left hJd]
    congr 1
    ext i j
    have hj := Finset.mem_range.mp (hJ (J.orderEmbOfFin_mem hJd j))
    obtain ⟨ht,hb,ha⟩ := windowRow_cut o w J hJ lift hLift (jd j) hj
    change r.v (move (jd j)) = _ at ht
    change r.x.b (move (jd j)) • o = _ at hb
    change r.x.b (move (jd j)+1) • o = _ at ha
    simp only [Matrix.of_apply,he,ht,show r.v 0 = 0 from windowRow_zero o w J hJ lift,zero_sub,deriv_cylinderPrimitive (hφ i),neg_neg,
      windowCutDerivative,cosetIndicator,show r.c = 1 from rfl,inv_one,one_mul,hb,ha,jd]
  · rw [windowExterior,dite_eq_right hJd]
    have hId : r.I.card ≠ d := by rwa [hC]
    have he (j : Fin d) : Gr.d (cosetCylinderState (cylinderPrimitive (φ j)) o (a j) r.x r.c) r.v =
      Gr.oneForm (fun i => Gr.pd i (cosetHistoryAverage (cylinderPrimitive (φ j)) o (a j) r.x r.c) r.v) := Gr.d_scalar _ _
    simp only [windowWedgeState,he]
    exact prod_oneForm_zero_of_card_ne _ r.I hId

omit [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace X] [DiscreteTopology X] [ContinuousSMul G X] in
theorem windowWedgeState_reduced {d : ℕ} (φ : Fin d → ℝ → ℝ) (a : Fin d → X) (o : X)
    (hφ : ∀ j, Continuous (φ j)) (hφs : ∀ j, Function.support (φ j) ⊆ Ioo (-1:ℝ) 0)
    (x : History G) (c : G) (v : ℤ → ℝ) (I : Finset ℤ)
    (hOld : ∀ i ∈ I, i ≠ 0) (hv : StrictMonoOn (fun i => v i-v 0) I)
    (p : Timeline X) (hp : p.cuts.Pairwise fun e f => e.1 < f.1)
    (hcut : ∀ i ∈ I, (v i-v 0,c⁻¹ • (x.b i • o),c⁻¹ • (x.b (i+1) • o)) ∈ cutLabels p.initial p.cuts) :
    let w := windowCoordinates o (reduceWindow (-1) 0 p)
    let J := windowMarks I (fun i => v i-v 0) w
    windowWedgeState φ a o x c v I =
      if J.card = I.card then windowExterior φ a (w,J) else 0 := by
  intro w J
  by_cases hI : I.card = d
  · have he := HaarWords.dCylinderWedge_reducedReadout (fun j => cylinderPrimitive (φ j))
      (fun j s => (hasDerivAt_cylinderPrimitive (hφ j) s).differentiableAt)
      (fun j => support_deriv_cylinderPrimitive (hφ j) (hφs j)) o a x c v I hI hOld hv p hp hcut
    simp only [deriv_cylinderPrimitive (hφ _),neg_neg] at he
    rw [show windowWedgeState φ a o x c v I = windowExterior φ a (w,J) from he]
    by_cases hJ : J.card = I.card
    · rw [ite_eq_left hJ]
    · have hJd : J.card ≠ d := by rwa [hI] at hJ
      rw [ite_eq_right hJ,windowExterior,dite_eq_right hJd]
  · have hz : windowWedgeState φ a o x c v I = 0 := by
      have he (j : Fin d) : Gr.d (cosetCylinderState (cylinderPrimitive (φ j)) o (a j) x c) v =
        Gr.oneForm (fun i => Gr.pd i (cosetHistoryAverage (cylinderPrimitive (φ j)) o (a j) x c) v) := Gr.d_scalar _ _
      simp only [windowWedgeState,he]
      exact prod_oneForm_zero_of_card_ne _ I hI
    rw [hz]
    by_cases hJ : J.card = I.card
    · have hJd : J.card ≠ d := fun he => hI (hJ.symm.trans he)
      rw [ite_eq_left hJ,windowExterior,dite_eq_right hJd]
    · rw [ite_eq_right hJ]

variable [MeasurableSpace X] [MeasurableSingletonClass X] [Countable X]

omit [MeasurableSpace X] [MeasurableSingletonClass X] in
omit [Countable X] in
theorem exists_markedWindowTest {d : ℕ} (φ : Fin d → ℝ → ℝ) (a : Fin d → X) (o : X)
    (hφ : ∀ j, ContDiff ℝ ∞ (φ j)) (hφs : ∀ j, Function.support (φ j) ⊆ Ioo (-1:ℝ) 0)
    (lift : X → G) (hLift : ∀ x, lift x • o = x)
    (f : CylinderCoordinates (WindowCylinderIndex X) →ᵇ ℝ)
    (hf : f ∈ cylinderPolynomials (WindowCylinderIndex X)) :
    ∃ F : State G ℝ, ScalarChartTest F ∧ RecentScalarTest F ∧
      ∀ (w : ReducedWindow o) (J : Finset ℕ) (hJ : J ⊆ Finset.range w.val.2.1),
        let r := windowRow o w J hJ lift
        F r.x r.c r.v r.I = f (normalizedCylinderCoordinates w.val) * windowExterior φ a (w.val,J) := by
  obtain ⟨Q,hQ,hR,hval⟩ := exists_windowChartPolynomial o lift hLift f hf
  let F := windowWedgeState (G := G) φ a o
  refine ⟨fun x c v => Q x c v*F x c v,hQ.mul (scalarChartTest_windowWedge φ a o hφ),
    hR.mul (recentScalarTest_windowWedge φ a o (fun j => (hφ j).continuous) hφs),?_⟩
  intro w J hJ r
  change (Q r.x r.c r.v * F r.x r.c r.v) r.I = _
  have h := hval w J hJ
  change Q r.x r.c r.v = _ at h
  rw [h,Gr.scalar_mul_apply]
  rw [show F r.x r.c r.v r.I = _ from windowWedgeState_windowRow φ a (fun j => (hφ j).continuous) o w J hJ lift hLift]

omit [Countable X] in
omit [MeasurableSpace X] [MeasurableSingletonClass X] in
theorem exists_terminalWindowChartPolynomial {Z : Type*} (o : X)
    (x : Z → History G) (c : Z → G) (v : Z → ℤ → ℝ) (p : Z → Timeline X)
    (hp : ∀ z, (p z).cuts.Pairwise fun e f => e.1 < f.1)
    (hprofile : ∀ z a, ∀ᵐ t ∂volume, t ∈ Ioo (-1:ℝ) 0 →
      ev (cosetIndicator o a (c z)) (stepP (v z) (x z).b (v z 0) t) = labelTest a ((p z).sample t))
    (f : CylinderCoordinates (WindowCylinderIndex X) →ᵇ ℝ)
    (hf : f ∈ cylinderPolynomials (WindowCylinderIndex X)) :
    ∃ F : State G ℝ, ScalarChartTest F ∧ RecentScalarTest F ∧ ∀ z,
      F (x z) (c z) (v z) = Gr.scalar
        (f (normalizedCylinderCoordinates (windowCoordinates o (reduceWindow (-1) 0 (p z))))) := by
  let w (z : Z) := windowCoordinates o (reduceWindow (-1) 0 (p z))
  apply exists_scalarChartPolynomial x c v (fun z => normalizedCylinderCoordinates (w z)) _ f hf
  intro j
  let φ := rationalCylinderBump j.2.val.1 j.2.val.2
  let b := (∫ t, ‖φ t‖)+1
  let Q := bumpCylinderState (G := G) φ o j.1
  have hφ : ContDiff ℝ ∞ φ := contDiff_rationalCylinderBump _ _
  have hφi : Integrable φ := integrable_rationalCylinderBump _ _
  refine ⟨fun x c v => b⁻¹ • Q x c v,(scalarChartTest_bumpCylinder hφ o j.1).const_smul _,
    (recentScalarTest_bumpCylinder φ o j.1).const_smul _,fun z => ?_⟩
  have hprof : ∀ᵐ t ∂volume, t ∈ Ioo (-1:ℝ) 0 →
      ev (cosetIndicator o j.1 (c z)) (stepP (v z) (x z).b (v z 0) t) =
        labelTest j.1 ((reduceWindow (-1) 0 (p z)).sample t) := by
    refine (hprofile z j.1).mono fun t ht h => (ht h).trans ?_
    exact congrArg (labelTest j.1)
      (sample_reduceWindowCuts (-1) 0 (p z).initial (p z).cuts ((hp z).imp fun e => e.le) h.1.le h.2).symm
  change b⁻¹ • Q (x z) (c z) (v z) = _
  rw [show Q (x z) (c z) (v z) = Gr.scalar (pathCylinder φ j.1 (reduceWindow (-1) 0 (p z))) from
    bumpCylinderState_eq_pathCylinder_ae φ hφi ((subset_tsupport _).trans j.2.property) o j.1 (x z) (c z) (v z) _ hprof]
  ext E
  simp only [Gr.smul_apply,Gr.scalar_apply,normalizedCylinderCoordinates,w,decodeWindow_windowCoordinates,φ,b,smul_eq_mul]
  split_ifs <;> ring

omit [Countable X] in
omit [MeasurableSpace X] [MeasurableSingletonClass X] in
theorem exists_terminalMarkedWindowTest {Z : Type*} {d : ℕ} (φ : Fin d → ℝ → ℝ) (a : Fin d → X) (o : X)
    (hφ : ∀ j, ContDiff ℝ ∞ (φ j)) (hφs : ∀ j, Function.support (φ j) ⊆ Ioo (-1:ℝ) 0)
    (x : Z → History G) (c : Z → G) (v : Z → ℤ → ℝ) (I : Z → Finset ℤ) (p : Z → Timeline X)
    (hp : ∀ z, (p z).cuts.Pairwise fun e f => e.1 < f.1)
    (hprofile : ∀ z a, ∀ᵐ t ∂volume, t ∈ Ioo (-1:ℝ) 0 →
      ev (cosetIndicator o a (c z)) (stepP (v z) (x z).b (v z 0) t) = labelTest a ((p z).sample t))
    (hI : ∀ z i, i ∈ I z → i ≠ 0) (hv : ∀ z, StrictMonoOn (fun i => v z i-v z 0) (I z))
    (hcut : ∀ z i, i ∈ I z →
      (v z i-v z 0,(c z)⁻¹ • ((x z).b i • o),(c z)⁻¹ • ((x z).b (i+1) • o)) ∈ cutLabels (p z).initial (p z).cuts)
    (f : CylinderCoordinates (WindowCylinderIndex X) →ᵇ ℝ)
    (hf : f ∈ cylinderPolynomials (WindowCylinderIndex X)) :
    ∃ F : State G ℝ, ScalarChartTest F ∧ RecentScalarTest F ∧ ∀ z,
      let w := windowCoordinates o (reduceWindow (-1) 0 (p z))
      let J := windowMarks (I z) (fun i => v z i-v z 0) w
      F (x z) (c z) (v z) (I z) = if J.card = (I z).card then
        f (normalizedCylinderCoordinates w) * windowExterior φ a (w,J) else 0 := by
  obtain ⟨Q,hQ,hR,hval⟩ := exists_terminalWindowChartPolynomial o x c v p hp hprofile f hf
  let F := windowWedgeState (G := G) φ a o
  refine ⟨fun x c v => Q x c v*F x c v,hQ.mul (scalarChartTest_windowWedge φ a o hφ),
    hR.mul (recentScalarTest_windowWedge φ a o (fun j => (hφ j).continuous) hφs),?_⟩
  intro z w J
  change (Q (x z) (c z) (v z) * F (x z) (c z) (v z)) (I z) = _
  rw [hval z,Gr.scalar_mul_apply]
  have he := windowWedgeState_reduced φ a o (fun j => (hφ j).continuous) hφs (x z) (c z) (v z) (I z)
    (hI z) (hv z) (p z) (hp z) (hcut z)
  change F (x z) (c z) (v z) (I z) = _ at he
  rw [he]
  split_ifs <;> first | rfl | simp only [mul_zero]

structure TerminalWindowChart (o : X) where
  history : History G
  frame : G
  clock : ℤ → ℝ
  marks : Finset ℤ
  timeline : Timeline X
  ordered : timeline.cuts.Pairwise fun e f => e.1 < f.1
  profile (a : X) : ∀ᵐ t ∂volume, t ∈ Ioo (-1:ℝ) 0 →
    ev (cosetIndicator o a frame) (stepP clock history.b (clock 0) t) = labelTest a (timeline.sample t)
  negative (i : ℤ) : i ∈ marks → i ≠ 0
  orderedMarks : StrictMonoOn (fun i => clock i-clock 0) marks
  cut (i : ℤ) : i ∈ marks →
    (clock i-clock 0,frame⁻¹ • (history.b i • o),frame⁻¹ • (history.b (i+1) • o)) ∈
      cutLabels timeline.initial timeline.cuts

namespace TerminalWindowChart

variable {o : X}

def column (x : TerminalWindowChart (G := G) o) : HaarWords.MarkedWindow X :=
  let w := windowCoordinates o (reduceWindow (-1) 0 x.timeline)
  (w,windowMarks x.marks (fun i => x.clock i-x.clock 0) w)

end TerminalWindowChart

omit [MeasurableSpace X] [MeasurableSingletonClass X] in
omit [Countable X] in
theorem exists_universalMarkedWindowTest {d : ℕ} (φ : Fin d → ℝ → ℝ) (a : Fin d → X) (o : X)
    (hφ : ∀ j, ContDiff ℝ ∞ (φ j)) (hφs : ∀ j, Function.support (φ j) ⊆ Ioo (-1:ℝ) 0)
    (f : CylinderCoordinates (WindowCylinderIndex X) →ᵇ ℝ)
    (hf : f ∈ cylinderPolynomials (WindowCylinderIndex X)) :
    ∃ F : State G ℝ, ScalarChartTest F ∧ RecentScalarTest F ∧ ∀ z : TerminalWindowChart (G := G) o,
      F z.history z.frame z.clock z.marks = if z.column.2.card = z.marks.card then
        f (normalizedCylinderCoordinates z.column.1) * windowExterior φ a z.column else 0 :=
  exists_terminalMarkedWindowTest φ a o hφ hφs TerminalWindowChart.history TerminalWindowChart.frame
    TerminalWindowChart.clock TerminalWindowChart.marks TerminalWindowChart.timeline TerminalWindowChart.ordered
    TerminalWindowChart.profile TerminalWindowChart.negative TerminalWindowChart.orderedMarks TerminalWindowChart.cut f hf

end Bost.LocallyCompact
