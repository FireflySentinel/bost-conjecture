module

public import Bost.LocallyCompact.HaarScalarTestAlgebra
public import Bost.LocallyCompact.CosetCylinderPrimitive
public import Bost.LocallyCompact.CosetWindowRows
public import Bost.LocallyCompact.KernelMeasureSeparation

@[expose] public section

noncomputable section
open Set MeasureTheory Bost.An Bost.An.Ops Bost.An.Cn
open scoped BoundedContinuousFunction ContDiff

namespace Bost.LocallyCompact

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace X] [DiscreteTopology X] [MulAction G X] [ContinuousSMul G X]

def bumpCylinderState (φ : ℝ → ℝ) (o a : X) : State G ℝ :=
  fun x c v => cosetCylinderState (Timeline.cylinderPrimitive φ) o a x c v+
    ((∫ t, φ t)-1) • cosetCylinderState (fun _ => 0) o a x c v

theorem scalarChartTest_bumpCylinder {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (o a : X) :
    ScalarChartTest (bumpCylinderState (G := G) φ o a) :=
  (scalarChartTest_cylinder (Timeline.contDiff_cylinderPrimitive hφ)
    (Timeline.cylinderPrimitive_zero φ) o a).add
    ((scalarChartTest_cylinder (E := fun _ => 0) contDiff_const rfl o a).const_smul _)

omit [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace X] [DiscreteTopology X]
    [ContinuousSMul G X] in
theorem recentScalarTest_bumpCylinder (φ : ℝ → ℝ) (o a : X) :
    RecentScalarTest (bumpCylinderState (G := G) φ o a) :=
  (recentScalarTest_cylinder (Timeline.cylinderPrimitive φ) o a).add
    ((recentScalarTest_cylinder (fun _ => 0) o a).const_smul _)

omit [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace X] [DiscreteTopology X] [ContinuousSMul G X] in
theorem bumpCylinderState_chart (φ : ℝ → ℝ) (o a : X) (x : History G) (c : G) (v : ℤ → ℝ)
    (s : Finset ℤ) (hs : ∀ i, x.b i ≠ x.b (i+1) → i ∈ s) :
    bumpCylinderState φ o a x c v = Gr.scalar
      ((∫ t, φ t) * cosetIndicator o a c (bL x.b) - ∑ i ∈ s,
        Timeline.cylinderPrimitive φ (v 0-v i)*(cosetIndicator o a c (x.b i)-cosetIndicator o a c (x.b (i+1)))) := by
  ext I
  change (Gr.scalar (cosetHistoryAverage (Timeline.cylinderPrimitive φ) o a x c v) +
    ((∫ t, φ t)-1) • Gr.scalar (cosetHistoryAverage (fun _ => 0) o a x c v)) I = _
  rw [cosetHistoryAverage_chart _ _ _ _ _ _ s hs,cosetHistoryAverage_chart _ _ _ _ _ _ s hs]
  simp only [zero_mul,Finset.sum_const_zero,sub_zero,Gr.add_apply,Gr.smul_apply,Gr.scalar_apply,smul_eq_mul]
  split_ifs <;> ring

open Timeline

variable [DecidableEq X]

omit [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace X] [DiscreteTopology X]
    [ContinuousSMul G X] in
omit [DecidableEq X] in
theorem bumpCylinderState_eq_stepIntegral (φ : ℝ → ℝ) (hφ : Integrable φ)
    (hSupp : Function.support φ ⊆ Ioo (-1:ℝ) 0) (o a : X) (x : History G) (c : G) (v : ℤ → ℝ) :
    bumpCylinderState φ o a x c v = Gr.scalar
      (∫ t, φ t*ev (cosetIndicator o a c) (stepP v x.b (v 0) t)) := by
  let s := x.tame.toFinset
  let A := fun i : ℤ => cosetIndicator o a c (x.b i)-cosetIndicator o a c (x.b (i+1))
  have hs (i : ℤ) (hi : x.b i ≠ x.b (i+1)) : i ∈ s := x.tame.mem_toFinset.mpr hi
  rw [bumpCylinderState_chart φ o a x c v s hs]
  apply congrArg Gr.scalar
  have he (i : ℤ) (t : ℝ) : φ t*heav (t-(v i-v 0)) = (Ioi (v i-v 0)).indicator φ t := by
    by_cases h : v i-v 0 < t <;> simp [heav,indicator,sub_pos,h]
  have hd (t : ℝ) : φ t*ev (cosetIndicator o a c) (stepP v x.b (v 0) t) =
      φ t*cosetIndicator o a c (bL x.b)-∑ i ∈ s, ((Ioi (v i-v 0)).indicator φ t)*A i := by
    rw [step_eval x.tame hs,mul_sub,Finset.mul_sum]
    refine congrArg (fun r => φ t*cosetIndicator o a c (bL x.b)-r) (Finset.sum_congr rfl fun i _ => ?_)
    rw [← mul_assoc,he]
  have hI (i : ℤ) (_ : i ∈ s) : Integrable (fun t => ((Ioi (v i-v 0)).indicator φ t)*A i) :=
    (hφ.indicator measurableSet_Ioi).mul_const _
  simp_rw [hd]
  rw [integral_sub (hφ.mul_const _) (integrable_finsetSum s hI),integral_mul_const,integral_finsetSum _ hI]
  refine congrArg (fun r => (∫ t, φ t)*cosetIndicator o a c (bL x.b)-r) (Finset.sum_congr rfl fun i _ => ?_)
  rw [integral_mul_const,integral_indicator measurableSet_Ioi,← integral_Ici_eq_integral_Ioi,
    ← cylinderPrimitive_eq_setIntegral hφ hSupp]
  congr 2
  ring

omit [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace X] [DiscreteTopology X] [ContinuousSMul G X] in
theorem bumpCylinderState_eq_pathCylinder_ae (φ : ℝ → ℝ) (hφ : Integrable φ)
    (hSupp : Function.support φ ⊆ Ioo (-1:ℝ) 0) (o a : X) (x : History G) (c : G) (v : ℤ → ℝ)
    (p : Timeline X) (hp : ∀ᵐ t ∂volume, t ∈ Ioo (-1:ℝ) 0 →
      ev (cosetIndicator o a c) (stepP v x.b (v 0) t) = labelTest a (p.sample t)) :
    bumpCylinderState φ o a x c v = Gr.scalar (pathCylinder φ a p) := by
  rw [bumpCylinderState_eq_stepIntegral φ hφ hSupp, pathCylinder]
  apply congrArg Gr.scalar
  refine integral_congr_ae (hp.mono fun t he => ?_)
  by_cases ht : t ∈ Ioo (-1:ℝ) 0
  · exact congrArg (φ t * ·) (he ht)
  · have hz : φ t = 0 := Function.notMem_support.mp fun h => ht (hSupp h)
    simp only [hz,zero_mul]

omit [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace X] [DiscreteTopology X] [ContinuousSMul G X] in
theorem bumpCylinderState_eq_pathCylinder (φ : ℝ → ℝ) (hφ : Integrable φ)
    (hSupp : Function.support φ ⊆ Ioo (-1:ℝ) 0) (o a : X) (x : History G) (c : G) (v : ℤ → ℝ)
    (p : Timeline X) (hp : ∀ t ∈ Ioo (-1:ℝ) 0,
      ev (cosetIndicator o a c) (stepP v x.b (v 0) t) = labelTest a (p.sample t)) :
    bumpCylinderState φ o a x c v = Gr.scalar (pathCylinder φ a p) :=
  bumpCylinderState_eq_pathCylinder_ae φ hφ hSupp o a x c v p (ae_of_all _ hp)

omit [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace X] [DiscreteTopology X]
    [ContinuousSMul G X] in
theorem bumpCylinderState_windowRow (φ : ℝ → ℝ) (hi : Integrable φ)
    (hs : Function.support φ ⊆ Ioo (-1:ℝ) 0) (o a : X) (w : ReducedWindow o)
    (J : Finset ℕ) (hJ : J ⊆ Finset.range w.val.2.1) (lift : X → G) (hLift : ∀ x, lift x • o = x) :
    let q := windowRow o w J hJ lift
    bumpCylinderState φ o a q.x q.c q.v = Gr.scalar (pathCylinder φ a (decodeWindow w.val)) := by
  intro q
  let n := w.val.2.1
  let s := Finset.Ico (-(n:ℤ)) 0
  have hsupport (i : ℤ) (h : q.x.b i ≠ q.x.b (i+1)) : i ∈ s :=
    Finset.mem_Ico.mpr ((windowRow_jump_iff o w J hJ lift hLift i).mp h)
  have hsorted := (decodeWindow_reduced o w.property).1
  rw [bumpCylinderState_chart φ o a q.x q.c q.v s hsupport,
    pathCylinder_eq_cutLabels hi hs a _ (hsorted.imp fun h => h.le),cutLabels_decodeWindow o w,
    List.map_ofFn,List.sum_ofFn]
  apply congrArg Gr.scalar
  let e : Fin n ≃ ↥s := {
    toFun := fun j => ⟨(j.val:ℤ)-(n:ℤ),Finset.mem_Ico.mpr ⟨by omega,by omega⟩⟩
    invFun := fun i => ⟨(i.val+(n:ℤ)).toNat,by
      have h := Finset.mem_Ico.mp i.property
      omega⟩
    left_inv := by intro j; apply Fin.ext; dsimp only; omega
    right_inv := by
      intro i
      have h := Finset.mem_Ico.mp i.property
      apply Subtype.ext
      dsimp only
      omega }
  have hc : q.c = 1 := rfl
  have hv₀ : q.v 0 = 0 := windowRow_zero o w J hJ lift
  have hinit : bL q.x.b = lift w.val.1 := windowRow_initial o w J hJ lift
  have hterm (j : Fin n) :
      Timeline.cylinderPrimitive φ (q.v 0-q.v (e j).val) *
        (cosetIndicator o a q.c (q.x.b (e j).val)-cosetIndicator o a q.c (q.x.b ((e j).val+1))) =
      -(Timeline.cylinderPrimitive φ (-(w.val.2.2 j.val).1) *
        (labelTest a (afterWindowCut w.val j)-labelTest a (beforeWindowCut w.val j))) := by
    obtain ⟨ht,hb,ha⟩ := windowRow_cut o w J hJ lift hLift j.val j.isLt
    change q.v ((e j).val) = _ at ht
    change q.x.b ((e j).val) • o = _ at hb
    change q.x.b ((e j).val+1) • o = _ at ha
    rw [hv₀,ht,hc,zero_sub]
    simp only [cosetIndicator,labelTest,inv_one,one_mul,hb,ha]
    ring
  rw [hc,hinit]
  change _ - (∑ i ∈ s, _) = _
  rw [← Finset.sum_coe_sort,← e.sum_comp]
  rw [hc] at hterm
  simp only [Function.comp_def]
  simp_rw [hterm]
  simp only [Finset.sum_neg_distrib,cosetIndicator,labelTest,inv_one,one_mul,hLift,
    decodeWindow,sub_neg_eq_add]
  rfl

open BoundedContinuousFunction

variable {ι Z : Type*} [Countable ι]

omit [IsTopologicalGroup G] [Countable ι] in
theorem exists_scalarChartPolynomial
    (history : Z → History G) (frame : Z → G) (clock : Z → ℤ → ℝ)
    (coord : Z → CylinderCoordinates ι)
    (base : ∀ j : ι, ∃ F : State G ℝ, ScalarChartTest F ∧ RecentScalarTest F ∧
      ∀ z, F (history z) (frame z) (clock z) = Gr.scalar ((coord z j).val))
    (f : CylinderCoordinates ι →ᵇ ℝ) (hf : f ∈ cylinderPolynomials ι) :
    ∃ F : State G ℝ, ScalarChartTest F ∧ RecentScalarTest F ∧
      ∀ z, F (history z) (frame z) (clock z) = Gr.scalar (f (coord z)) := by
  unfold cylinderPolynomials at hf
  apply StarAlgebra.adjoin_induction (p := fun f _ => ∃ F : State G ℝ, ScalarChartTest F ∧ RecentScalarTest F ∧
    ∀ z, F (history z) (frame z) (clock z) = Gr.scalar (f (coord z))) _ _ _ _ _ hf
  · rintro g ⟨j,rfl⟩
    exact base j
  · intro r
    exact ⟨fun _ _ _ => Gr.scalar r,ScalarChartTest.const r,RecentScalarTest.const r,fun _ => rfl⟩
  · intro f g _ _ hf hg
    obtain ⟨F,hF,hrF,hvalF⟩ := hf
    obtain ⟨Q,hQ,hrQ,hvalQ⟩ := hg
    refine ⟨fun x c v => F x c v+Q x c v,hF.add hQ,hrF.add hrQ,fun z => ?_⟩
    dsimp only
    rw [hvalF,hvalQ]
    exact (Gr.scalarHom.map_add (f (coord z)) (g (coord z))).symm
  · intro f g _ _ hf hg
    obtain ⟨F,hF,hrF,hvalF⟩ := hf
    obtain ⟨Q,hQ,hrQ,hvalQ⟩ := hg
    refine ⟨fun x c v => F x c v*Q x c v,hF.mul hQ,hrF.mul hrQ,fun z => ?_⟩
    dsimp only
    rw [hvalF,hvalQ]
    exact (Gr.scalarHom.map_mul (f (coord z)) (g (coord z))).symm
  · intro f _ hf
    obtain ⟨F,hF,hR,hval⟩ := hf
    exact ⟨F,hF,hR,fun z => by simpa only [BoundedContinuousFunction.star_apply,star_trivial] using hval z⟩

variable [MeasurableSpace X] [MeasurableSingletonClass X] [Countable X]

omit [Countable X] in
omit [MeasurableSpace X] [MeasurableSingletonClass X] in
theorem exists_windowChartPolynomial (o : X) (lift : X → G) (hLift : ∀ x, lift x • o = x)
    (f : CylinderCoordinates (WindowCylinderIndex X) →ᵇ ℝ)
    (hf : f ∈ cylinderPolynomials (WindowCylinderIndex X)) :
    ∃ F : State G ℝ, ScalarChartTest F ∧ RecentScalarTest F ∧
      ∀ (w : ReducedWindow o) (J : Finset ℕ) (hJ : J ⊆ Finset.range w.val.2.1),
        let r := windowRow o w J hJ lift
        F r.x r.c r.v = Gr.scalar (f (normalizedCylinderCoordinates w.val)) := by
  let row := fun w : ReducedWindow o => windowRow o w ∅ (Finset.empty_subset _) lift
  have hbase (j : WindowCylinderIndex X) : ∃ F : State G ℝ, ScalarChartTest F ∧ RecentScalarTest F ∧
      ∀ w : ReducedWindow o, F (row w).x (row w).c (row w).v =
        Gr.scalar ((normalizedCylinderCoordinates w.val j).val) := by
    let φ := rationalCylinderBump j.2.val.1 j.2.val.2
    let b := (∫ t, ‖φ t‖)+1
    let Q := bumpCylinderState (G := G) φ o j.1
    have hφ : ContDiff ℝ ∞ φ := contDiff_rationalCylinderBump _ _
    have hφi : Integrable φ := integrable_rationalCylinderBump _ _
    refine ⟨fun x c v => b⁻¹ • Q x c v,(scalarChartTest_bumpCylinder hφ o j.1).const_smul _,
      (recentScalarTest_bumpCylinder φ o j.1).const_smul _,fun w => ?_⟩
    change b⁻¹ • Q (row w).x (row w).c (row w).v = _
    have h := bumpCylinderState_windowRow φ hφi ((subset_tsupport _).trans j.2.property) o j.1 w ∅ (Finset.empty_subset _) lift hLift
    change Q (row w).x (row w).c (row w).v = _ at h
    rw [h]
    ext E
    simp only [Gr.smul_apply,Gr.scalar_apply,normalizedCylinderCoordinates,φ,b,smul_eq_mul]
    split_ifs <;> ring
  obtain ⟨F,hF,hR,hval⟩ := exists_scalarChartPolynomial (fun w => (row w).x) (fun w => (row w).c)
    (fun w => (row w).v) (fun w => normalizedCylinderCoordinates w.val) hbase f hf
  exact ⟨F,hF,hR,fun w J hJ => hval w⟩

end Bost.LocallyCompact
