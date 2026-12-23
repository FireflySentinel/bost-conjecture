module

public import Bost.LocallyCompact.CosetHistoryAverage
public import Bost.An.Rows.UniformOp
public import Bost.An.Pf.Prod

@[expose] public section

noncomputable section
open Set Function Filter
open scoped Topology ContDiff

namespace Bost.LocallyCompact

open Bost.An Bost.An.Ops Bost.An.Rows Gr

variable {G : Type*} [Group G] [TopologicalSpace G]

structure ScalarChartTest (F : State G ℝ) : Prop where
  smooth : SmoothState F
  supported : Supported F
  faces : Faces F
  continuous : ContinuousPathState F

namespace ScalarChartTest

variable {F Q : State G ℝ}

omit [Group G] in
theorem const (c : ℝ) : ScalarChartTest (fun (_ : History G) (_ : G) (_ : ℤ → ℝ) => Gr.scalar c) := by
  refine ⟨⟨?_⟩,fun _ _ => ⟨fun _ _ _ => rfl,?_⟩,?_,?_⟩
  · intro T x f s h I
    exact SmoothFamily.const (C := ‖Gr.scalar c I‖) (fun _ => le_rfl)
  · intro v I i hi _
    exact ite_eq_right (Finset.nonempty_iff_ne_empty.mp ⟨i,hi⟩)
  · intro x y k h f v hv I hi
    simp only [Gr.pull,Gr.push_scalar]
  · intro T _ _ x f v s hJ hx hf hv I
    exact continuous_const

omit [Group G] in
theorem add (hF : ScalarChartTest F) (hQ : ScalarChartTest Q) :
    ScalarChartTest (fun x c v => F x c v+Q x c v) := by
  refine ⟨⟨?_⟩,fun x c => (hF.supported x c).add (hQ.supported x c),?_,?_⟩
  · intro T x c s hx I
    exact (hF.smooth.family x c s hx I).add (hQ.smooth.family x c s hx I)
  · intro x y k h c v hv I hi
    simp only [Gr.pull,map_add,Gr.add_apply]
    exact congrArg₂ (· + ·) (hF.faces h c v hv I hi) (hQ.faces h c v hv I hi)
  · intro T _ _ x c v s hJ hx hc hv I
    exact (hF.continuous x c v s hJ hx hc hv I).add (hQ.continuous x c v s hJ hx hc hv I)

omit [Group G] in
theorem mul (hF : ScalarChartTest F) (hQ : ScalarChartTest Q) :
    ScalarChartTest (fun x c v => F x c v*Q x c v) := by
  refine ⟨⟨?_⟩,fun x c => (hF.supported x c).mul (hQ.supported x c),?_,?_⟩
  · intro T x c s hx I
    simp only [Gr.mul_apply]
    exact SmoothFamily.sum I.powerset fun J _ =>
      ((hF.smooth.family x c s hx J).mul (hQ.smooth.family x c s hx (I \ J))).zsmul _
  · intro x y k h c v hv I hi
    simp only [Gr.pull,map_mul]
    exact Gr.mul_congr
      (fun J hJ => hF.faces h c v hv J (fun i hi' => hi i (hJ hi')))
      (fun J hJ => hQ.faces h c v hv J (fun i hi' => hi i (hJ hi')))
  · intro T _ _ x c v s hJ hx hc hv I
    simp only [Gr.mul_apply]
    exact continuous_finsetSum I.powerset fun J _ =>
      ((hF.continuous x c v s hJ hx hc hv J).mul
        (hQ.continuous x c v s hJ hx hc hv (I \ J))).const_smul
        ((-1:ℤ)^Gr.inv J (I \ J))

omit [Group G] in
theorem const_smul (hF : ScalarChartTest F) (r : ℝ) : ScalarChartTest (fun x c v => r • F x c v) := by
  simpa only [Gr.smul_eq_scalar_mul,Algebra.algebraMap_self, RingHom.id_apply] using (const (G := G) r).mul hF

omit [Group G] in
theorem exterior (hF : ScalarChartTest F) : ScalarChartTest (fun x c => d (F x c)) := by
  refine ⟨⟨?_⟩,fun x c => (hF.supported x c).deriv,?_,ContinuousPathState.exterior hF.continuous hF.supported hF.smooth⟩
  · intro T x c s hs I
    simp only [d_apply]
    exact SmoothFamily.sum I fun i _ => ((hF.smooth.family x c s hs (I.erase i)).pd i).zsmul _
  · intro x y k h c v hv I hI
    change pull (collapse k) (d (F y c)) v I = d (F x c) v I
    rw [← d_pull ((hF.smooth.gcd y c).of_le (by simp)),d_apply,d_apply]
    refine Finset.sum_congr rfl fun i hi => ?_
    congr 1
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [hv.perturb i (hI _ hi)] with t ht
    exact hF.faces h c _ ht _ fun j hj => hI _ (Finset.mem_of_mem_erase hj)

omit [Group G] in
theorem restart (hF : ScalarChartTest F) : ScalarChartTest F.restart :=
  ⟨hF.smooth.restart hF.supported,hF.supported.restart,Faces.restart hF.faces hF.supported,
    ContinuousPathState.restart hF.continuous hF.supported⟩

end ScalarChartTest

def RecentScalarTest (F : State G ℝ) : Prop :=
  ∀ x c v I i, i ∈ I → v i ≤ v 0-1 → F x c v I = 0

omit [Group G] [TopologicalSpace G] in
theorem RecentScalarTest.add {F Q : State G ℝ} (hF : RecentScalarTest F) (hQ : RecentScalarTest Q) :
    RecentScalarTest (fun x c v => F x c v+Q x c v) := by
  intro x c v I i hi hv
  simp only [Gr.add_apply,hF x c v I i hi hv,hQ x c v I i hi hv,add_zero]

theorem RecentScalarTest.const {G : Type*} [Group G] (a : ℝ) :
    RecentScalarTest (fun (_ : History G) (_ : G) (_ : ℤ → ℝ) => Gr.scalar a) := by
  intro _ _ _ I i hi _
  exact ite_eq_right (Finset.nonempty_iff_ne_empty.mp ⟨i,hi⟩)

omit [Group G] [TopologicalSpace G] in
theorem RecentScalarTest.const_smul {F : State G ℝ} (hF : RecentScalarTest F) (r : ℝ) :
    RecentScalarTest (fun x c v => r • F x c v) := by
  intro x c v I i hi hv
  simp only [Gr.smul_apply,hF x c v I i hi hv,smul_zero]

omit [Group G] [TopologicalSpace G] in
theorem RecentScalarTest.mul {F Q : State G ℝ} (hF : RecentScalarTest F) (hQ : RecentScalarTest Q) :
    RecentScalarTest (fun x c v => F x c v*Q x c v) := by
  intro x c v I i hi hv
  rw [Gr.mul_apply]
  refine Finset.sum_eq_zero fun J _ => ?_
  by_cases hJ : i ∈ J
  · rw [hF x c v J i hJ hv,zero_mul,smul_zero]
  · rw [hQ x c v (I \ J) i (Finset.mem_sdiff.mpr ⟨hi,hJ⟩) hv,mul_zero,smul_zero]

variable {X : Type*} [IsTopologicalGroup G] [TopologicalSpace X] [DiscreteTopology X]
  [MulAction G X] [ContinuousSMul G X]

theorem scalarChartTest_cylinder {E : ℝ → ℝ} (hE : ContDiff ℝ ∞ E) (hE₀ : E 0 = 0) (o y : X) :
    ScalarChartTest (cosetCylinderState (G := G) E o y) :=
  ⟨cosetCylinderState_smooth hE o y,cosetCylinderState_supported E o y,
    cosetCylinderState_faces hE₀ o y,cosetCylinderState_continuous hE.continuous o y⟩

omit [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace X] [DiscreteTopology X] [ContinuousSMul G X] in
theorem recentScalarTest_cylinder (E : ℝ → ℝ) (o y : X) :
    RecentScalarTest (cosetCylinderState E o y : State G ℝ) := by
  intro x c v I i hi _
  exact ite_eq_right (Finset.nonempty_iff_ne_empty.mp ⟨i,hi⟩)

omit [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace X] [DiscreteTopology X] [ContinuousSMul G X] in
theorem recentScalarTest_dCylinder (E : ℝ → ℝ) {r : ℝ} (hr : r < 1)
    (hE : ∀ s ≥ r, E s = 1) (o y : X) :
    RecentScalarTest (fun (x : History G) c => d (cosetCylinderState E o y x c)) := by
  intro x c v I i hi hv
  rcases ne_or_eq i 0 with hne|rfl
  swap
  · linarith
  rw [d_apply]
  refine Finset.sum_eq_zero fun j hj => ?_
  by_cases h : I.erase j = ∅
  · have he := ((Finset.erase_eq_empty_iff I j).mp h).resolve_left (Finset.nonempty_iff_ne_empty.mp ⟨j,hj⟩)
    have hij : i = j := by simpa only [he,Finset.mem_singleton] using hi
    subst j
    simp only [h,cosetCylinderState,Gr.scalar_apply,ite_true]
    rw [cosetHistoryAverage_pd_of_old E o y x c v hne hE (by linarith),smul_zero]
  · simp only [cosetCylinderState,Gr.scalar_apply,h,ite_false,Gr.pd_const,smul_zero]

omit [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace X] [DiscreteTopology X] [ContinuousSMul G X] in
theorem recentScalarTest_dCylinder_of_support (E : ℝ → ℝ) (hE : Differentiable ℝ E)
    (hSupp : Function.support (deriv E) ⊆ Ioo 0 1) (o y : X) :
    RecentScalarTest (fun (x : History G) c => d (cosetCylinderState E o y x c)) := by
  intro x c v I i hi hv
  rcases ne_or_eq i 0 with hne|rfl
  swap
  · linarith
  rw [d_apply]
  refine Finset.sum_eq_zero fun j hj => ?_
  by_cases h : I.erase j = ∅
  · have he := ((Finset.erase_eq_empty_iff I j).mp h).resolve_left
      (Finset.nonempty_iff_ne_empty.mp ⟨i,hi⟩)
    have hij : i = j := by simpa only [he,Finset.mem_singleton] using hi
    subst j
    simp only [h,cosetCylinderState,Gr.scalar_apply,ite_true]
    rw [cosetHistoryAverage_pd E o y x c v hne ((hE (v 0-v i)).hasDerivAt)]
    have hd : deriv E (v 0-v i) = 0 := by
      apply Function.notMem_support.mp
      intro hp
      linarith [(hSupp hp).2]
    rw [hd,zero_mul,smul_zero]
  · simp only [cosetCylinderState,Gr.scalar_apply,h,ite_false,Gr.pd_const,smul_zero]

omit [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace X] [DiscreteTopology X] [ContinuousSMul G X] in
theorem dCylinderWedge_entry {d : ℕ} (E : Fin d → ℝ → ℝ) (hE : ∀ j, Differentiable ℝ (E j))
    (o : X) (a : Fin d → X) (x : History G) (c : G) (v : ℤ → ℝ)
    (I : Finset ℤ) (hI : I.card = d) (hOld : ∀ i ∈ I, i ≠ 0) :
    (List.ofFn fun j => Gr.d (cosetCylinderState (E j) o (a j) x c) v).prod I =
      (Matrix.of fun j k => let i := I.orderEmbOfFin hI k
        deriv (E j) (v 0-v i) *
          (cosetIndicator o (a j) c (x.b i)-cosetIndicator o (a j) c (x.b (i+1)))).det := by
  have he (j : Fin d) : Gr.d (cosetCylinderState (E j) o (a j) x c) v =
      oneForm (fun i => pd i (cosetHistoryAverage (E j) o (a j) x c) v) :=
    d_scalar _ _
  simp_rw [he]
  rw [prod_oneForm_apply _ I hI]
  congr 1
  ext j k
  let i := I.orderEmbOfFin hI k
  exact cosetHistoryAverage_pd (E j) o (a j) x c v (hOld i (I.orderEmbOfFin_mem hI k))
    ((hE j (v 0-v i)).hasDerivAt)

omit [Group G] in
omit [IsTopologicalGroup G] in
theorem scalarChartTest_prod {I : Type*} (F : I → State G ℝ) (hF : ∀ i, ScalarChartTest (F i))
    (l : List I) : ScalarChartTest (fun x c v => (l.map fun i => F i x c v).prod) := by
  induction l with
  | nil =>
    refine ⟨⟨?_⟩,fun _ _ => ⟨fun _ _ _ => rfl,?_⟩,?_,?_⟩
    · intro T x c s hx J
      exact SmoothFamily.const (C := |(1 : Gr ℝ) J|) (fun _ => le_rfl)
    · intro v J i hi hj
      simp only [List.map_nil,List.prod_nil,Gr.one_apply,ite_eq_right (Finset.nonempty_iff_ne_empty.mp ⟨i,hi⟩)]
    · intro x y k h c v hv J hJ
      simp only [List.map_nil,List.prod_nil,Gr.pull,map_one]
    · intro T _ _ x c v s hJ hx hc hv J
      exact continuous_const
  | cons i l ih =>
    simpa only [List.map_cons,List.prod_cons] using (hF i).mul ih

end Bost.LocallyCompact
