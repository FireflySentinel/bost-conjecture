module

public import Bost.Index.ChartCells
public import Bost.Index.RowShapes
public import Bost.Index.FlatRows

@[expose] public section

noncomputable section
open Set Function Filter Topology MeasureTheory Metric MeasureTheory.VectorMeasure
open scoped ENNReal NNReal

namespace Bost.Index

open Bost.An Bost.An.Cn Bost.An.Ops Bost.LocallyCompact Bost.LocallyCompact.HaarWords Bost.Bounds
  Bost.LocallyCompact.VectorKernelSampling Bost.Finite Timeline

variable {G X : Type*} [Group G] [TopologicalSpace G] [T2Space G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [MeasurableSingletonClass X] [Countable X]
  [DecidableEq X] [DiscreteTopology X] [MulAction G X] [ContinuousSMul G X] [IsIsometricSMul G X] {o : X}
  {D : Type*} [NormedRing D] [NormedAlgebra ℝ D] [CompleteSpace D]

omit [MeasurableSingletonClass X] [Countable X] [DiscreteTopology X] in
omit [BorelSpace X] in
theorem measurableSet_chartScoreAbove {r : ℝ} (hr : 0 < r) (hfinite : ∀ z : X, (ball z (2*r)).Finite)
    {δ : ℕ → ℝ} (hδ : ∀ j, 0 < δ j) (l : ℕ) (hδl : ∑ j ∈ Finset.range (l+1), δ j < 1/8)
    (E : Set (RowIndex o)) (hE : MeasurableSet E) (y₀ : RowIndex o) (hy₀ : y₀ ∈ E) (hshape : ∀ y ∈ E, SameChart y₀ y) :
    MeasurableSet {y ∈ E | 0.70 < rowScore r δ l y} := by
  classical
  let V := clockClosure y₀ E
  let φ (y : RowIndex o) : V := if hy : y ∈ E then ⟨rowChartClock y₀ y,chartClock_mem_closure hy⟩
    else ⟨rowChartClock y₀ y₀,chartClock_mem_closure hy₀⟩
  have hφ : Measurable φ := by
    have he : (fun y => (φ y).val) = E.piecewise (rowChartClock y₀) (fun _ => rowChartClock y₀ y₀) := by
      funext y
      by_cases hy : y ∈ E <;> simp [φ,hy]
    have hm : Measurable (fun y => (φ y).val) := he.symm ▸ (measurable_chartClock y₀).piecewise hE measurable_const
    exact hm.subtype_mk
  let a := fun (i : Fin (rowLength y₀)) => rowInitial y₀ i.succ
  let q := fun c : V => modelScore r δ l (rowInitial y₀ 0) a (chartOld y₀ c.val)
  have hq : Continuous q := (continuousOn_modelScore hr hfinite hδ l (rowInitial y₀ 0) a).comp_continuous
    ((continuous_chartOld y₀).comp continuous_subtype_val) (fun c => monotone_chartOld hshape c)
  have hqeq (y : RowIndex o) (hy : y ∈ E) : q (φ y) = rowScore r δ l y := by
    simp only [q,φ,dite_eq_left hy]
    exact chartScore_eq hδ hδl (hshape y hy)
  have he : {y ∈ E | 0.70 < rowScore r δ l y} = E ∩ {y | 0.70 < q (φ y)} := by
    ext y
    constructor
    · rintro ⟨hy,hq'⟩
      refine ⟨hy,?_⟩
      change 0.70 < q (φ y)
      rwa [hqeq y hy]
    · rintro ⟨hy,hq'⟩
      refine ⟨hy,?_⟩
      change 0.70 < q (φ y) at hq'
      rwa [← hqeq y hy]
  rw [he]
  exact hE.inter (measurableSet_lt measurable_const (hq.measurable.comp hφ))

omit [T2Space G] in
theorem globalCells {C₀ : ℝ} (hX : GrowthBound X C₀) (σ : X → G) (hσ : ∀ x, σ x • o = x)
    {r : ℝ} (hr : 1 ≤ r) (δ : ℕ → ℝ) (hδ : ∀ j, 0 < δ j) {l : ℕ} (hl : (1/64:ℝ) ≤ δ l)
    {ρ : ℝ} (hρ : 0 < ρ) (hρsmall : (64*Cmu 1)*ρ ≤ 0.01) (hδl : ρ+∑ j ∈ Finset.range (l+1), δ j < 1/8)
    (Λ : ∀ m, VectorMeasure (WordLayerDomain G m) D) (C : Conn G) (n ζ κ b : ℝ) {N : ℕ} (hN : 1 ≤ N)
    {M : ℝ≥0} (AR : ∀ τ : Icc (0:ℝ) 1, Admissible o Λ (rowCoefficient σ (C.scale τ.val) .even n ζ κ b) M)
    (AS : ∀ τ : Icc (0:ℝ) 1, Admissible o Λ (rowCoefficient σ (C.scale τ.val) .odd n ζ κ b) M)
    (hC : ∀ τ : Icc (0:ℝ) 1, (C.scale τ.val).RespectsCosetLabels o)
    (K Dm : ℕ → ℝ) (hK0 : ∀ m, 0 ≤ K m) (hD0 : ∀ m, 0 ≤ Dm m)
    (hK : ∀ (τ : Icc (0:ℝ) 1) kind m J (y : RowIndex o) z, |rowCoefficient σ (C.scale τ.val) kind n ζ κ b m J (y,z)| ≤ K m)
    (hc : ∀ m, ENNReal.ofReal (K m)*(Λ m).variation univ ≤ ENNReal.ofReal (Dm m))
    (hs : Summable fun m => (2:ℝ)^m*Dm m) {ε : ℝ≥0} (hε : 0 < ε) {s : ℝ} (hs0 : 0 < s) :
    ∃ (N' : ℕ) (P : CellPartition (RowIndex o) (retainedRows o N) (Fin N')),
      (∀ j, ∀ y ∈ P.C j, rowParity y = rowParity (P.x j)) ∧
      (∀ j, ∀ y ∈ P.C j, flatWeight κ y = flatWeight κ (P.x j)) ∧
      (∀ t j, ∀ y ∈ P.C j, (((AR t).rows.rows y)-((AR t).rows.rows (P.x j))).variation univ ≤ ε) ∧
      (∀ t j, ∀ y ∈ P.C j, (((AS t).rows.rows y)-((AS t).rows.rows (P.x j))).variation univ ≤ ε) ∧
      (∀ j, ∀ y ∈ P.C j, |rowScore r δ l y-rowScore r δ l (P.x j)| < 0.01) ∧
      (∀ j, ∀ y ∈ P.C j, √(ProbabilityPosition.squaredDistance (rowPosition r δ l ρ y) (rowPosition r δ l ρ (P.x j))) < s/4) := by
  classical
  let Y := shapeKey '' retainedRows o N
  let : Fintype Y := (finite_shapeKey_retained hX o hN).fintype
  let I := Y × Bool
  let E (i : I) := {y ∈ retainedRows o N | shapeKey y = i.1.val ∧
    if i.2 then 0.70 < rowScore r δ l y else rowScore r δ l y ≤ 0.70}
  have hEc (i : I) : MeasurableSet (E i) := by
    let E₀ := {y ∈ retainedRows o N | shapeKey y = i.1.val}
    have hE₀ : MeasurableSet E₀ := measurable_shapeBlock o N i.1.val
    obtain ⟨y₀,hy₀,hy₀key⟩ := i.1.property
    have hshape : ∀ y ∈ E₀, SameChart y₀ y := fun y hy => sameChart_of_key (hy₀key.trans hy.2.symm)
    have hH : MeasurableSet {y ∈ E₀ | 0.70 < rowScore r δ l y} :=
      measurableSet_chartScoreAbove (by linarith : 0 < r) (hX.ball_finite (R := 2*r) (by linarith)) hδ l
        (by linarith) E₀ hE₀ y₀ ⟨hy₀,hy₀key⟩ hshape
    cases hi : i.2
    · have he : E i = E₀ \ {y ∈ E₀ | 0.70 < rowScore r δ l y} := by
        ext y
        simp [E,E₀,hi]
        tauto
      exact he ▸ hE₀.diff hH
    · have he : E i = {y ∈ E₀ | 0.70 < rowScore r δ l y} := by ext y; simp [E,E₀,hi,and_assoc]
      exact he ▸ hH
  have hdis : Pairwise (Disjoint on E) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro y hy hy'
    have he : i.1 = j.1 := Subtype.ext (hy.2.1.symm.trans hy'.2.1)
    have hb : i.2 = j.2 := by
      have h1 := hy.2.2
      have h2 := hy'.2.2
      cases hi : i.2 <;> cases hj : j.2 <;> simp [hi,hj] at h1 h2 ⊢ <;> linarith
    exact hij (Prod.ext he hb)
  have hcover : (⋃ i, E i) = retainedRows o N := by
    ext y
    constructor
    · rintro hy
      exact (mem_iUnion.mp hy).choose_spec.1
    · intro hy
      let i₀ : Y := ⟨shapeKey y,⟨y,hy,rfl⟩⟩
      by_cases hq : 0.70 < rowScore r δ l y
      · exact mem_iUnion.mpr ⟨(i₀,true),hy,rfl,hq⟩
      · exact mem_iUnion.mpr ⟨(i₀,false),hy,rfl,not_lt.mp hq⟩
  have hex : ∀ i : I, ∃ (k : ℕ) (P : CellPartition (RowIndex o) (E i) (Fin k)),
      (∀ t j, ∀ y ∈ P.C j, (((AR t).rows.rows y)-((AR t).rows.rows (P.x j))).variation univ ≤ ε) ∧
      (∀ t j, ∀ y ∈ P.C j, (((AS t).rows.rows y)-((AS t).rows.rows (P.x j))).variation univ ≤ ε) ∧
      (∀ j, ∀ y ∈ P.C j, |rowScore r δ l y-rowScore r δ l (P.x j)| < 0.01) ∧
      (∀ j, ∀ y ∈ P.C j, √(ProbabilityPosition.squaredDistance (rowPosition r δ l ρ y) (rowPosition r δ l ρ (P.x j))) < s/4) := by
    intro i
    by_cases h : (E i).Nonempty
    · obtain ⟨y₀,hy₀⟩ := h
      have hshape : ∀ y ∈ E i, SameChart y₀ y := fun y hy => sameChart_of_key (hy₀.2.1.trans hy.2.1.symm)
      have hh : (∀ y ∈ E i, 0.70 < rowScore r δ l y) ∨ (∀ y ∈ E i, rowScore r δ l y ≤ 0.70) := by
        cases hi : i.2
        · right; intro y hy; simpa [hi] using hy.2.2
        · left; intro y hy; simpa [hi] using hy.2.2
      exact chartCells hX σ hσ hr δ hδ hl hρ hρsmall hδl Λ C n ζ κ b y₀ (E i) (hEc i) hy₀ hshape hh
        AR AS hC K Dm hK0 hD0 hK hc hs hε hs0
    · have hE₀ : E i = ∅ := Set.not_nonempty_iff_eq_empty.mp h
      let P₀ : CellPartition (RowIndex o) (E i) (Fin 0) := {
        C := Fin.elim0
        x := Fin.elim0
        meas := fun j => Fin.elim0 j
        disj := fun j => Fin.elim0 j
        cover := by rw [hE₀]; exact iUnion_of_empty (fun j : Fin 0 => (Fin.elim0 j : Set (RowIndex o)))
        mem := fun j => Fin.elim0 j }
      refine ⟨0,P₀,?_,?_,?_,?_⟩
      · intro t a; exact Fin.elim0 a
      · intro t a; exact Fin.elim0 a
      · intro a; exact Fin.elim0 a
      · intro a; exact Fin.elim0 a

  choose k P hPR hPS hPq hPπ using hex
  let J := Σ i, Fin (k i)
  have hsub (a : J) : (P a.1).C a.2 ⊆ E a.1 := by
    intro y hy
    exact (P a.1).cover ▸ mem_iUnion.mpr ⟨a.2,hy⟩
  let Q : CellPartition (RowIndex o) (retainedRows o N) J := {
    C := fun a => (P a.1).C a.2
    x := fun a => (P a.1).x a.2
    meas := fun a => (P a.1).meas a.2
    disj := by
      rintro ⟨i,a⟩ ⟨j,b⟩ hn
      by_cases hij : i = j
      · subst j
        exact (P i).disj (fun he => hn (Sigma.ext rfl (heq_of_eq he)))
      · exact (hdis hij).mono (hsub ⟨i,a⟩) (hsub ⟨j,b⟩)
    cover := by
      rw [← hcover]
      ext y
      constructor
      · intro hy
        obtain ⟨a,ha⟩ := mem_iUnion.mp hy
        exact mem_iUnion.mpr ⟨a.1,hsub a ha⟩
      · intro hy
        obtain ⟨i,hi⟩ := mem_iUnion.mp hy
        rw [← (P i).cover] at hi
        obtain ⟨a,ha⟩ := mem_iUnion.mp hi
        exact mem_iUnion.mpr ⟨⟨i,a⟩,ha⟩
    mem := fun a => (P a.1).mem a.2 }
  let e : J ≃ Fin (Fintype.card J) := Fintype.equivFin J
  refine ⟨Fintype.card J,Q.reindex e,?_,?_,?_,?_,?_,?_⟩
  · intro j y hy
    let a := e.symm j
    have he : shapeKey y = shapeKey (Q.x a) := (hsub a hy).2.1.trans ((hsub a (Q.mem a)).2.1).symm
    have hm := (sameChart_of_key he).2.1
    change rowParity y = rowParity (Q.x a)
    simp only [rowParity,← rowMarks_card,hm]
  · intro j y hy
    let a := e.symm j
    have he : shapeKey y = shapeKey (Q.x a) := (hsub a hy).2.1.trans ((hsub a (Q.mem a)).2.1).symm
    have hm := (sameChart_of_key he).2.1
    have hcard : y.val.2.card = (Q.x a).val.2.card := by rw [← rowMarks_card y,← rowMarks_card (Q.x a),hm]
    have hemp : y.val.2 = ∅ ↔ (Q.x a).val.2 = ∅ := by rw [← Finset.card_eq_zero,← Finset.card_eq_zero,hcard]
    change flatWeight κ y = flatWeight κ (Q.x a)
    simp [flatWeight,hemp,(sameChart_of_key he).2.2]
  · intro t j y hy; exact hPR (e.symm j).1 t (e.symm j).2 y hy
  · intro t j y hy; exact hPS (e.symm j).1 t (e.symm j).2 y hy
  · intro j y hy; exact hPq (e.symm j).1 (e.symm j).2 y hy
  · intro j y hy; exact hPπ (e.symm j).1 (e.symm j).2 y hy

end Bost.Index
