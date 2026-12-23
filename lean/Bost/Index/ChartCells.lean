module

public import Bost.Index.ChartLocality
public import Bost.Finite.PullbackCells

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

omit [T2Space G] in
theorem chartCells {C₀ : ℝ} (hX : GrowthBound X C₀) (σ : X → G) (hσ : ∀ x, σ x • o = x)
    {r : ℝ} (hr : 1 ≤ r) (δ : ℕ → ℝ) (hδ : ∀ j, 0 < δ j) {l : ℕ} (hl : (1/64:ℝ) ≤ δ l)
    {ρ : ℝ} (hρ : 0 < ρ) (hρsmall : (64*Cmu 1)*ρ ≤ 0.01) (hδl : ρ+∑ j ∈ Finset.range (l+1), δ j < 1/8)
    (Λ : ∀ m, VectorMeasure (WordLayerDomain G m) D) (C : Conn G) (n ζ κ b : ℝ)
    (y₀ : RowIndex o) (E : Set (RowIndex o)) (hE : MeasurableSet E) (hy₀ : y₀ ∈ E)
    (hshape : ∀ y ∈ E, SameChart y₀ y)
    (hhigh : (∀ y ∈ E, 0.70 < rowScore r δ l y) ∨ (∀ y ∈ E, rowScore r δ l y ≤ 0.70))
    {M : ℝ≥0} (AR : ∀ τ : Icc (0:ℝ) 1, Admissible o Λ (rowCoefficient σ (C.scale τ.val) .even n ζ κ b) M)
    (AS : ∀ τ : Icc (0:ℝ) 1, Admissible o Λ (rowCoefficient σ (C.scale τ.val) .odd n ζ κ b) M)
    (hC : ∀ τ : Icc (0:ℝ) 1, (C.scale τ.val).RespectsCosetLabels o)
    (K Dm : ℕ → ℝ) (hK0 : ∀ m, 0 ≤ K m) (hD0 : ∀ m, 0 ≤ Dm m)
    (hK : ∀ (τ : Icc (0:ℝ) 1) kind m J (y : RowIndex o) z, |rowCoefficient σ (C.scale τ.val) kind n ζ κ b m J (y,z)| ≤ K m)
    (hc : ∀ m, ENNReal.ofReal (K m)*(Λ m).variation univ ≤ ENNReal.ofReal (Dm m))
    (hs : Summable fun m => (2:ℝ)^m*Dm m) {ε : ℝ≥0} (hε : 0 < ε) {s : ℝ} (hs0 : 0 < s) :
    ∃ (N : ℕ) (P : CellPartition (RowIndex o) E (Fin N)),
      (∀ t j, ∀ y ∈ P.C j, (((AR t).rows.rows y)-((AR t).rows.rows (P.x j))).variation univ ≤ ε) ∧
      (∀ t j, ∀ y ∈ P.C j, (((AS t).rows.rows y)-((AS t).rows.rows (P.x j))).variation univ ≤ ε) ∧
      (∀ j, ∀ y ∈ P.C j, |rowScore r δ l y-rowScore r δ l (P.x j)| < 0.01) ∧
      (∀ j, ∀ y ∈ P.C j, √(ProbabilityPosition.squaredDistance (rowPosition r δ l ρ y) (rowPosition r δ l ρ (P.x j))) < s/4) := by
  classical
  let V := clockClosure y₀ E
  have hcV : IsCompact V := isCompact_clockClosure y₀ E hshape
  let : CompactSpace V := isCompact_iff_compactSpace.mp hcV
  let φ (y : RowIndex o) : V := if hy : y ∈ E then ⟨rowChartClock y₀ y,chartClock_mem_closure hy⟩
    else ⟨rowChartClock y₀ y₀,chartClock_mem_closure hy₀⟩
  have hφ : Measurable φ := by
    have he : (fun y => (φ y).val) = E.piecewise (rowChartClock y₀) (fun _ => rowChartClock y₀ y₀) := by
      funext y
      by_cases hy : y ∈ E <;> simp [φ,hy]
    have hm : Measurable (fun y => (φ y).val) := he.symm ▸ (measurable_chartClock y₀).piecewise hE measurable_const
    exact hm.subtype_mk
  obtain ⟨FR,hFR,hFR_eq⟩ := continuous_rowChart_extension Λ σ C .even n ζ κ b y₀ E hshape AR hC K Dm hK0 hD0
    (fun τ => hK τ .even) hc hs
  obtain ⟨FS,hFS,hFS_eq⟩ := continuous_rowChart_extension Λ σ C .odd n ζ κ b y₀ E hshape AS hC K Dm hK0 hD0
    (fun τ => hK τ .odd) hc hs
  let x := rowInitial y₀ 0
  let a := fun (i : Fin (rowLength y₀)) => rowInitial y₀ i.succ
  have hr0 : 0 < r := by linarith
  have hfinite (z : X) : (ball z (2*r)).Finite := hX.ball_finite (R := 2*r) (by linarith) z
  let q := fun c : V => modelScore r δ l x a (chartOld y₀ c.val)
  have hq : Continuous q := (continuousOn_modelScore hr0 hfinite hδ l x a).comp_continuous
    ((continuous_chartOld y₀).comp continuous_subtype_val) (fun c => monotone_chartOld hshape c)
  obtain ⟨U,hU⟩ := exists_modelTerminal_support hr0 hfinite δ l ρ x a
  let π := fun c : V => fun z : U => modelTerminal r δ l ρ x a (chartOld y₀ c.val) z.val
  have hπ : Continuous π := continuous_pi fun z => (continuous_modelTerminal hr0 hfinite hδ l hρ x a z.val).comp
    ((continuous_chartOld y₀).comp continuous_subtype_val)
  let f := fun p : Icc (0:ℝ) 1 × V => ((FR p,FS p),q p.2,π p.2)
  have hf : Continuous f := (hFR.prodMk hFS).prodMk ((hq.comp continuous_snd).prodMk (hπ.comp continuous_snd))
  let η := min (ε:ℝ) (min 0.01 (s/(4*(U.card+1))))
  have hη : 0 < η := lt_min (by exact_mod_cast hε) (lt_min (by norm_num) (by positivity))
  obtain ⟨N,P,z,hP,hdis,hc,hz,hosc⟩ := exists_finite_cell_sampling_pullback
    (T := univ) (K := univ) isCompact_univ isCompact_univ hE φ hφ (fun _ _ => mem_univ _)
    hf.continuousOn hη
  let part : CellPartition (RowIndex o) E (Fin N) := ⟨P,z,hP,hdis,hc,hz⟩
  have hsub (i : Fin N) : P i ⊆ E := hc ▸ subset_iUnion P i
  have hqeq (y : RowIndex o) (hy : y ∈ E) : q (φ y) = rowScore r δ l y := by
    simp only [q,φ,dite_eq_left hy]
    exact chartScore_eq hδ (by linarith) (hshape y hy)
  have hpeq (y : RowIndex o) (hy : y ∈ E) (u : U) : π (φ y) u = rowTerminal r δ l ρ y u.val := by
    simp only [π,φ,dite_eq_left hy]
    exact congrFun (chartTerminal_eq hδ hρ hδl (hshape y hy)) u.val
  have hRs (t : Icc (0:ℝ) 1) (y : RowIndex o) (hy : y ∈ E) : FR (t,φ y) = (AR t).rows.toFiniteVariation y := by
    simp only [φ,dite_eq_left hy]
    exact hFR_eq t y hy
  have hSs (t : Icc (0:ℝ) 1) (y : RowIndex o) (hy : y ∈ E) : FS (t,φ y) = (AS t).rows.toFiniteVariation y := by
    simp only [φ,dite_eq_left hy]
    exact hFS_eq t y hy
  have key (t : Icc (0:ℝ) 1) (j : Fin N) (y : RowIndex o) (hy : y ∈ P j) := hosc t (mem_univ _) j y hy
  have hR (t : Icc (0:ℝ) 1) (j : Fin N) (y : RowIndex o) (hy : y ∈ P j) :
      dist ((AR t).rows.toFiniteVariation y) ((AR t).rows.toFiniteVariation (z j)) < η := by
    simpa [f,hRs t y (hsub j hy),hRs t (z j) (hsub j (hz j))] using
      ((dist_fst_le' (FR (t,φ y),FS (t,φ y)) (FR (t,φ (z j)),FS (t,φ (z j)))).trans_lt
        ((dist_fst_le' (f (t,φ y)) (f (t,φ (z j)))).trans_lt (key t j y hy)))
  have hS (t : Icc (0:ℝ) 1) (j : Fin N) (y : RowIndex o) (hy : y ∈ P j) :
      dist ((AS t).rows.toFiniteVariation y) ((AS t).rows.toFiniteVariation (z j)) < η := by
    simpa [f,hSs t y (hsub j hy),hSs t (z j) (hsub j (hz j))] using
      ((dist_snd_le' (FR (t,φ y),FS (t,φ y)) (FR (t,φ (z j)),FS (t,φ (z j)))).trans_lt
        ((dist_fst_le' (f (t,φ y)) (f (t,φ (z j)))).trans_lt (key t j y hy)))
  refine ⟨N,part,?_,?_,?_,?_⟩
  · intro t j y hy
    change ((AR t).rows.rows y-(AR t).rows.rows (z j)).variation univ ≤ ε
    exact (FiniteVariationRow.variation_sub_le_iff_dist_le ((AR t).rows.toFiniteVariation y) ((AR t).rows.toFiniteVariation (z j)) ε).mpr ((hR t j y hy).le.trans (min_le_left _ _))
  · intro t j y hy
    change ((AS t).rows.rows y-(AS t).rows.rows (z j)).variation univ ≤ ε
    exact (FiniteVariationRow.variation_sub_le_iff_dist_le ((AS t).rows.toFiniteVariation y) ((AS t).rows.toFiniteVariation (z j)) ε).mpr ((hS t j y hy).le.trans (min_le_left _ _))
  · intro j y hy
    let t : Icc (0:ℝ) 1 := ⟨0,by norm_num⟩
    have he := (dist_fst_le' (q (φ y),π (φ y)) (q (φ (z j)),π (φ (z j)))).trans_lt
      ((dist_snd_le' (f (t,φ y)) (f (t,φ (z j)))).trans_lt (key t j y hy))
    rw [hqeq y (hsub j hy),hqeq (z j) (hsub j (hz j)),Real.dist_eq] at he
    exact he.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  · intro j y hy
    rcases hhigh with hH|hL
    · have hpos (w : RowIndex o) (hw : w ∈ E) (u : X) : (rowPosition r δ l ρ w) u = rowTerminal r δ l ρ w u :=
        rowPosition_apply (hH w hw) (rowTerminal_support hX σ hσ hr δ hδ hl hρ hρsmall w (hH w hw)).1 u
      have hsubπ (w : RowIndex o) (hw : w ∈ E) : Function.support (rowPosition r δ l ρ w) ⊆ U := by
        intro u hu
        by_contra hn
        exact hu ((hpos w hw u).trans (congrFun (chartTerminal_eq hδ hρ hδl (hshape w hw)) u |>.symm.trans (hU _ u hn)))
      let t : Icc (0:ℝ) 1 := ⟨0,by norm_num⟩
      have he := (dist_snd_le' (q (φ y),π (φ y)) (q (φ (z j)),π (φ (z j)))).trans_lt
        ((dist_snd_le' (f (t,φ y)) (f (t,φ (z j)))).trans_lt (key t j y hy))
      have hcl (u : U) : |rowPosition r δ l ρ y u.val - rowPosition r δ l ρ (z j) u.val| < η := by
        rw [hpos y (hsub j hy),hpos (z j) (hsub j (hz j)),← hpeq y (hsub j hy) u,← hpeq (z j) (hsub j (hz j)) u,← Real.dist_eq]
        exact (dist_le_pi_dist (π (φ y)) (π (φ (z j))) u).trans_lt he
      refine (sqrt_squaredDistance_le_dist _ _).trans_lt ?_
      change ProbabilityPosition.distance (rowPosition r δ l ρ y) (rowPosition r δ l ρ (z j)) < s/4
      rw [ProbabilityPosition.distance_eq_sum _ _ U (hsubπ y (hsub j hy)) (hsubπ (z j) (hsub j (hz j)))]
      have hsum : ∑ u ∈ U, |rowPosition r δ l ρ y u-rowPosition r δ l ρ (z j) u| ≤ ∑ _ ∈ U, η := by
        apply Finset.sum_le_sum
        intro u hu
        exact (hcl ⟨u,hu⟩).le
      simp only [Finset.sum_const,nsmul_eq_mul] at hsum
      refine hsum.trans_lt ?_
      have hη' : η ≤ s/(4*(U.card+1)) := (min_le_right _ _).trans (min_le_right _ _)
      have hcard : 0 ≤ (U.card:ℝ) := Nat.cast_nonneg _
      rw [le_div_iff₀ (by positivity)] at hη'
      nlinarith
    · have he (w : RowIndex o) (hw : w ∈ E) : rowPosition r δ l ρ w = pointPosition (rowLabel w 0) := by
        unfold rowPosition
        rw [show (fun z => if 0.70 < rowScore r δ l w then rowTerminal r δ l ρ w z else 0) = fun _ => 0 by
          funext z; exact ite_eq_right (not_lt.mpr (hL w hw))]
        apply Subtype.ext
        funext z
        simp [positionOf,positionFun,IsPosition,pointPosition]
      rw [he y (hsub j hy),he (z j) (hsub j (hz j)), rowLabel_eq_of_key ((hshape y (hsub j hy)).1.symm.trans (hshape (z j) (hsub j (hz j))).1) 0]
      simp [ProbabilityPosition.squaredDistance,hs0]

end Bost.Index
