module

public import Mathlib.Topology.MetricSpace.Pseudo.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Order.Disjointed
public import Mathlib.Topology.UniformSpace.HeineCantor

@[expose] public section

noncomputable section
open Set Metric

namespace Bost.LocallyCompact

variable {P X Y : Type*} [PseudoMetricSpace P] [MetricSpace X] [PseudoMetricSpace Y]
  [MeasurableSpace X] [BorelSpace X]

theorem exists_finite_cell_sampling_subset {T : Set P} {K E : Set X}
    (hT : IsCompact T) (hK : IsCompact K) (hE : MeasurableSet E) (hEK : E ⊆ K)
    {f : P × X → Y} (hf : ContinuousOn f (T ×ˢ K)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (C : Fin n → Set X) (x : Fin n → X),
      (∀ i, MeasurableSet (C i)) ∧ Pairwise (fun i j => Disjoint (C i) (C j)) ∧
      (⋃ i, C i) = E ∧ (∀ i, x i ∈ C i) ∧
      ∀ t ∈ T, ∀ i, ∀ y ∈ C i, dist (f (t,y)) (f (t,x i)) < ε := by
  classical
  have hu := (hT.prod hK).uniformContinuousOn_of_continuous hf
  obtain ⟨δ, hδ, hsmall⟩ := Metric.uniformContinuousOn_iff.mp hu ε hε
  obtain ⟨D, hDK, hD, hcover⟩ := hK.finite_cover_balls (half_pos hδ)
  let : Fintype D := hD.fintype
  let e : Fin (Fintype.card D) ≃ D := (Fintype.equivFin D).symm
  let A : Fin (Fintype.card D) → Set X := fun i => E ∩ ball (e i).val (δ/2)
  have hA : (⋃ i, A i) = E := by
    ext y
    constructor
    · rintro hy
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hy
      exact hi.1
    · intro hy
      obtain ⟨z, hz⟩ := Set.mem_iUnion.mp (hcover (hEK hy))
      obtain ⟨hzD, hzy⟩ := Set.mem_iUnion.mp hz
      exact Set.mem_iUnion.mpr ⟨e.symm ⟨z,hzD⟩, hy, by simpa [A] using hzy⟩
  let B := disjointed A
  have hsub (i : Fin (Fintype.card D)) : B i ⊆ A i := disjointed_le A i
  have hB : (⋃ i, B i) = E := by
    rw [← hA]
    exact iSup_disjointed A
  let J := {i : Fin (Fintype.card D) // (B i).Nonempty}
  let r : Fin (Fintype.card J) ≃ J := (Fintype.equivFin J).symm
  let C : Fin (Fintype.card J) → Set X := fun i => B (r i).val
  let x : Fin (Fintype.card J) → X := fun i => (r i).property.choose
  have hx (i : Fin (Fintype.card J)) : x i ∈ C i := (r i).property.choose_spec
  refine ⟨_,C,x,?_,?_,?_,hx,?_⟩
  · intro i
    rw [show C i = disjointed A (r i).val from rfl, disjointed_apply]
    have hM (j : Fin (Fintype.card D)) : MeasurableSet (A j) := hE.inter isOpen_ball.measurableSet
    exact (hM _).diff (by
      rw [Finset.sup_set_eq_biUnion]
      exact MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ => hM j)
  · intro i j hij
    exact disjoint_disjointed A (fun he => hij (r.injective (Subtype.ext he)))
  · ext y
    constructor
    · intro hy
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hy
      have h' : y ∈ ⋃ j, B j := Set.mem_iUnion.mpr ⟨(r i).val,hi⟩
      rwa [hB] at h'
    · intro hy
      rw [← hB] at hy
      obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hy
      exact Set.mem_iUnion.mpr ⟨r.symm ⟨j,⟨y,hj⟩⟩, by simpa [C] using hj⟩
  · intro t ht i y hy
    have h1 := hsub (r i).val hy
    have h2 := hsub (r i).val (hx i)
    refine hsmall (t,y) ⟨ht,hEK h1.1⟩ (t,x i) ⟨ht,hEK h2.1⟩ ?_
    rw [Prod.dist_eq, dist_self, max_lt_iff]
    refine ⟨hδ, (dist_triangle y (e (r i).val).val (x i)).trans_lt ?_⟩
    have h2' := h2.2
    rw [Metric.mem_ball, dist_comm] at h2'
    exact (add_lt_add h1.2 h2').trans_eq (add_halves _)

theorem exists_finite_cell_sampling {T : Set P} {K : Set X} (hT : IsCompact T) (hK : IsCompact K)
    {f : P × X → Y} (hf : ContinuousOn f (T ×ˢ K)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (C : Fin n → Set X) (x : Fin n → X),
      (∀ i, MeasurableSet (C i)) ∧ Pairwise (fun i j => Disjoint (C i) (C j)) ∧
      (⋃ i, C i) = K ∧ (∀ i, x i ∈ C i) ∧
      ∀ t ∈ T, ∀ i, ∀ y ∈ C i, dist (f (t,y)) (f (t,x i)) < ε :=
  exists_finite_cell_sampling_subset hT hK hK.isClosed.measurableSet Subset.rfl hf hε

end Bost.LocallyCompact
