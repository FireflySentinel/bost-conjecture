module

public import Bost.LocallyCompact.HaarCutoff

@[expose] public section

noncomputable section
open scoped Pointwise ZeroAtInfty NNReal
open Filter Set MeasureTheory MeasureTheory.Measure Topology

namespace Bost.LocallyCompact

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [TopologicalSpace X] [T2Space X]
  [MulAction G X] [ProperSMul G X]
variable (μ : Measure G) [IsHaarMeasure μ] {f : C(X, ℝ)}

omit [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G] [MeasurableSpace G]
    [BorelSpace G] [T2Space X] in
theorem hasCompactSupport_orbit (hf : HasCompactSupport f) (x : X) :
    HasCompactSupport (fun g : G => f (g⁻¹ • x)) := by
  let D := {g : G | (g • tsupport f ∩ {x}).Nonempty}
  have hD : IsCompact D := ProperSMul.isCompact_setOfPred_inter_nonempty hf isCompact_singleton
  refine hD.of_isClosed_subset isClosed_closure (closure_minimal ?_ hD.isClosed)
  intro g hg
  exact ⟨x, ⟨g⁻¹ • x, subset_closure hg, smul_inv_smul g x⟩, mem_singleton x⟩

omit [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space X] in
theorem integrable_orbit (hf : HasCompactSupport f) (x : X) :
    Integrable (fun g : G => f (g⁻¹ • x)) μ :=
  (f.continuous.comp (continuous_inv.smul continuous_const)).integrable_of_hasCompactSupport
    (hasCompactSupport_orbit hf x)

def orbitMass (f : C(X, ℝ)) (x : X) : ℝ := ∫ g : G, f (g⁻¹ • x) ∂μ

omit [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G] [T2Space X] [ProperSMul G X] in
theorem orbitMass_smul (f : C(X, ℝ)) (g : G) (x : X) :
    orbitMass μ f (g • x) = orbitMass μ f x := by
  rw [orbitMass, ← integral_mul_left_eq_self (fun h : G => f (h⁻¹ • (g • x))) g]
  simp only [mul_inv_rev, smul_smul, mul_assoc, inv_mul_cancel, mul_one, orbitMass]

omit [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space X] in
theorem continuous_orbitMass [LocallyCompactSpace X] [FirstCountableTopology X]
    (hf : HasCompactSupport f) : Continuous (orbitMass μ f) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  obtain ⟨K, hK, hxK⟩ := exists_compact_mem_nhds x
  let D := {g : G | (g • tsupport f ∩ K).Nonempty}
  have hD : IsCompact D := ProperSMul.isCompact_setOfPred_inter_nonempty hf hK
  obtain ⟨C,hC⟩ := hf.exists_bound_of_continuous f.continuous
  apply continuousAt_of_dominated (bound := D.indicator fun _ => max 0 C)
  · exact Eventually.of_forall fun y =>
      (f.continuous.comp (continuous_inv.smul continuous_const)).aestronglyMeasurable
  · filter_upwards [hxK] with y hy
    apply ae_of_all
    intro g
    by_cases hg : g ∈ D
    · rw [Set.indicator_of_mem hg]
      exact (hC _).trans (le_max_right _ _)
    · rw [Set.indicator_of_notMem hg]
      have hy0 : g⁻¹ • y ∉ tsupport f := by
        intro h
        exact hg ⟨y, ⟨g⁻¹ • y,h,smul_inv_smul g y⟩, hy⟩
      rw [image_eq_zero_of_notMem_tsupport hy0, norm_zero]
  · exact (integrableOn_const (C := max 0 C) (hD.measure_lt_top (μ := μ)).ne).integrable_indicator
      hD.isClosed.measurableSet
  · exact ae_of_all _ fun g => (f.continuous.comp (continuous_const_smul g⁻¹)).continuousAt

omit [SecondCountableTopology G] [LocallyCompactSpace G] in
theorem exists_haarCutoff [LocallyCompactSpace X] [FirstCountableTopology X] {K : Set X}
    (hK : IsCompact K) (hcover : ∀ x : X, ∃ g : G, g⁻¹ • x ∈ K) :
    Nonempty (HaarCutoff (X := X) μ) := by
  obtain ⟨f,hfK,_,hf,hfI⟩ :=
    exists_continuous_one_zero_of_isCompact hK isClosed_empty (disjoint_empty K)
  have hf0 : ∀ x, 0 ≤ f x := fun x => (hfI x).1
  have hmass (x : X) : 0 < orbitMass μ f x := by
    obtain ⟨g,hg⟩ := hcover x
    exact (f.continuous.comp (continuous_inv.smul continuous_const)).integral_pos_of_hasCompactSupport_nonneg_nonzero
      (hasCompactSupport_orbit hf x) (fun h => hf0 (h⁻¹ • x)) (by
        change f (g⁻¹ • x) ≠ 0
        rw [hfK hg]
        exact one_ne_zero)
  let c : C(X, ℝ) :=
    ⟨fun x => f x / orbitMass μ f x,
      f.continuous.div (continuous_orbitMass μ hf) (fun x => (hmass x).ne')⟩
  have hc : HasCompactSupport c := by
    apply hf.of_isClosed_subset isClosed_closure
    apply closure_minimal _ isClosed_closure
    intro x hx
    by_contra hi
    exact hx (by simp [c, image_eq_zero_of_notMem_tsupport hi])
  refine ⟨⟨c, hc, fun x => div_nonneg (hf0 x) (hmass x).le, integrable_orbit μ hc, ?_⟩⟩
  intro x
  change (∫ g, f (g⁻¹ • x) / orbitMass μ f (g⁻¹ • x) ∂μ) = 1
  simp_rw [orbitMass_smul]
  rw [integral_div]
  exact div_self (hmass x).ne'

omit [IsTopologicalGroup G] [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G]
    [MeasurableSpace G] [BorelSpace G] [T2Space X] in
theorem exists_compact_orbit_transversal [LocallyCompactSpace X]
    [CompactSpace (MulAction.orbitRel.Quotient G X)] :
    ∃ K : Set X, IsCompact K ∧ ∀ x : X, ∃ g : G, g⁻¹ • x ∈ K := by
  let : Setoid X := MulAction.orbitRel G X
  let q : X → MulAction.orbitRel.Quotient G X := Quotient.mk'
  choose K hK hN using fun x : X => exists_compact_mem_nhds x
  let U (x : X) := q '' interior (K x)
  have hU (x : X) : IsOpen (U x) := isOpenMap_quotient_mk'_mul (interior (K x)) isOpen_interior
  have hcover : (Set.univ : Set (MulAction.orbitRel.Quotient G X)) ⊆ ⋃ x, U x := by
    intro z _
    obtain ⟨x,rfl⟩ := Quotient.mk'_surjective z
    exact mem_iUnion.mpr ⟨x, x, mem_interior_iff_mem_nhds.mpr (hN x), rfl⟩
  obtain ⟨S,hS⟩ := isCompact_univ.elim_finite_subcover U hU hcover
  refine ⟨⋃ x ∈ S, K x, S.finite_toSet.isCompact_biUnion (fun y _ => hK y), fun x => ?_⟩
  obtain ⟨y,hy,z,hz,he⟩ := mem_iUnion₂.mp (hS (mem_univ (q x)))
  obtain ⟨g,hg⟩ := (Quotient.exact he.symm : x ∈ MulAction.orbit G z)
  exact ⟨g,mem_iUnion₂.mpr ⟨y,hy,by rw [← hg, inv_smul_smul]; exact interior_subset hz⟩⟩

omit [SecondCountableTopology G] [LocallyCompactSpace G] in
theorem exists_haarCutoff_of_cocompact [LocallyCompactSpace X] [FirstCountableTopology X]
    [CompactSpace (MulAction.orbitRel.Quotient G X)] : Nonempty (HaarCutoff (X := X) μ) := by
  obtain ⟨K,hK,hcover⟩ := exists_compact_orbit_transversal (G := G) (X := X)
  exact exists_haarCutoff μ hK hcover

end Bost.LocallyCompact
