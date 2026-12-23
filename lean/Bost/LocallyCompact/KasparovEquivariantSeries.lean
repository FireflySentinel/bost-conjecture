module

public import Bost.Analytic.KasparovCompactIdeal
public import Bost.LocallyCompact.HaarDescentCompactKernel
public import Mathlib.Analysis.Normed.Group.FunctionSeries

@[expose] public section

noncomputable section
open Filter ContinuousLinearMap Set
open scoped Topology CStarAlgebra

namespace Bost.Analytic.EquivariantHilbertModule

variable {G B : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NonUnitalCStarAlgebra B] {β : IsometricAction ℂ G B}
    (E : EquivariantHilbertModule β)

local notation "M" => E.hilbert
local notation "D" => E.hilbert.adjointable


omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem translate_strongSum_sub_eq_tsum (e : ℕ → D) (S : D)
    (hS : ∀ x, Tendsto (fun n => (∑ i ∈ Finset.range n,e i).val x) atTop (𝓝 (S.val x)))
    (g : G) (hSum : Summable fun i => E.translate g (e i)-e i) :
    E.translate g S-S = ∑' i, (E.translate g (e i)-e i) := by
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro x
  have hTranslate (n : ℕ) : (∑ i ∈ Finset.range n,E.translate g (e i)).val =
      E.translateMap g ((∑ i ∈ Finset.range n,e i).val) := by
    change (M).adjointable.val (∑ i ∈ Finset.range n,E.translate g (e i)) =
      E.translateMap g ((M).adjointable.val (∑ i ∈ Finset.range n,e i))
    rw [map_sum,map_sum,map_sum]
    rfl
  have hPart (n : ℕ) : (∑ i ∈ Finset.range n,(E.translate g (e i)-e i)).val x =
      E.act g ((∑ i ∈ Finset.range n,e i).val (E.act g⁻¹ x))-(∑ i ∈ Finset.range n,e i).val x := by
    rw [Finset.sum_sub_distrib]
    change ((∑ i ∈ Finset.range n,E.translate g (e i)).val-(∑ i ∈ Finset.range n,e i).val) x = _
    rw [hTranslate,sub_apply,E.translateMap_apply]
  have hStrong : Tendsto (fun n => (∑ i ∈ Finset.range n,(E.translate g (e i)-e i)).val x) atTop
      (𝓝 ((E.translate g S-S).val x)) := by
    have h := (((E.act g).continuous.continuousAt.tendsto.comp (hS (E.act g⁻¹ x))).sub (hS x))
    exact h.congr (fun n => (hPart n).symm)
  let L : D → (M).V := fun R => R.val x
  have hL : Continuous L := (ContinuousLinearMap.apply ℂ (M).V x).continuous.comp continuous_subtype_val
  have hNorm := hL.continuousAt.tendsto.comp hSum.hasSum.tendsto_sum_nat
  exact tendsto_nhds_unique hStrong hNorm

variable [E.StronglyContinuous]

omit [IsTopologicalGroup G] in
theorem strongSum_compact_translate [LocallyCompactSpace G] (e : ℕ → D) (S : D)
    (he : ∀ i, (e i).val ∈ (M).compactOperators)
    (hS : ∀ x, Tendsto (fun n => (∑ i ∈ Finset.range n,e i).val x) atTop (𝓝 (S.val x)))
    (hBound : ∀ K : Set G, IsCompact K → ∃ b : ℕ → ℝ, Summable b ∧
      ∀ i g, g ∈ K → ‖E.translate g (e i)-e i‖ ≤ b i) :
    Continuous (fun g : G => E.translate g S) ∧
      ∀ g, (E.translate g S-S).val ∈ (M).compactOperators := by
  let f (i : ℕ) (g : G) := E.translate g (e i)-e i
  have hContTerm (i : ℕ) : Continuous (f i) := by
    have h := E.continuous_translate_compact (he i)
    exact (h.subtype_mk (fun g => (E.translate g (e i)).property)).sub continuous_const
  have hSum (g : G) : Summable fun i => f i g := by
    obtain ⟨b,hb,hfb⟩ := hBound {g} isCompact_singleton
    exact Summable.of_norm_bounded hb (fun i => hfb i g (by simp))
  have hEq (g : G) : E.translate g S-S = ∑' i, f i g :=
    E.translate_strongSum_sub_eq_tsum e S hS g (hSum g)
  refine ⟨?_,?_⟩
  · have hC : Continuous fun g => ∑' i, f i g := by
      apply continuous_iff_continuousAt.mpr
      intro g
      obtain ⟨K,hK,hg⟩ := exists_compact_mem_nhds g
      obtain ⟨b,hb,hfb⟩ := hBound K hK
      have h := continuousOn_tsum (fun i => (hContTerm i).continuousOn) hb hfb
      exact (h.continuousWithinAt (mem_of_mem_nhds hg)).continuousAt hg
    refine (hC.add (continuous_const (y := S))).congr ?_
    intro g
    change ((∑' i, f i g)+S) = E.translate g S
    rw [← hEq,sub_add_cancel]
  · intro g
    have hMem (i : ℕ) : f i g ∈ (M).compactIdeal :=
      ((M).mem_compactIdeal _).mpr ((M).compactOperators.sub_mem (E.translate_mem_compact g (he i)) (he i))
    have hFinite (I : Finset ℕ) : (∑ i ∈ I,f i g) ∈ (M).compactIdeal := by
      classical
      induction I using Finset.induction_on with
      | empty => simp
      | insert i I hi ih => rw [Finset.sum_insert hi]; exact (M).compactIdeal.add_mem (hMem i) ih
    have heq := (M).compactClosedStarIdeal.isClosed.mem_of_tendsto (hSum g).hasSum.tendsto_sum_nat
      (Eventually.of_forall fun n => hFinite (Finset.range n))
    rw [hEq]
    exact ((M).mem_compactIdeal _).mp heq

end Bost.Analytic.EquivariantHilbertModule
