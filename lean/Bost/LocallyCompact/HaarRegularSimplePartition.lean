module

public import Bost.LocallyCompact.HaarRegularFiniteCompression

@[expose] public section

noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal

namespace Bost.LocallyCompact

universe u v

variable {G : Type u} {H : Type v} [MeasurableSpace G] (μ : Measure G)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]

local notation "V" => HaarL2 (H := H) μ

omit [InnerProductSpace ℂ H] in
theorem exists_haarSimplePartition (x y : Lp.simpleFunc H 2 μ) :
    ∃ (I : Type v) (_ : Fintype I) (S : I → Set G) (hS : ∀ i, MeasurableSet (S i))
      (hfin : ∀ i, μ (S i) ≠ ∞) (_ : Pairwise fun i j => Disjoint (S i) (S j)) (u v : I → H),
      (x : V) = ∑ i, indicatorConstLp 2 (hS i) (hfin i) (u i) ∧
      (y : V) = ∑ i, indicatorConstLp 2 (hS i) (hfin i) (v i) := by
  classical
  let a := Lp.simpleFunc.toSimpleFunc x
  let b := Lp.simpleFunc.toSimpleFunc y
  let f := a.pair b
  let I := ↥(f.range.erase 0)
  let S (i : I) := f ⁻¹' {i.val}
  have hS (i : I) : MeasurableSet (S i) := f.measurableSet_fiber i.val
  have hfin (i : I) : μ (S i) ≠ ∞ := by
    have hi : i.val ≠ 0 := (Finset.mem_erase.mp i.property).1
    by_cases h₁ : i.val.1 = 0
    · have h₂ : i.val.2 ≠ 0 := fun h₂ => hi (Prod.ext h₁ h₂)
      have hf := b.measure_preimage_lt_top_of_memLp (by norm_num : (2 : ℝ≥0∞) ≠ 0)
        ENNReal.ofNat_ne_top (Lp.simpleFunc.memLp y) i.val.2 h₂
      exact (lt_of_le_of_lt (measure_mono fun g hg => congrArg Prod.snd hg) hf).ne
    · have hf := a.measure_preimage_lt_top_of_memLp (by norm_num : (2 : ℝ≥0∞) ≠ 0)
        ENNReal.ofNat_ne_top (Lp.simpleFunc.memLp x) i.val.1 h₁
      exact (lt_of_le_of_lt (measure_mono fun g hg => congrArg Prod.fst hg) hf).ne
  have hdisj : Pairwise fun i j => Disjoint (S i) (S j) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro g hgi hgj
    exact hij (Subtype.ext (hgi.symm.trans hgj))
  have hpoint (l : H × H → H) (hl : l 0 = 0) (g : G) :
      (∑ i : I, (S i).indicator (fun _ => l i.val) g) = l (f g) := by
    by_cases hg : f g = 0
    · rw [hg, hl]
      apply Finset.sum_eq_zero
      intro i _
      exact indicator_of_notMem (fun hs : f g = i.val =>
        (Finset.mem_erase.mp i.property).1 (hs.symm.trans hg)) _
    · let j : I := ⟨f g, Finset.mem_erase.mpr ⟨hg, SimpleFunc.mem_range_self f g⟩⟩
      rw [Finset.sum_eq_single j, indicator_of_mem (show g ∈ S j from rfl)]
      · intro i _ hij
        exact indicator_of_notMem (fun hs : f g = i.val => hij (Subtype.ext hs.symm)) _
      · simp
  have hrepr (l : H × H → H) (z : V) (hl : l 0 = 0)
      (hz : (z : G → H) =ᵐ[μ] l ∘ f) : z = ∑ i : I, indicatorConstLp 2 (hS i) (hfin i) (l i.val) := by
    apply Lp.ext
    have hsum := (Lp.coeFn_finsetSum Finset.univ
      (fun i : I => indicatorConstLp 2 (hS i) (hfin i) (l i.val))).trans
      (eventuallyEq_sum fun i _ => indicatorConstLp_coeFn
        (p := 2) (hs := hS i) (hμs := hfin i) (c := l i.val))
    filter_upwards [hz, hsum] with g hg₁ hg₂
    have hg₃ : (∑ i : I, indicatorConstLp 2 (hS i) (hfin i) (l i.val) : V) g =
        ∑ i : I, (S i).indicator (fun _ => l i.val) g := by simpa only [Finset.sum_apply] using hg₂
    exact hg₁.trans ((hpoint l hl g).symm.trans hg₃.symm)
  refine ⟨I, inferInstance, S, hS, hfin, hdisj, (fun i => i.val.1), (fun i => i.val.2), ?_, ?_⟩
  · exact hrepr Prod.fst x rfl (Lp.simpleFunc.toSimpleFunc_eq_toFun x).symm
  · exact hrepr Prod.snd y rfl (Lp.simpleFunc.toSimpleFunc_eq_toFun y).symm

end Bost.LocallyCompact
