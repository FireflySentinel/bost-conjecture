module

public import Bost.KK.BottDirac.Spinor
public import Mathlib.MeasureTheory.Function.ContinuousMapDense

@[expose] public noncomputable section

open MeasureTheory Filter Set TopologicalSpace ContinuousLinearMap
open scoped ZeroAtInfty ENNReal BoundedContinuousFunction

namespace Bost.KK.BottDirac

open BottClifford
variable (𝕜 : Type) [RCLike 𝕜]

set_option backward.isDefEq.respectTransparency false

def CompactLpRepresentative :=
  {g : Euc → 𝕜 // HasCompactSupport g ∧ Continuous g ∧ MemLp g 2 (volume : Measure Euc)}

def compactEmbed (g : CompactLpRepresentative 𝕜) : EucL2 𝕜 := g.property.2.2.toLp g.val

theorem dense_compactEmbed : DenseRange (compactEmbed 𝕜) := by
  intro x
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨g,hgc,hg,hgcont,hmem⟩ :=
    (Lp.memLp x).exists_hasCompactSupport_eLpNorm_sub_le (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
      (ε := ENNReal.ofReal (ε/2)) (by positivity)
  refine ⟨compactEmbed 𝕜 ⟨g,hgc,hgcont,hmem⟩,⟨_,rfl⟩,?_⟩
  rw [dist_eq_norm,Lp.norm_def]
  have hAE : ⇑(x - compactEmbed 𝕜 ⟨g,hgc,hgcont,hmem⟩) =ᵐ[volume] (⇑x-g) :=
    (Lp.coeFn_sub _ _).trans (EventuallyEq.rfl.sub hmem.coeFn_toLp)
  rw [eLpNorm_congr_ae hAE]
  exact ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hg).trans_eq (ENNReal.toReal_ofReal (by positivity))).trans_lt (half_lt_self hε)

def compactSpinEmbed (g : Spin → CompactLpRepresentative 𝕜) : HS 𝕜 :=
  WithLp.toLp 2 (fun i => compactEmbed 𝕜 (g i))

theorem dense_compactSpinEmbed : DenseRange (compactSpinEmbed 𝕜) := by
  have h := DenseRange.piMap (fun _ : Spin => dense_compactEmbed 𝕜)
  exact (PiLp.continuousLinearEquiv 2 𝕜 (fun _ : Spin => EucL2 𝕜)).symm.surjective.denseRange.comp h (PiLp.continuous_toLp _ _)

theorem compactSpinEmbed_fixed (g : Spin → CompactLpRepresentative 𝕜) :
    ∃ f : C₀(Euc,𝕜), rep 𝕜 f.toBCF (compactSpinEmbed 𝕜 g) = compactSpinEmbed 𝕜 g := by
  let K := ⋃ i : Spin, tsupport (g i).val
  have hK : IsCompact K := isCompact_iUnion fun i => (g i).property.1
  obtain ⟨χ,hχ1,_,hχc,_⟩ :=
    exists_continuous_one_zero_of_isCompact hK isClosed_empty (disjoint_empty K)
  let f : C₀(Euc,𝕜) := ⟨⟨fun t => (χ t : 𝕜),RCLike.continuous_ofReal.comp χ.continuous⟩,
    (hχc.comp_left RCLike.ofReal_zero).is_zero_at_infty⟩
  refine ⟨f,?_⟩
  apply PiLp.ext
  intro i
  rw [rep,tensorMat_one_apply]
  change mulOp f.toBCF (compactEmbed 𝕜 (g i)) = compactEmbed 𝕜 (g i)
  apply Lp.ext
  filter_upwards [mulOp_ae f.toBCF (compactEmbed 𝕜 (g i)),(g i).property.2.2.coeFn_toLp] with t h1 h2
  change compactEmbed 𝕜 (g i) t = (g i).val t at h2
  rw [h1,h2]
  by_cases ht : t ∈ K
  · change (χ t : 𝕜) * (g i).val t = _
    have hχ : χ t = 1 := hχ1 ht
    rw [hχ,RCLike.ofReal_one,one_mul]
  · have hz : (g i).val t = 0 := by
      by_contra hn
      exact ht (mem_iUnion.mpr ⟨i,subset_tsupport _ hn⟩)
    rw [hz,mul_zero]

theorem dense_rep_range : Dense (range (fun p : C₀(Euc,𝕜) × HS 𝕜 => rep 𝕜 p.1.toBCF p.2)) := by
  have hd : Dense (range (compactSpinEmbed 𝕜)) := dense_compactSpinEmbed 𝕜
  apply hd.mono
  rintro _ ⟨g,rfl⟩
  obtain ⟨f,hf⟩ := compactSpinEmbed_fixed 𝕜 g
  exact ⟨(f,compactSpinEmbed 𝕜 g),hf⟩

end Bost.KK.BottDirac
