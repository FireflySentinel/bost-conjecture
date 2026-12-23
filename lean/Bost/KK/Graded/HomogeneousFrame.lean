module

public import Bost.KK.Graded.ModuleGrading
public import Bost.Analytic.HilbertModuleCountableFrame
public import Bost.Analytic.HilbertModuleFrameBlock

@[expose] public noncomputable section

open Bost.KK.RealCStar Bost.Statement Filter TopologicalSpace
open scoped Topology

namespace Bost.Analytic.GradedModuleData

variable {G B : Type*} [Group G] [NonUnitalCStarAlgebra B]
  {β : IsometricAction ℂ G B} {ι : CoefficientGrading β}
  {E : EquivariantHilbertModule β} (c : GradedModuleData ι E)

local notation "M" => E.hilbert
local notation "D" => E.hilbert.adjointable
local instance homogeneousFrameBOrder : PartialOrder B := CStarAlgebra.spectralOrder _
local instance homogeneousFrameBStarOrder : StarOrderedRing B := CStarAlgebra.spectralOrderedRing _
local instance homogeneousFrameDOrder : PartialOrder D := CStarAlgebra.spectralOrder _
local instance homogeneousFrameDStarOrder : StarOrderedRing D := CStarAlgebra.spectralOrderedRing _

theorem exists_homogeneousFrame [SeparableSpace (M).V] :
    ∃ a b : ℕ → (M).V, (∀ n, c.grading (a n)=a n ∧ c.grading (b n)=-(b n)) ∧
      (∀ n, IsPos ((M).frameBlock a b n) ∧ IsPos (1-(M).frameBlock a b n)) ∧
      ∀ z, Tendsto (fun n => ((M).frameBlock a b n).val z) atTop (𝓝 z) := by
  obtain ⟨w,hw,hS⟩ := (M).exists_countableStrongFrame
  let a := fun n => c.evenVector (w n)
  let b := fun n => c.oddVector (w n)
  let v (n : ℕ) : D := ∑ i ∈ Finset.range n,(M).adjointableRankOne (w i) (w i)
  have hv (n : ℕ) : 0 ≤ v n := Finset.sum_nonneg fun i _ => (M).adjointableRankOne_self_nonneg _
  have he (n : ℕ) : (M).frameBlock a b n = (1/2:ℂ) • (v n+c.gradeConjHom (v n)) := by
    unfold HilbertModule.frameBlock v
    rw [map_sum,← Finset.sum_add_distrib,Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [c.rankOne_even_odd]
      change _ = (1/2:ℂ) • ((M).adjointableRankOne (w i) (w i)+c.gradeConj ((M).adjointableRankOne (w i) (w i)))
      rw [c.gradeConj_rankOne]
  have hpos (z : D) (hz : 0 ≤ z) : IsPos z :=
    CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hz
  have hmap (z : D) (hz : 0 ≤ z) : 0 ≤ c.gradeConjHom z := by
    obtain ⟨q,hq⟩ := hpos z hz
    rw [hq,map_mul,map_star]
    exact star_mul_self_nonneg _
  have hgc (n : ℕ) : 0 ≤ c.gradeConjHom (v n) := hmap _ (hv n)
  have hgc₁ (n : ℕ) : 0 ≤ 1-c.gradeConjHom (v n) := by
    rw [← map_one c.gradeConjHom,← map_sub]
    exact hmap _ (sub_nonneg.mpr (hw n))
  refine ⟨a,b,fun n => ⟨c.evenVector_grade _,c.oddVector_grade _⟩,fun n => ?_,fun z => ?_⟩
  · rw [he]
    refine ⟨?_,?_⟩
    · rw [show (1/2:ℂ)=((1/2:ℝ):ℂ) by norm_num]
      exact IsPos.smul_real (𝕜:=ℂ) (hpos _ (add_nonneg (hv n) (hgc n))) (by norm_num : (0:ℝ)≤1/2)
    · have heq : 1-(1/2:ℂ) • (v n+c.gradeConjHom (v n)) =
          (1/2:ℂ) • ((1-v n)+(1-c.gradeConjHom (v n))) := by module
      rw [heq,show (1/2:ℂ)=((1/2:ℝ):ℂ) by norm_num]
      exact IsPos.smul_real (𝕜:=ℂ) (hpos _ (add_nonneg (sub_nonneg.mpr (hw n)) (hgc₁ n)))
        (by norm_num : (0:ℝ)≤1/2)
  · have hJ := c.grading.continuous.continuousAt.tendsto.comp (hS (c.grading z))
    rw [c.grading_square] at hJ
    have h := (hS z).add hJ
    have h' := h.const_smul (1/2:ℂ)
    have hz : (1/2:ℂ) • (z+z)=z := by module
    rw [hz] at h'
    refine h'.congr' (.of_forall fun n => ?_)
    change (1/2:ℂ) • ((v n).val z+c.grading ((v n).val (c.grading z))) = ((M).frameBlock a b n).val z
    rw [he]
    rfl

end Bost.Analytic.GradedModuleData
