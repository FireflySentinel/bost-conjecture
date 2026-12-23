module

public import Bost.KK.Graded.TensorConnection
public import Bost.KK.Graded.TensorGrading
public import Bost.KK.Graded.HomogeneousFrame

@[expose] public noncomputable section

open Bost.KK.RealCStar Bost.Statement ContinuousLinearMap Filter TopologicalSpace
open scoped Topology

namespace Bost.Analytic.GradedKasparovCycle

variable {G A B C : Type*} [Group G] [TopologicalSpace G]
  [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra C]
  {α : IsometricAction ℂ G A} {β : IsometricAction ℂ G B} {γ : IsometricAction ℂ G C}
  {κA : CoefficientGrading α} {κB : CoefficientGrading β} {κC : CoefficientGrading γ}
  (d : GradedKasparovCycle κA κB) (c : GradedKasparovCycle κB κC)
  [Fact (IsCStar ℂ B)] [Fact (IsCStar ℂ C)]

local notation "M" => d.E.hilbert
local notation "N" => c.E.hilbert
local notation "H" => c.correspondence.tensorHilbert d.E.hilbert
local notation "D" => HilbertModule.adjointable (H)
local notation "T" => c.correspondence.generalTensorCreation d.E.hilbert
local notation "T'" => c.correspondence.generalTensorCreationAdjoint d.E.hilbert
variable (S : c.E.hilbert.adjointable)
local notation "c₀" => c.correspondence
local notation "K" => HilbertModule.mixedCompactOperators (N) (H)

theorem frameTerm_graded_defect
    (hComm : ∀ b, (S).val*c.representation b-c.representation (κB.grade b)*(S).val ∈ (N).compactOperators)
    (w x : (M).V) (ε : ℂ) (hε : ε=1 ∨ ε=-1)
    (hw : d.grading w=ε • w) :
    (((c₀).tensorFrameTerm (M) (ε • S) w).val ∘L (T) x)-
      ((T) (((M).adjointableRankOne w w).val (d.grading x)) ∘L S.val) ∈ K := by
  let b := (M).inner w x
  have he : ε • κB.grade b=(M).inner w (d.grading x) := by
    have h := (d.grading_inner w x).symm
    rw [hw,(M).inner_smul_left] at h
    rcases hε with rfl|rfl
    · simpa only [star_one,one_smul] using h
    · simp only [star_neg,star_one,neg_smul,one_smul] at h ⊢
      exact neg_eq_iff_eq_neg.mpr h
  have hc := (N).compactOperators.smul_mem ε (hComm b)
  have hEq : (((c₀).tensorFrameTerm (M) (ε • S) w).val ∘L (T) x)-
      ((T) (((M).adjointableRankOne w w).val (d.grading x)) ∘L S.val) =
      ((T) w).comp (ε • (S.val*c.representation b-c.representation (κB.grade b)*S.val)) := by
    ext y
    change (T) w (ε • S.val ((T') w ((T) x y))) -
      (T) ((M).right ((M).inner w (d.grading x)) w) (S.val y) =
      (T) w (ε • (S.val (c.representation b y)-c.representation (κB.grade b) (S.val y)))
    rw [(c₀).generalTensorCreationAdjoint_creation,(c₀).generalTensorCreation_balanced,←he,map_smul,map_smul,map_smul,map_sub,smul_sub]
    exact congrArg _ (map_smul ((T) w) ε _)
  rw [hEq]
  exact (N).comp_compact_mem_mixedCompact (H) ((T) w) ((c₀).generalTensorCreation_rightLinear (M) w) hc

theorem tensorFrameTerm_add (P Q : (N).adjointable) (w : (M).V) :
    (c₀).tensorFrameTerm (M) (P+Q) w=(c₀).tensorFrameTerm (M) P w+(c₀).tensorFrameTerm (M) Q w := by
  apply Subtype.ext
  ext y
  change (T) w (P.val ((T') w y)+Q.val ((T') w y))=(T) w (P.val ((T') w y))+(T) w (Q.val ((T') w y))
  exact map_add ((T) w) _ _

theorem tensorFrameTerm_smul (r : ℂ) (P : (N).adjointable) (w : (M).V) :
    (c₀).tensorFrameTerm (M) (r • P) w=r • (c₀).tensorFrameTerm (M) P w := by
  apply Subtype.ext
  ext y
  change (T) w (r • P.val ((T') w y))=r • (T) w (P.val ((T') w y))
  exact map_smul ((T) w) _ _

theorem frameTerm_half_defect
    (hComm : ∀ b, (S).val*c.representation b-c.representation (κB.grade b)*(S).val ∈ (N).compactOperators)
    (w x : (M).V) (ε : ℂ) (hε : ε=1 ∨ ε=-1)
    (hw : d.grading w=ε • w) :
    ((c₀).tensorFrameTerm (M) ((1/2:ℂ) • (1+ε • S)) w).val.comp ((T) x)-
      (1/2:ℂ) • ((T) (((M).adjointableRankOne w w).val x)+
        ((T) (((M).adjointableRankOne w w).val (d.grading x)) ∘L S.val)) ∈ K := by
  have h := (K).smul_mem (1/2:ℂ) (frameTerm_graded_defect d c S hComm w x ε hε hw)
  have he : ((c₀).tensorFrameTerm (M) (1:(N).adjointable) w).val.comp ((T) x) =
      (T) (((M).adjointableRankOne w w).val x) := by
    ext y
    change (T) w ((T') w ((T) x y))=(T) ((M).right ((M).inner w x) w) y
    rw [(c₀).generalTensorCreationAdjoint_creation,(c₀).generalTensorCreation_balanced]
  rw [tensorFrameTerm_smul,tensorFrameTerm_add]
  change ((1/2:ℂ) • (((c₀).tensorFrameTerm (M) 1 w).val+
      ((c₀).tensorFrameTerm (M) (ε • S) w).val)).comp ((T) x)-_ ∈ K
  rw [smul_comp,add_comp,he,← smul_sub]
  have heq :
      (T) (((M).adjointableRankOne w w).val x) +
      ((c₀).tensorFrameTerm (M) (ε • S) w).val.comp ((T) x)-
      ((T) (((M).adjointableRankOne w w).val x)+
      ((T) (((M).adjointableRankOne w w).val (d.grading x)) ∘L S.val)) =
      ((c₀).tensorFrameTerm (M) (ε • S) w).val.comp ((T) x)-
      ((T) (((M).adjointableRankOne w w).val (d.grading x)) ∘L S.val) := by abel
  rw [heq]
  exact h

theorem finiteFrameHalf_defect
    (hComm : ∀ b, (S).val*c.representation b-c.representation (κB.grade b)*(S).val ∈ (N).compactOperators)
    (a b : ℕ → (M).V)
    (hGrade : ∀ n, d.grading (a n)=a n ∧ d.grading (b n)=-(b n)) (n : ℕ) (x : (M).V) :
    (∑ i ∈ Finset.range n, ((c₀).tensorFrameTerm (M) ((1/2:ℂ) • (1+S)) (a i)+
      (c₀).tensorFrameTerm (M) ((1/2:ℂ) • (1-S)) (b i))).val.comp ((T) x)-
      (1/2:ℂ) • ((T) (((M).frameBlock a b n).val x)+
        ((T) (((M).frameBlock a b n).val (d.grading x)) ∘L S.val)) ∈ K := by
  induction n with
  | zero =>
    simp only [Finset.range_zero,Finset.sum_empty,HilbertModule.frameBlock,ZeroMemClass.coe_zero,
      zero_comp,zero_apply,map_zero,add_zero,smul_zero,sub_zero]
    exact Submodule.zero_mem _
  | succ n ih =>
    have h₁ := frameTerm_half_defect d c S hComm (a n) x 1 (Or.inl rfl) (by rw [one_smul]; exact (hGrade n).1)
    have h₂ := frameTerm_half_defect d c S hComm (b n) x (-1) (Or.inr rfl) (by rw [neg_smul,one_smul]; exact (hGrade n).2)
    rw [one_smul] at h₁
    rw [neg_smul,one_smul,← sub_eq_add_neg] at h₂
    have h := (K).add_mem ((K).add_mem ih h₁) h₂
    unfold HilbertModule.frameBlock at h ⊢
    rw [Finset.sum_range_succ,Finset.sum_range_succ]
    change _ ∈ K
    convert h using 1
    simp only [show ∀ (U V : D), (U+V).val=U.val+V.val from fun _ _ => rfl,
      show ∀ (U V : (M).adjointable) z, (U+V).val z=U.val z+V.val z from fun _ _ _ => rfl,
      map_add,add_comp,smul_add]
    abel

end Bost.Analytic.GradedKasparovCycle
