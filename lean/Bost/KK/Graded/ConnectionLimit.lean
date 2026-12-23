module

public import Bost.KK.Graded.ConnectionFrame
public import Bost.KK.Existence.DominatedLimit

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
local notation "Amp" => c.correspondence.tensorAmpHom d.E.hilbert
variable (S : c.E.hilbert.adjointable)
local notation "c₀" => c.correspondence
local notation "K" => HilbertModule.mixedCompactOperators (N) (H)

theorem exists_gradedConnectionHalf [SeparableSpace (M).V]
    (hComm : ∀ b, (S).val*c.representation b-c.representation (κB.grade b)*(S).val ∈ (N).compactOperators)
    (hP : IsPos ((1/2:ℂ) • ((1 : (N).adjointable)+(S)))) (hP₁ : IsPos ((1 : (N).adjointable)-(1/2:ℂ) • ((1 : (N).adjointable)+(S))))
    (hQ : IsPos ((1/2:ℂ) • ((1 : (N).adjointable)-(S)))) (hQ₁ : IsPos ((1 : (N).adjointable)-(1/2:ℂ) • ((1 : (N).adjointable)-(S)))) :
    ∃ F : D, star F=F ∧ ∀ x : (M).V, F.val.comp ((T) x)-
      (1/2:ℂ) • ((T) x+((T) (d.grading x)).comp (S).val) ∈ (K) := by
  let P := (1/2:ℂ) • (1+(S))
  let Q := (1/2:ℂ) • (1-(S))
  obtain ⟨a,b,hGrade,hu,hs⟩ := d.moduleGrading.exists_homogeneousFrame
  let u := (M).frameBlock a b
  let U (n : ℕ) := (Amp) (u n)
  let W (n : ℕ) := ∑ i ∈ Finset.range n, ((c₀).tensorFrameTerm (M) P (a i)+(c₀).tensorFrameTerm (M) Q (b i))
  let R (n : ℕ) := ∑ i ∈ Finset.range n, ((c₀).tensorFrameTerm (M) (1-P) (a i)+(c₀).tensorFrameTerm (M) (1-Q) (b i))
  have hadd (A B : D) (hA : IsPos A) (hB : IsPos B) := IsPos.add (adjointable_isCStar (H)) hA hB
  have hsum (s : Finset ℕ) (F : ℕ → D) (hF : ∀ i ∈ s, IsPos (F i)) : IsPos (∑ i ∈ s, F i) := by
    classical
    induction s using Finset.induction_on with
    | empty => exact ⟨0,by simp⟩
    | insert i s hi ih =>
      rw [Finset.sum_insert hi]
      exact hadd _ _ (hF _ (Finset.mem_insert_self _ _)) (ih (fun j hj => hF _ (Finset.mem_insert_of_mem hj)))
  have hW₀ (s : Finset ℕ) : IsPos (∑ i ∈ s, ((c₀).tensorFrameTerm (M) P (a i)+(c₀).tensorFrameTerm (M) Q (b i))) :=
    hsum s (fun i => (c₀).tensorFrameTerm (M) P (a i)+(c₀).tensorFrameTerm (M) Q (b i)) fun i _ => hadd _ _ ((c₀).tensorFrameTerm_positive (M) P hP (a i)) ((c₀).tensorFrameTerm_positive (M) Q hQ (b i))
  have hR₀ (s : Finset ℕ) : IsPos (∑ i ∈ s, ((c₀).tensorFrameTerm (M) (1-P) (a i)+(c₀).tensorFrameTerm (M) (1-Q) (b i))) :=
    hsum s (fun i => (c₀).tensorFrameTerm (M) (1-P) (a i)+(c₀).tensorFrameTerm (M) (1-Q) (b i)) fun i _ => hadd _ _ ((c₀).tensorFrameTerm_positive (M) _ hP₁ (a i)) ((c₀).tensorFrameTerm_positive (M) _ hQ₁ (b i))
  have hUR (n : ℕ) : U n-W n=R n := by
    dsimp only [U,u,HilbertModule.frameBlock,W,R]
    rw [map_sum,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    rw [map_add,show (Amp) ((M).adjointableRankOne (a i) (a i))+(Amp) ((M).adjointableRankOne (b i) (b i))-
      ((c₀).tensorFrameTerm (M) P (a i)+(c₀).tensorFrameTerm (M) Q (b i)) =
      ((Amp) ((M).adjointableRankOne (a i) (a i))-(c₀).tensorFrameTerm (M) P (a i))+
      ((Amp) ((M).adjointableRankOne (b i) (b i))-(c₀).tensorFrameTerm (M) Q (b i)) by abel,
      KasparovCorrespondence.tensorFrameTerm_one_sub,KasparovCorrespondence.tensorFrameTerm_one_sub]
  have hU₁ (n : ℕ) : IsPos (1-U n) := by
    obtain ⟨q,hq⟩ := (hu n).2
    exact ⟨(Amp) q,by rw [← map_star,← map_mul,← hq,map_sub,map_one]⟩
  have hW (n : ℕ) : IsPos (W n) ∧ IsPos (1-W n) := by
    refine ⟨hW₀ _,?_⟩
    rw [show 1-W n=1-U n+(U n-W n) by abel,hUR]
    exact hadd _ _ (hU₁ n) (hR₀ _)
  have hDom (n m : ℕ) (hnm : n ≤ m) : IsPos (W m-W n) ∧ IsPos ((U m-U n)-(W m-W n)) := by
    have h₁ : W m-W n=∑ i ∈ Finset.Ico n m, ((c₀).tensorFrameTerm (M) P (a i)+(c₀).tensorFrameTerm (M) Q (b i)) := by
      dsimp only [W]; rw [← Finset.sum_range_add_sum_Ico _ hnm,add_sub_cancel_left]
    have h₂ : (U m-U n)-(W m-W n)=R m-R n := by
      rw [← hUR m,← hUR n]; abel
    constructor
    · rw [h₁]; exact hW₀ _
    · rw [h₂]
      dsimp only [R]; rw [← Finset.sum_range_add_sum_Ico _ hnm,add_sub_cancel_left]
      exact hR₀ _
  have hU := (c₀).tensorStrongAmplification (M) u (fun n => (M).norm_le_one_of_positive _ (hu n).1 (hu n).2) hs
  obtain ⟨F,hF,_,hStrong⟩ := (H).exists_strongLimit_of_dominatedRealPositive W U hW hDom (fun z => (hU z).cauchySeq)
  refine ⟨F,hF,fun x => ?_⟩
  have hComp (n : ℕ) : (U n).val.comp ((T) x)=(T) ((u n).val x) := by
    ext y
    exact KasparovCorrespondence.tensorAmpHom_creation (c₀) (M) _ x y
  have hX : Tendsto (fun n => (T) ((u n).val x)) atTop (𝓝 ((T) x)) := (T).continuous.continuousAt.tendsto.comp (hs x)
  have hUL := (hX.congr (fun n => (hComp n).symm)).cauchySeq
  have hWL := (H).cauchySeq_comp_of_dominatedRealPositive W U hW hDom ((T) x) hUL
  have hFComp := (H).tendsto_comp_of_realStrongLimit W F ((T) x) hStrong hWL
  have hY : Tendsto (fun n => (T) ((u n).val (d.grading x))) atTop (𝓝 ((T) (d.grading x))) :=
    (T).continuous.continuousAt.tendsto.comp (hs (d.grading x))
  have hTail := (hX.add ((continuous_id.clm_comp_const (S).val).continuousAt.tendsto.comp hY)).const_smul (1/2:ℂ)
  refine (Submodule.isClosed_topologicalClosure _).mem_of_tendsto (hFComp.sub hTail) (.of_forall fun n => ?_)
  exact finiteFrameHalf_defect d c S hComm a b hGrade n x

end Bost.Analytic.GradedKasparovCycle
