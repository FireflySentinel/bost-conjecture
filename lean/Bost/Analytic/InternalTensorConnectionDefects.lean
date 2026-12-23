module

public import Bost.Analytic.InternalTensorInfiniteConnection
public import Bost.Analytic.HilbertModuleMixedIdeal
public import Bost.Analytic.HilbertModuleCountableFrame

@[expose] public section

noncomputable section
open ContinuousLinearMap Filter TopologicalSpace
open scoped Topology

namespace Bost.Analytic.KasparovCycle

variable {G B C : Type*} [Group G] [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    [NonUnitalCStarAlgebra C] [PartialOrder C] [StarOrderedRing C]
    {β : IsometricAction ℂ G B} {γ : IsometricAction ℂ G C} (c : KasparovCycle β γ)
    (hunit : c.representation 1 = 1) (M : HilbertModule ℂ B)

local notation "N" => c.E.hilbert
local notation "T" => c.internalTensorHilbertModule hunit M
local notation "π" => c.completedAmplificationHom hunit M

abbrev column (x : M.V) : (N).V →L[ℂ] (T).V :=
  c.tensorCreation hunit M x

local notation "J" => c.column hunit M


theorem compact_after_amplification_of_creation (D : (T).V →L[ℂ] (T).V)
    (hD : ∀ x, D.comp ((J) x) ∈ (N).mixedCompactOperators (T))
    (U : M.adjointable) (hU : U.val ∈ M.compactOperators) :
    D.comp (((π) U).val) ∈ (T).compactOperators := by
  let amp : M.adjointable →L[ℂ] ((T).V →L[ℂ] (T).V) := c.completedAmplificationCLM hunit M
  let L := (ContinuousLinearMap.compL ℂ (T).V (T).V (T).V D).comp amp
  change L U ∈ (T).compactOperators
  refine M.mapsTo_compact_of_adjointable (T) L (fun x y => ?_) hU
  let A : (T).V →L[ℂ] (N).V := c.tensorCreationAdjoint hunit M y
  have h : ((π) (M.adjointableRankOne x y)).val = ((J) x).comp A :=
    c.amplification_rankOne_comp hunit M x y
  change D.comp (((π) (M.adjointableRankOne x y)).val) ∈ (T).compactOperators
  rw [h,← ContinuousLinearMap.comp_assoc]
  exact (T).precomp_mixedCompact (N) (T) A ((J) y) (c.creation_pairing_swapped hunit M y) (hD x)

theorem mixedCompact_creation_of_amplifiedCompacts [SeparableSpace M.V]
    (D : (T).V →L[ℂ] (T).V)
    (hD : ∀ U : M.adjointable, U.val ∈ M.compactOperators →
      D.comp (((π) U).val) ∈ (T).compactOperators) (x : M.V) :
    D.comp ((J) x) ∈ (N).mixedCompactOperators (T) := by
  obtain ⟨e,_,hFrame⟩ := M.exists_countableStrongFrame
  let U (n : ℕ) : M.adjointable := ∑ i ∈ Finset.range n, M.adjointableRankOne (e i) (e i)
  let X : M.V →L[ℂ] (N).V →L[ℂ] (T).V := c.tensorCreationOperatorCLM hunit M
  let Y := ContinuousLinearMap.compL ℂ (N).V (T).V (T).V D
  have hLim : Tendsto (fun n => Y (X ((U n).val x))) atTop (𝓝 (Y (X x))) :=
    (Y.continuous.comp X.continuous).continuousAt.tendsto.comp (hFrame x)
  refine (Submodule.isClosed_topologicalClosure _).mem_of_tendsto hLim (Eventually.of_forall fun n => ?_)
  have hU : (U n).val ∈ M.compactOperators := by
    change M.adjointable.val (∑ i ∈ Finset.range n, M.adjointableRankOne (e i) (e i)) ∈ M.compactOperators
    rw [map_sum]
    exact M.compactOperators.sum_mem fun i _ => M.rankOne_mem_compact (e i) (e i)
  have hA : ((π) (U n)).val.comp ((J) x) = X ((U n).val x) := by
    apply ContinuousLinearMap.ext
    exact c.completedAmplificationOn_creation hunit M (U n) x
  change D.comp (X ((U n).val x)) ∈ (N).mixedCompactOperators (T)
  rw [← hA,← ContinuousLinearMap.comp_assoc]
  exact (N).compact_comp_mem_mixedCompact (T) ((J) x) (c.tensorCreationAdjoint hunit M x)
    (c.tensorCreation_pairing hunit M x) (hD (U n) hU)

theorem compact_connectionSquare_after_amplification (Γ : M.adjointable) (F₂ : (T).adjointable)
    (hConn : ∀ x : M.V, F₂.val.comp ((J) x)-((J) (Γ.val x)).comp c.operator.val ∈
      (N).mixedCompactOperators (T)) (hΓ : Γ*Γ=1)
    (U : M.adjointable) (hU : U.val ∈ M.compactOperators) :
    ((F₂*F₂-1).val).comp (((π) U).val) ∈ (T).compactOperators := by
  refine c.compact_after_amplification_of_creation hunit M (F₂*F₂-1).val (fun x => ?_) U hU
  let E (y : M.V) := F₂.val.comp ((J) y)-((J) (Γ.val y)).comp c.operator.val
  let F := c.operator.val
  let D : (N).V →L[ℂ] (N).V := F.comp F-1
  let I := (N).mixedCompactOperators (T)
  have hD : D ∈ (N).compactOperators := by
    change (F*F-1) ∈ (N).compactOperators
    simpa only [F,hunit,mul_one] using c.compact_square 1
  have hΓx : Γ.val (Γ.val x)=x := congrArg (fun S : M.adjointable => S.val x) hΓ
  have hR : F₂.val.comp (E x)+(E (Γ.val x)).comp F+((J) x).comp D ∈ I := by
    have h₁ := (N).adjointable_postcomp_mixedCompact (T) F₂ (hConn x)
    have h₂ := (N).adjointable_precomp_mixedCompact (T) c.operator (hConn (Γ.val x))
    have h₃ := (N).comp_compact_mem_mixedCompact (T) ((J) x)
      (fun y b => (c.tensorCreation_right hunit M x y b).symm) hD
    exact I.add_mem (I.add_mem h₁ h₂) h₃
  have he : (F₂*F₂-1).val.comp ((J) x) =
      F₂.val.comp (E x)+(E (Γ.val x)).comp F+((J) x).comp D := by
    change (F₂.val.comp F₂.val-1).comp ((J) x) = _
    simp only [E,D,sub_comp,comp_sub,ContinuousLinearMap.comp_assoc,ContinuousLinearMap.one_def,
      id_comp,comp_id,hΓx,F]
    abel
  rw [he]
  exact hR

theorem compact_connectionCommutator_after_amplification (Γ : M.adjointable) (F₂ : (T).adjointable)
    (hConn : ∀ x : M.V, F₂.val.comp ((J) x)-((J) (Γ.val x)).comp c.operator.val ∈
      (N).mixedCompactOperators (T)) (S : M.adjointable) (s : ℂ)
    (hS : Γ*S=s • (S*Γ)) (U : M.adjointable) (hU : U.val ∈ M.compactOperators) :
    (F₂*((π) S)-s • (((π) S)*F₂)).val.comp (((π) U).val) ∈
      (T).compactOperators := by
  refine c.compact_after_amplification_of_creation hunit M (F₂*((π) S)-s • (((π) S)*F₂)).val
    (fun x => ?_) U hU
  let A := (π) S
  let F := c.operator.val
  let E (y : M.V) := F₂.val.comp ((J) y)-((J) (Γ.val y)).comp F
  let I := (N).mixedCompactOperators (T)
  have hA (y : M.V) : A.val.comp ((J) y) = (J) (S.val y) := by
    apply ContinuousLinearMap.ext
    exact c.completedAmplificationOn_creation hunit M S y
  have hΓS : Γ.val (S.val x) = s • (S.val (Γ.val x)) :=
    congrArg (fun R : M.adjointable => R.val x) hS
  have hJ : (J) (Γ.val (S.val x)) = s • (J) (S.val (Γ.val x)) := by
    let L := c.tensorCreationOperatorCLM hunit M
    change L (Γ.val (S.val x)) = s • L (S.val (Γ.val x))
    rw [hΓS,map_smul]
  have he : (F₂.val.comp A.val-s • A.val.comp F₂.val).comp ((J) x) =
      E (S.val x)-s • A.val.comp (E x) := by
    simp only [E,sub_comp,smul_comp,ContinuousLinearMap.comp_assoc,hA,comp_sub]
    have hAJ : A.val.comp (((J) (Γ.val x)).comp F) = ((J) (S.val (Γ.val x))).comp F := calc
      _ = (A.val.comp ((J) (Γ.val x))).comp F := (ContinuousLinearMap.comp_assoc _ _ _).symm
      _ = _ := congrArg (fun L : (N).V →L[ℂ] (T).V => L.comp F) (hA _)
    rw [hAJ,hJ,smul_comp,smul_sub]
    abel
  change (F₂.val.comp A.val-s • A.val.comp F₂.val).comp ((J) x) ∈ I
  rw [he]
  exact I.sub_mem (hConn (S.val x))
    (I.smul_mem s ((N).adjointable_postcomp_mixedCompact (T) A (hConn x)))

end Bost.Analytic.KasparovCycle
