module

public import Bost.KK.Graded.TensorRepresentation
public import Bost.Analytic.HilbertModuleCountableFrame
public import Bost.Analytic.HilbertModuleMixedIdeal
public import Bost.Analytic.InternalTensorConnectionEquivariance

@[expose] public noncomputable section

namespace Bost.Analytic.GradedKasparovCycle

open Bost.KK.Fiber Bost.Statement ContinuousLinearMap Filter TopologicalSpace Bost.KK.Uniqueness
open scoped Topology

variable {G B C : Type*} [Group G] [TopologicalSpace G]
  [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra C]
  [Fact (IsCStar ℂ B)] [Fact (IsCStar ℂ C)]
  {β : IsometricAction ℂ G B} {γ : IsometricAction ℂ G C}
  {κB : CoefficientGrading β} {κC : CoefficientGrading γ}
  (c : GradedKasparovCycle κB κC) (M : HilbertModule ℂ B)

local notation "N" => c.correspondence.E.hilbert
local notation "T" => c.correspondence.tensorHilbert M
local notation "J" => c.correspondence.generalTensorCreation M
local notation "π" => c.correspondence.tensorAmpHom M

theorem generalTensorCreation_swapped (x : M.V) (y : (T).V) (z : (N).V) :
    (N).inner (c.correspondence.generalTensorCreationAdjoint M x y) z=(T).inner y (J x z) := by
  simpa only [(N).inner_star,(T).inner_star] using congrArg star (c.correspondence.generalTensorCreation_isAdjoint M x z y).symm

def tensorAmpCLM : M.adjointable →L[ℂ] ((T).V →L[ℂ] (T).V) :=
  ((T).adjointable.val.toLinearMap.comp (π).toAlgHom.toLinearMap).mkContinuous
    1 (fun S => (c.correspondence.tensorAmp_norm_le M S).trans_eq (one_mul _).symm)

theorem generalTensorCreation_comp_localCompact (hM : M.CountablyGenerated) (D : (N).V →L[ℂ] (N).V)
    (hD : ∀ b, c.representation b*D ∈ (N).compactOperators) (x : M.V) :
    (J x).comp D ∈ (N).mixedCompactOperators (T) := by
  obtain ⟨z,hz⟩ := hM
  let K := (N).mixedCompactOperators (T)
  let L := ((ContinuousLinearMap.compL ℂ (N).V (N).V (T).V).flip D).comp (J)
  have hSpan : Submodule.span ℂ {w : M.V | ∃ i b, M.right b (z i)=w} ≤ K.comap L.toLinearMap := by
    rw [Submodule.span_le]
    rintro _ ⟨i,b,rfl⟩
    change (J (M.right b (z i))).comp D ∈ K
    have he : J (M.right b (z i))=(J (z i)).comp (c.representation b) := by
      ext y
      exact c.correspondence.generalTensorCreation_balanced M b (z i) y
    rw [he,comp_assoc]
    exact (N).comp_compact_mem_mixedCompact (T) (J (z i)) (fun y b => c.correspondence.generalTensorCreation_right M _ y b) (hD b)
  exact closure_minimal hSpan ((Submodule.isClosed_topologicalClosure _).preimage L.continuous) (hz x)

theorem generalTensorCreation_localSquare (hc : star c.operator=c.operator)
    (hM : M.CountablyGenerated) (x : M.V) :
    (J x).comp (c.operator.val*c.operator.val-1) ∈ (N).mixedCompactOperators (T) := by
  apply c.generalTensorCreation_comp_localCompact M hM
  intro b
  let A := c.correspondence.repAdj (star b)
  let D := c.operator*c.operator-1
  have hD : star D=D := by dsimp [D]; rw [star_sub,star_mul,hc,star_one]
  have hK : (D*A).val ∈ (N).compactOperators := c.compact_square (star b)
  have h := star_val_mem_compact (N) hK
  rw [star_mul,hD,show star A=c.correspondence.repAdj b by
    dsimp [A]; rw [KasparovCorrespondence.repAdj_star,star_star]] at h
  exact h

theorem tensorCompact_after_amplification_of_creation (D : (T).V →L[ℂ] (T).V)
    (hD : ∀ x, D.comp ((J) x) ∈ (N).mixedCompactOperators (T))
    (U : M.adjointable) (hU : U.val ∈ M.compactOperators) :
    D.comp (((π) U).val) ∈ (T).compactOperators := by
  let amp : M.adjointable →L[ℂ] ((T).V →L[ℂ] (T).V) := c.tensorAmpCLM M
  let L := (ContinuousLinearMap.compL ℂ (T).V (T).V (T).V D).comp amp
  change L U ∈ (T).compactOperators
  refine M.mapsTo_compact_of_adjointable (T) L (fun x y => ?_) hU
  let A : (T).V →L[ℂ] (N).V := c.correspondence.generalTensorCreationAdjoint M y
  have h : ((π) (M.adjointableRankOne x y)).val = ((J) x).comp A :=
    c.correspondence.tensorAmpRankOne M x y
  change D.comp (((π) (M.adjointableRankOne x y)).val) ∈ (T).compactOperators
  rw [h,← ContinuousLinearMap.comp_assoc]
  exact (T).precomp_mixedCompact (N) (T) A ((J) y) (c.generalTensorCreation_swapped M y) (hD x)

theorem tensorMixedCompact_creation_of_amplifiedCompacts [SeparableSpace M.V]
    (D : (T).V →L[ℂ] (T).V)
    (hD : ∀ U : M.adjointable, U.val ∈ M.compactOperators →
      D.comp (((π) U).val) ∈ (T).compactOperators) (x : M.V) :
    D.comp ((J) x) ∈ (N).mixedCompactOperators (T) := by
  let : PartialOrder B := CStarAlgebra.spectralOrder B
  let : StarOrderedRing B := CStarAlgebra.spectralOrderedRing B
  obtain ⟨a,_,hFrame⟩ := M.exists_countableStrongFrame
  let U (n : ℕ) : M.adjointable := ∑ i ∈ Finset.range n, M.adjointableRankOne (a i) (a i)
  let X : M.V →L[ℂ] (N).V →L[ℂ] (T).V := c.correspondence.generalTensorCreation M
  let Y := ContinuousLinearMap.compL ℂ (N).V (T).V (T).V D
  have hLim : Tendsto (fun n => Y (X ((U n).val x))) atTop (𝓝 (Y (X x))) :=
    (Y.continuous.comp X.continuous).continuousAt.tendsto.comp (hFrame x)
  refine (Submodule.isClosed_topologicalClosure _).mem_of_tendsto hLim (Eventually.of_forall fun n => ?_)
  have hU : (U n).val ∈ M.compactOperators := by
    let K (i : ℕ) := M.adjointableRankOne (a i) (a i)
    let valAdd : M.adjointable →+ (M.V →L[ℂ] M.V) := M.adjointable.val.toLinearMap.toAddMonoidHom
    change (∑ i ∈ Finset.range n,K i).val ∈ M.compactOperators
    have he : (∑ i ∈ Finset.range n,K i).val = ∑ i ∈ Finset.range n,(K i).val :=
      map_sum valAdd K (Finset.range n)
    rw [he]
    exact M.compactOperators.sum_mem fun i _ => M.rankOne_mem_compact (a i) (a i)
  have hA : ((π) (U n)).val.comp ((J) x) = X ((U n).val x) := by
    apply ContinuousLinearMap.ext
    exact c.correspondence.tensorAmpHom_creation M (U n) x
  change D.comp (X ((U n).val x)) ∈ (N).mixedCompactOperators (T)
  rw [← hA,← ContinuousLinearMap.comp_assoc]
  exact (N).compact_comp_mem_mixedCompact (T) ((J) x) (c.correspondence.generalTensorCreationAdjoint M x)
    (c.correspondence.generalTensorCreation_isAdjoint M x) (hD (U n) hU)

theorem tensorCompact_connectionSquare (hc : star c.operator=c.operator) (hM : M.CountablyGenerated) (Γ : M.V →ₗᵢ[ℂ] M.V) (F₂ : (T).adjointable)
    (hConn : ∀ x : M.V, F₂.val.comp ((J) x)-((J) (Γ x)).comp c.operator.val ∈
      (N).mixedCompactOperators (T)) (hΓ : ∀ x, Γ (Γ x)=x)
    (U : M.adjointable) (hU : U.val ∈ M.compactOperators) :
    ((F₂*F₂-1).val).comp (((π) U).val) ∈ (T).compactOperators := by
  refine c.tensorCompact_after_amplification_of_creation M (F₂*F₂-1).val (fun x => ?_) U hU
  let E (y : M.V) := F₂.val.comp ((J) y)-((J) (Γ y)).comp c.operator.val
  let F := c.operator.val
  let D : (N).V →L[ℂ] (N).V := F.comp F-1
  let I := (N).mixedCompactOperators (T)
  have hD := c.generalTensorCreation_localSquare M hc hM x
  have hΓx : Γ (Γ x)=x := hΓ x
  have hR : F₂.val.comp (E x)+(E (Γ x)).comp F+((J) x).comp D ∈ I := by
    have h₁ := (N).adjointable_postcomp_mixedCompact (T) F₂ (hConn x)
    have h₂ := (N).adjointable_precomp_mixedCompact (T) c.operator (hConn (Γ x))
    have h₃ : ((J) x).comp D ∈ I := hD
    exact I.add_mem (I.add_mem h₁ h₂) h₃
  have he : (F₂*F₂-1).val.comp ((J) x) =
      F₂.val.comp (E x)+(E (Γ x)).comp F+((J) x).comp D := by
    change (F₂.val.comp F₂.val-1).comp ((J) x) = _
    simp only [E,D,sub_comp,comp_sub,ContinuousLinearMap.comp_assoc,ContinuousLinearMap.one_def,
      id_comp,comp_id,hΓx,F]
    abel
  rw [he]
  exact hR

theorem tensorCompact_connectionCommutator (Γ : M.V →ₗᵢ[ℂ] M.V) (F₂ : (T).adjointable)
    (hConn : ∀ x : M.V, F₂.val.comp ((J) x)-((J) (Γ x)).comp c.operator.val ∈
      (N).mixedCompactOperators (T)) (S : M.adjointable) (s : ℂ)
    (hS : ∀ x, Γ (S.val x)=s • S.val (Γ x)) (U : M.adjointable) (hU : U.val ∈ M.compactOperators) :
    (F₂*((π) S)-s • (((π) S)*F₂)).val.comp (((π) U).val) ∈
      (T).compactOperators := by
  refine c.tensorCompact_after_amplification_of_creation M (F₂*((π) S)-s • (((π) S)*F₂)).val
    (fun x => ?_) U hU
  let A := (π) S
  let F := c.operator.val
  let E (y : M.V) := F₂.val.comp ((J) y)-((J) (Γ y)).comp F
  let I := (N).mixedCompactOperators (T)
  have hA (y : M.V) : A.val.comp ((J) y) = (J) (S.val y) := by
    apply ContinuousLinearMap.ext
    exact c.correspondence.tensorAmpHom_creation M S y
  have hΓS : Γ (S.val x) = s • (S.val (Γ x)) :=
    hS x
  have hJ : (J) (Γ (S.val x)) = s • (J) (S.val (Γ x)) := by
    let L := c.correspondence.generalTensorCreation M
    change L (Γ (S.val x)) = s • L (S.val (Γ x))
    rw [hΓS,map_smul]
  have he : (F₂.val.comp A.val-s • A.val.comp F₂.val).comp ((J) x) =
      E (S.val x)-s • A.val.comp (E x) := by
    simp only [E,sub_comp,smul_comp,ContinuousLinearMap.comp_assoc,hA,comp_sub]
    have hAJ : A.val.comp (((J) (Γ x)).comp F) = ((J) (S.val (Γ x))).comp F := calc
      _ = (A.val.comp ((J) (Γ x))).comp F := (ContinuousLinearMap.comp_assoc _ _ _).symm
      _ = _ := congrArg (fun L : (N).V →L[ℂ] (T).V => L.comp F) (hA _)
    rw [hAJ,hJ,smul_comp,smul_sub]
    abel
  change (F₂.val.comp A.val-s • A.val.comp F₂.val).comp ((J) x) ∈ I
  rw [he]
  exact I.sub_mem (hConn (S.val x))
    (I.smul_mem s ((N).adjointable_postcomp_mixedCompact (T) A (hConn x)))

end Bost.Analytic.GradedKasparovCycle
