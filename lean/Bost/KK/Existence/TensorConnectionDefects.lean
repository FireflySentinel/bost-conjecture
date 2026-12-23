module

public import Bost.KK.Existence.TensorRepresentation
public import Bost.KK.Existence.TensorFrame
public import Bost.Analytic.HilbertModuleMixedIdeal
public import Bost.Analytic.InternalTensorConnectionEquivariance

@[expose] public noncomputable section

namespace Bost.Analytic.KasparovCycle

open Bost.KK.Fiber Bost.Statement ContinuousLinearMap Filter TopologicalSpace Bost.KK.Uniqueness
open scoped Topology

variable {𝕜 : Type} [RCLike 𝕜] {G B C : Type*} [Group G]
  [NonUnitalNormedRing B] [NormedSpace 𝕜 B] [StarRing B] [CStarRing B] [StarModule 𝕜 B]
  [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)]
  [NonUnitalNormedRing C] [NormedSpace 𝕜 C] [StarRing C] [CStarRing C] [StarModule 𝕜 C]
  [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C] [CompleteSpace C] [Fact (IsCStar 𝕜 C)]
  {β : IsometricAction 𝕜 G B} {γ : IsometricAction 𝕜 G C} (c : KasparovCycle β γ)
  (M : HilbertModule 𝕜 B)


local notation "N" => c.E.hilbert
local notation "T" => c.tensorHilbert M
local notation "J" => c.generalTensorCreation M
local notation "π" => c.tensorAmpHom M

set_option backward.isDefEq.respectTransparency false

theorem generalTensorCreation_swapped (x : M.V) (y : (T).V) (z : (N).V) :
    (N).inner (c.generalTensorCreationAdjoint M x y) z=(T).inner y (J x z) := by
  simpa only [(N).inner_star,(T).inner_star] using congrArg star (c.generalTensorCreation_isAdjoint M x z y).symm

def tensorAmpCLM : M.adjointable →L[𝕜] ((T).V →L[𝕜] (T).V) :=
  ({toFun := fun S => ((π) S).val, map_add' := fun S R => congrArg Subtype.val ((π).map_add' S R),
    map_smul' := fun r S => congrArg Subtype.val ((π).toAlgHom.toLinearMap.map_smul r S)} : M.adjointable →ₗ[𝕜] ((T).V →L[𝕜] (T).V)).mkContinuous
    1 (fun S => (c.tensorAmp_norm_le M S).trans_eq (one_mul _).symm)

theorem generalTensorCreation_comp_localCompact (hM : M.CountablyGenerated) (D : (N).V →L[𝕜] (N).V)
    (hD : ∀ b, c.representation b*D ∈ (N).compactOperators) (x : M.V) :
    (J x).comp D ∈ (N).mixedCompactOperators (T) := by
  obtain ⟨z,hz⟩ := hM
  let K := (N).mixedCompactOperators (T)
  let L := ((ContinuousLinearMap.compL 𝕜 (N).V (N).V (T).V).flip D).comp (J)
  have hSpan : Submodule.span 𝕜 {w : M.V | ∃ i b, M.right b (z i)=w} ≤ K.comap L.toLinearMap := by
    rw [Submodule.span_le]
    rintro _ ⟨i,b,rfl⟩
    change (J (M.right b (z i))).comp D ∈ K
    have he : J (M.right b (z i))=(J (z i)).comp (c.representation b) := by
      ext y
      exact c.generalTensorCreation_balanced M b (z i) y
    rw [he,comp_assoc]
    exact (N).comp_compact_mem_mixedCompact (T) (J (z i)) (fun y b => c.generalTensorCreation_right M _ y b) (hD b)
  exact closure_minimal hSpan ((Submodule.isClosed_topologicalClosure _).preimage L.continuous) (hz x)

theorem generalTensorCreation_localSquare (hM : M.CountablyGenerated) (x : M.V) :
    (J x).comp (c.operator.val*c.operator.val-1) ∈ (N).mixedCompactOperators (T) := by
  apply c.generalTensorCreation_comp_localCompact M hM
  intro b
  have hL : c.representation b*(c.operator.val*c.operator.val-1)=
      (c.operator.val*c.operator.val-1)*c.representation b-
        c.operator.val*(c.operator.val*c.representation b-c.representation b*c.operator.val)-
        (c.operator.val*c.representation b-c.representation b*c.operator.val)*c.operator.val := by noncomm_ring
  rw [hL]
  exact (N).compactOperators.sub_mem ((N).compactOperators.sub_mem (c.compact_square b)
    ((N).adjointable_mul_mem_compact c.operator (c.compact_commutator b)))
      ((N).mul_adjointable_mem_compact c.operator (c.compact_commutator b))

theorem tensorCompact_after_amplification_of_creation (D : (T).V →L[𝕜] (T).V)
    (hD : ∀ x, D.comp ((J) x) ∈ (N).mixedCompactOperators (T))
    (U : M.adjointable) (hU : U.val ∈ M.compactOperators) :
    D.comp (((π) U).val) ∈ (T).compactOperators := by
  let amp : M.adjointable →L[𝕜] ((T).V →L[𝕜] (T).V) := c.tensorAmpCLM M
  let L := (ContinuousLinearMap.compL 𝕜 (T).V (T).V (T).V D).comp amp
  change L U ∈ (T).compactOperators
  refine M.mapsTo_compact_of_adjointable (T) L (fun x y => ?_) hU
  let A : (T).V →L[𝕜] (N).V := c.generalTensorCreationAdjoint M y
  have h : ((π) (M.adjointableRankOne x y)).val = ((J) x).comp A :=
    c.tensorAmpRankOne M x y
  change D.comp (((π) (M.adjointableRankOne x y)).val) ∈ (T).compactOperators
  rw [h,← ContinuousLinearMap.comp_assoc]
  exact (T).precomp_mixedCompact (N) (T) A ((J) y) (c.generalTensorCreation_swapped M y) (hD x)

theorem tensorMixedCompact_creation_of_amplifiedCompacts [SeparableSpace M.V]
    (D : (T).V →L[𝕜] (T).V)
    (hD : ∀ U : M.adjointable, U.val ∈ M.compactOperators →
      D.comp (((π) U).val) ∈ (T).compactOperators) (x : M.V) :
    D.comp ((J) x) ∈ (N).mixedCompactOperators (T) := by
  obtain ⟨a,b,_,hFrame⟩ := M.exists_realBlockFrame
  let U := M.frameBlock a b
  let X : M.V →L[𝕜] (N).V →L[𝕜] (T).V := c.generalTensorCreation M
  let Y := ContinuousLinearMap.compL 𝕜 (N).V (T).V (T).V D
  have hLim : Tendsto (fun n => Y (X ((U n).val x))) atTop (𝓝 (Y (X x))) :=
    (Y.continuous.comp X.continuous).continuousAt.tendsto.comp (hFrame x)
  refine (Submodule.isClosed_topologicalClosure _).mem_of_tendsto hLim (Eventually.of_forall fun n => ?_)
  have hU : (U n).val ∈ M.compactOperators := by
    let K (i : ℕ) := M.adjointableRankOne (a i) (a i)+M.adjointableRankOne (b i) (b i)
    change (∑ i ∈ Finset.range n,K i).val ∈ M.compactOperators
    have he : (∑ i ∈ Finset.range n,K i).val = ∑ i ∈ Finset.range n,(K i).val := map_sum M.adjointable.val K (Finset.range n)
    rw [he]
    exact M.compactOperators.sum_mem fun i _ => M.compactOperators.add_mem (M.rankOne_mem_compact _ _) (M.rankOne_mem_compact _ _)
  have hA : ((π) (U n)).val.comp ((J) x) = X ((U n).val x) := by
    apply ContinuousLinearMap.ext
    exact c.tensorAmpHom_creation M (U n) x
  change D.comp (X ((U n).val x)) ∈ (N).mixedCompactOperators (T)
  rw [← hA,← ContinuousLinearMap.comp_assoc]
  exact (N).compact_comp_mem_mixedCompact (T) ((J) x) (c.generalTensorCreationAdjoint M x)
    (c.generalTensorCreation_isAdjoint M x) (hD (U n) hU)

theorem tensorCompact_connectionSquare (hM : M.CountablyGenerated) (Γ : M.adjointable) (F₂ : (T).adjointable)
    (hConn : ∀ x : M.V, F₂.val.comp ((J) x)-((J) (Γ.val x)).comp c.operator.val ∈
      (N).mixedCompactOperators (T)) (hΓ : Γ*Γ=1)
    (U : M.adjointable) (hU : U.val ∈ M.compactOperators) :
    ((F₂*F₂-1).val).comp (((π) U).val) ∈ (T).compactOperators := by
  refine c.tensorCompact_after_amplification_of_creation M (F₂*F₂-1).val (fun x => ?_) U hU
  let E (y : M.V) := F₂.val.comp ((J) y)-((J) (Γ.val y)).comp c.operator.val
  let F := c.operator.val
  let D : (N).V →L[𝕜] (N).V := F.comp F-1
  let I := (N).mixedCompactOperators (T)
  have hD := c.generalTensorCreation_localSquare M hM x
  have hΓx : Γ.val (Γ.val x)=x := congrArg (fun S : M.adjointable => S.val x) hΓ
  have hR : F₂.val.comp (E x)+(E (Γ.val x)).comp F+((J) x).comp D ∈ I := by
    have h₁ := (N).adjointable_postcomp_mixedCompact (T) F₂ (hConn x)
    have h₂ := (N).adjointable_precomp_mixedCompact (T) c.operator (hConn (Γ.val x))
    have h₃ : ((J) x).comp D ∈ I := hD
    exact I.add_mem (I.add_mem h₁ h₂) h₃
  have he : (F₂*F₂-1).val.comp ((J) x) =
      F₂.val.comp (E x)+(E (Γ.val x)).comp F+((J) x).comp D := by
    change (F₂.val.comp F₂.val-1).comp ((J) x) = _
    simp only [E,D,sub_comp,comp_sub,ContinuousLinearMap.comp_assoc,ContinuousLinearMap.one_def,
      id_comp,comp_id,hΓx,F]
    abel
  rw [he]
  exact hR

theorem tensorCompact_connectionCommutator (Γ : M.adjointable) (F₂ : (T).adjointable)
    (hConn : ∀ x : M.V, F₂.val.comp ((J) x)-((J) (Γ.val x)).comp c.operator.val ∈
      (N).mixedCompactOperators (T)) (S : M.adjointable) (s : 𝕜)
    (hS : Γ*S=s • (S*Γ)) (U : M.adjointable) (hU : U.val ∈ M.compactOperators) :
    (F₂*((π) S)-s • (((π) S)*F₂)).val.comp (((π) U).val) ∈
      (T).compactOperators := by
  refine c.tensorCompact_after_amplification_of_creation M (F₂*((π) S)-s • (((π) S)*F₂)).val
    (fun x => ?_) U hU
  let A := (π) S
  let F := c.operator.val
  let E (y : M.V) := F₂.val.comp ((J) y)-((J) (Γ.val y)).comp F
  let I := (N).mixedCompactOperators (T)
  have hA (y : M.V) : A.val.comp ((J) y) = (J) (S.val y) := by
    apply ContinuousLinearMap.ext
    exact c.tensorAmpHom_creation M S y
  have hΓS : Γ.val (S.val x) = s • (S.val (Γ.val x)) :=
    congrArg (fun R : M.adjointable => R.val x) hS
  have hJ : (J) (Γ.val (S.val x)) = s • (J) (S.val (Γ.val x)) := by
    let L := c.generalTensorCreation M
    change L (Γ.val (S.val x)) = s • L (S.val (Γ.val x))
    rw [hΓS,map_smul]
  have he : (F₂.val.comp A.val-s • A.val.comp F₂.val).comp ((J) x) =
      E (S.val x)-s • A.val.comp (E x) := by
    simp only [E,sub_comp,smul_comp,ContinuousLinearMap.comp_assoc,hA,comp_sub]
    have hAJ : A.val.comp (((J) (Γ.val x)).comp F) = ((J) (S.val (Γ.val x))).comp F := calc
      _ = (A.val.comp ((J) (Γ.val x))).comp F := (ContinuousLinearMap.comp_assoc _ _ _).symm
      _ = _ := congrArg (fun L : (N).V →L[𝕜] (T).V => L.comp F) (hA _)
    rw [hAJ,hJ,smul_comp,smul_sub]
    abel
  change (F₂.val.comp A.val-s • A.val.comp F₂.val).comp ((J) x) ∈ I
  rw [he]
  exact I.sub_mem (hConn (S.val x))
    (I.smul_mem s ((N).adjointable_postcomp_mixedCompact (T) A (hConn x)))

end Bost.Analytic.KasparovCycle
