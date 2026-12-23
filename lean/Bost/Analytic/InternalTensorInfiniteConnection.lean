module

public import Bost.Analytic.InternalTensorFrameConnection
public import Bost.Analytic.InternalTensorAmplification
public import Bost.Analytic.HilbertModuleCompactNondegenerate
public import Bost.Analytic.HilbertModulePositive
public import Bost.Analytic.HilbertModuleStrongComposition

@[expose] public section

noncomputable section
open Filter ContinuousLinearMap OAI.LittleFinitistic
open scoped Topology CStarAlgebra

namespace Bost.Analytic.KasparovCycle

variable {G B C : Type*} [Group G] [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    [NonUnitalCStarAlgebra C] [PartialOrder C] [StarOrderedRing C]
    {β : IsometricAction ℂ G B} {γ : IsometricAction ℂ G C} (c : KasparovCycle β γ)
    (hunit : c.representation 1 = 1) (M : HilbertModule ℂ B)

local notation "N" => c.E.hilbert
local notation "T" => c.internalTensorHilbertModule hunit M
local notation "J" => c.tensorCreation hunit M
local notation "J'" => c.tensorCreationAdjoint hunit M
local notation "π" => c.completedAmplificationHom hunit M
local instance frameFirstOrder : PartialOrder M.adjointable := CStarAlgebra.spectralOrder _
local instance frameFirstStarOrder : StarOrderedRing M.adjointable := CStarAlgebra.spectralOrderedRing _
local instance frameSecondOrder : PartialOrder (N).adjointable := CStarAlgebra.spectralOrder _
local instance frameSecondStarOrder : StarOrderedRing (N).adjointable := CStarAlgebra.spectralOrderedRing _
local instance frameTensorOrder : PartialOrder (T).adjointable := CStarAlgebra.spectralOrder _
local instance frameTensorStarOrder : StarOrderedRing (T).adjointable := CStarAlgebra.spectralOrderedRing _


def tensorCreationOperatorCLM : M.V →L[ℂ] (N).V →L[ℂ] (T).V :=
  ({ toFun := (J)
     map_add' x y := ContinuousLinearMap.ext fun z => map_add (c.tensorCreationLeft hunit M z) x y
     map_smul' r x := ContinuousLinearMap.ext fun z => map_smul (c.tensorCreationLeft hunit M z) r x } :
     M.V →ₗ[ℂ] (N).V →L[ℂ] (T).V).mkContinuous 1
       (fun x => (c.norm_tensorCreation_le hunit M x).trans_eq (one_mul _).symm)

theorem amplification_rankOne_comp (x y : M.V) :
    ((π) (M.adjointableRankOne x y)).val = ((J) x).comp ((J') y) := by
  apply c.tensorOperator_ext hunit M
  intro z w
  change c.completedAmplificationOn hunit M (M.adjointableRankOne x y) ((J) z w) =
    (J) x ((J') y ((J) z w))
  rw [c.completedAmplificationOn_creation,c.tensorCreationAdjoint_tmul]
  exact c.tensorCreation_balance hunit M (M.inner y z) x w

theorem creation_pairing_swapped (x : M.V) (u : (T).V) (v : (N).V) :
    (N).inner ((J') x u) v = (T).inner u ((J) x v) := by
  let X : (N).V →L[ℂ] (T).V := (J) x
  let Y : (T).V →L[ℂ] (N).V := (J') x
  change (N).inner (Y u) v = (T).inner u (X v)
  have h : (T).inner (X v) u = (N).inner v (Y u) := c.tensorCreation_pairing hunit M x v u
  rw [← (N).inner_star,← h,(T).inner_star]

private def frameTerm (P : (N).adjointable) (x : M.V) : (T).adjointable :=
  ⟨((J) x).comp (P.val.comp ((J') x)),
    ((J) x).comp ((star P).val.comp ((J') x)), fun _ _ =>
      (c.tensorCreation_pairing hunit M x _ _).trans
        (((N).isAdjoint_star P _ _).trans (c.creation_pairing_swapped hunit M x _ _))⟩

private theorem frameTerm_star (P : (N).adjointable) (x : M.V) (hF : IsSelfAdjoint P) :
    IsSelfAdjoint (c.frameTerm hunit M P x) := by
  apply Subtype.ext
  refine ((T).isAdjoint_star (c.frameTerm hunit M P x)).unique (fun u v => ?_)
  change (T).inner ((J) x (P.val ((J') x u))) v = (T).inner u ((J) x (P.val ((J') x v)))
  have h := (N).isAdjoint_star P ((J') x u) ((J') x v)
  rw [hF.star_eq] at h
  exact (c.tensorCreation_pairing hunit M x _ _).trans
    (h.trans (c.creation_pairing_swapped hunit M x _ _))

private theorem frameTerm_bounds (P : (N).adjointable) (x : M.V) (hF : 0 ≤ P) (hF₁ : P ≤ 1) :
    0 ≤ c.frameTerm hunit M P x ∧ c.frameTerm hunit M P x ≤ (π) (M.adjointableRankOne x x) := by
  let W := c.frameTerm hunit M P x
  let R := (π) (M.adjointableRankOne x x)
  have hW := c.frameTerm_star hunit M P x (IsSelfAdjoint.of_nonneg hF)
  have hR : IsSelfAdjoint R := (IsSelfAdjoint.of_nonneg (M.adjointableRankOne_self_nonneg x)).map (π)
  refine ⟨((T).nonneg_iff_inner_apply_nonneg W hW).mpr ?_,sub_nonneg.mp (((T).nonneg_iff_inner_apply_nonneg
    (R-W) (hR.sub hW)).mpr ?_)⟩
  · intro y
    change 0 ≤ (T).inner y ((J) x (P.val ((J') x y)))
    rw [← c.creation_pairing_swapped]
    exact (N).inner_apply_nonneg_of_nonneg P hF _
  · intro y
    let X : (N).V →L[ℂ] (T).V := (J) x
    let Y : (T).V →L[ℂ] (N).V := (J') x
    change 0 ≤ (T).inner y (R.val y - X (P.val (Y y)))
    have hR : R.val = X.comp Y := c.amplification_rankOne_comp hunit M x x
    have h (z : (N).V) : (N).inner (Y y) z = (T).inner y (X z) :=
      c.creation_pairing_swapped hunit M x y z
    rw [hR,(T).inner_sub_right,ContinuousLinearMap.comp_apply,← h,← h,← (N).inner_sub_right]
    exact (N).inner_apply_nonneg_of_nonneg (1-P) (sub_nonneg.mpr hF₁) _

private theorem strongAmplificationOfFrame (u : ℕ → M.adjointable) (h₀ : ∀ n, 0 ≤ u n)
    (h₁ : ∀ n, u n ≤ 1) (hU : ∀ x, Tendsto (fun n => (u n).val x) atTop (𝓝 x)) :
    ∀ x, Tendsto (fun n => ((π) (u n)).val x) atTop (𝓝 x) := by
  let := M.rightCoefficientModule
  let := c.leftCoefficientModule hunit
  let L : c.balancedTensor hunit M →ₗ[ℂ] (T).V := (c.tensorInclusion hunit M).toLinearMap.comp
    (c.tensorRadical hunit M).mkQ
  have hL : DenseRange L := (c.dense_tensorInclusion hunit M).comp
    (Submodule.mkQ_surjective _).denseRange (c.tensorInclusion hunit M).continuous
  have hNorm (n : ℕ) : ‖(π) (u n)‖ ≤ 1 :=
    (NonUnitalStarAlgHom.norm_apply_le (π) (u n)).trans
      ((CStarAlgebra.norm_le_norm_of_le_of_nonneg (h₁ n) (h₀ n)).trans
        (show ‖(1 : M.adjointable)‖ ≤ 1 from ContinuousLinearMap.norm_id_le))
  refine (T).tendsto_contraction_apply_of_denseRange L hL (fun n => (π) (u n)) hNorm ?_
  intro p
  induction p using BalancedTensor.induction_on with
  | hz => simpa only [map_zero] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : (T).V)) atTop (𝓝 0))
  | ht x y =>
    have h : Tendsto (fun n => (J) ((u n).val x) y) atTop (𝓝 ((J) x y)) :=
      (c.tensorCreationLeft hunit M y).continuous.continuousAt.tendsto.comp (hU x)
    change Tendsto (fun n => c.completedAmplificationOn hunit M (u n) ((J) x y)) atTop (𝓝 ((J) x y))
    simpa only [c.completedAmplificationOn_creation] using h
  | ha p q hp hq => simpa only [map_add] using hp.add hq

private def finiteFrameEnd (e : ℕ → M.V) (n : ℕ) : M.adjointable :=
  ∑ i ∈ Finset.range n, M.adjointableRankOne (e i) (e i)

private def finiteFrameConnection (P : (N).adjointable) (e : ℕ → M.V) (n : ℕ) : (T).adjointable :=
  ∑ i ∈ Finset.range n, c.frameTerm hunit M P (e i)

private theorem finiteFrameConnection_bounds (P : (N).adjointable) (e : ℕ → M.V)
    (h₁ : ∀ n, finiteFrameEnd M e n ≤ 1) (hF : 0 ≤ P) (hF₁ : P ≤ 1) :
    let U (n : ℕ) := (π) (finiteFrameEnd M e n)
    let W := c.finiteFrameConnection hunit M P e
    (∀ n, 0 ≤ W n ∧ W n ≤ 1) ∧
      (∀ n m : ℕ, n ≤ m → 0 ≤ W m-W n ∧ W m-W n ≤ U m-U n) := by
  let u := finiteFrameEnd M e
  let U (n : ℕ) := (π) (u n)
  let W := c.finiteFrameConnection hunit M P e
  have hTerm := fun i => c.frameTerm_bounds hunit M P (e i) hF hF₁
  have hUp (w : M.adjointable) (hw : 0 ≤ w) : 0 ≤ (π) w := by
    obtain ⟨z,hz⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hw
    rw [hz,map_mul,map_star]
    exact star_mul_self_nonneg _
  have hU₁ (n : ℕ) : U n ≤ 1 := by
    apply sub_nonneg.mp
    simpa only [U,map_sub,map_one] using hUp (1-u n) (sub_nonneg.mpr (h₁ n))
  have hU'Sum (n : ℕ) : U n = ∑ i ∈ Finset.range n, (π) (M.adjointableRankOne (e i) (e i)) :=
    map_sum (π) _ _
  have hW (n : ℕ) : 0 ≤ W n ∧ W n ≤ 1 := by
    refine ⟨Finset.sum_nonneg (fun i _ => (hTerm i).1),?_⟩
    exact (Finset.sum_le_sum (fun i _ => (hTerm i).2)).trans (hU'Sum n ▸ hU₁ n)
  have hDom (n m : ℕ) (hn : n ≤ m) : 0 ≤ W m-W n ∧ W m-W n ≤ U m-U n := by
    have h₀ : W m-W n = ∑ i ∈ Finset.Ico n m, c.frameTerm hunit M P (e i) := by
      unfold W finiteFrameConnection
      rw [← Finset.sum_range_add_sum_Ico _ hn,add_sub_cancel_left]
    have h₂ : U m-U n = ∑ i ∈ Finset.Ico n m, (π) (M.adjointableRankOne (e i) (e i)) := by
      rw [hU'Sum m,hU'Sum n]
      rw [← Finset.sum_range_add_sum_Ico _ hn,add_sub_cancel_left]
    rw [h₀,h₂]
    exact ⟨Finset.sum_nonneg (fun i _ => (hTerm i).1),Finset.sum_le_sum (fun i _ => (hTerm i).2)⟩
  exact ⟨hW,hDom⟩

theorem exists_connection_of_strongFrame (P : (N).adjointable)
    (hCompact : ∀ b, P.val*c.representation b-c.representation b*P.val ∈ (N).compactOperators)
    (e : ℕ → M.V)
    (h₁ : ∀ n, (∑ i ∈ Finset.range n, M.adjointableRankOne (e i) (e i)) ≤ 1)
    (hFrame : ∀ x, Tendsto (fun n => (∑ i ∈ Finset.range n, M.adjointableRankOne (e i) (e i)).val x)
      atTop (𝓝 x))
    (hF : 0 ≤ P) (hF₁ : P ≤ 1) :
    ∃ F : (T).adjointable, IsSelfAdjoint F ∧ ‖F‖ ≤ 1 ∧
      ∀ x, F.val.comp ((J) x) - (show (N).V →L[ℂ] (T).V from (J) x).comp P.val ∈ (N).mixedCompactOperators (T) := by
  let u := finiteFrameEnd M e
  let U (n : ℕ) := (π) (u n)
  let W := c.finiteFrameConnection hunit M P e
  have hU₀ (n : ℕ) : 0 ≤ u n := Finset.sum_nonneg (fun i _ => M.adjointableRankOne_self_nonneg _)
  obtain ⟨hW,hDom⟩ := c.finiteFrameConnection_bounds hunit M P e h₁ hF hF₁
  have hUStrong := c.strongAmplificationOfFrame hunit M u hU₀ h₁ hFrame
  obtain ⟨F,hFstar,hFnorm,hStrong⟩ := (T).exists_strongLimit_of_dominatedPositive W U hW hDom
    (fun x => (hUStrong x).cauchySeq)
  refine ⟨F,hFstar,hFnorm,fun x => ?_⟩
  have hUCreation (n : ℕ) : (U n).val.comp ((J) x) = (J) ((u n).val x) := by
    apply ContinuousLinearMap.ext
    exact c.completedAmplificationOn_creation hunit M (u n) x
  let X : M.V →L[ℂ] (N).V →L[ℂ] (T).V := c.tensorCreationOperatorCLM hunit M
  have hX : Tendsto (fun n => X ((u n).val x)) atTop (𝓝 (X x)) :=
    X.continuous.continuousAt.tendsto.comp (hFrame x)
  have hUL : CauchySeq fun n => (U n).val.comp ((J) x) :=
    (hX.congr (fun n => (hUCreation n).symm)).cauchySeq
  have hWL := (T).cauchySeq_comp_of_dominatedPositive W U hW hDom ((J) x) hUL
  have hComp := (T).tendsto_comp_of_strongLimit W F ((J) x) hStrong hWL
  have hTail : Tendsto (fun n => (X ((u n).val x)).comp P.val) atTop (𝓝 ((X x).comp P.val)) :=
    (continuous_id.clm_comp_const P.val).continuousAt.tendsto.comp hX
  refine (Submodule.isClosed_topologicalClosure _).mem_of_tendsto (hComp.sub hTail) (Eventually.of_forall fun n => ?_)
  have hSum : (W n).val = c.frameConnectionOperatorWith hunit M P (fun j : Fin n => e j) := by
    calc
      _ = ∑ i ∈ Finset.range n, (c.frameTerm hunit M P (e i)).val :=
        map_sum (T).adjointable.val _ _
      _ = _ := (Fin.sum_univ_eq_sum_range (fun i => (c.frameTerm hunit M P (e i)).val) n).symm
  have hxSum : (u n).val x = ∑ j : Fin n, M.right (M.inner (e j) x) (e j) := by
    calc
      _ = (∑ i ∈ Finset.range n, M.rankOne (e i) (e i)) x :=
        congrArg (fun L : M.V →L[ℂ] M.V => L x) (map_sum M.adjointable.val _ _)
      _ = _ := by
        rw [sum_apply]
        exact (Fin.sum_univ_eq_sum_range _ n).symm
  change (W n).val.comp (X x) - (X ((u n).val x)).comp P.val ∈ _
  rw [hSum,hxSum]
  exact c.partialFrameConnectionWith_comp_creation_mem_mixedCompact hunit M P hCompact (fun j : Fin n => e j) x

end Bost.Analytic.KasparovCycle
