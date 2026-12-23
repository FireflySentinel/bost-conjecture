module

public import Bost.KK.Existence.TensorRepresentation
public import Bost.KK.Existence.TensorFrame
public import Bost.KK.Existence.DominatedLimit
public import Bost.Analytic.HilbertModuleMixedIdeal

@[expose] public noncomputable section

namespace Bost.Analytic.KasparovCycle

open Bost.KK.Fiber Bost.KK.RealCStar Bost.Statement ContinuousLinearMap Filter TopologicalSpace
open scoped Topology

variable {𝕜 : Type} [RCLike 𝕜] {G B C : Type*} [Group G]
  [NonUnitalNormedRing B] [NormedSpace 𝕜 B] [StarRing B] [CStarRing B] [StarModule 𝕜 B]
  [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)]
  [NonUnitalNormedRing C] [NormedSpace 𝕜 C] [StarRing C] [CStarRing C] [StarModule 𝕜 C]
  [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C] [CompleteSpace C] [Fact (IsCStar 𝕜 C)]
  {β : IsometricAction 𝕜 G B} {γ : IsometricAction 𝕜 G C} (c : KasparovCycle β γ)
  (M : HilbertModule 𝕜 B)


local notation "H" => c.tensorHilbert M
local notation "N" => c.E.hilbert
local notation "T" => c.generalTensorCreation M
local notation "T'" => c.generalTensorCreationAdjoint M
local notation "Amp" => c.tensorAmpHom M
local notation "D" => HilbertModule.adjointable (H)

local instance connectionDomainReal : NormedAlgebra ℝ M.adjointable := NormedAlgebra.restrictScalars ℝ 𝕜 _
local instance connectionDomainStar : StarModule ℝ M.adjointable where
  star_smul r S := by change star ((r:𝕜) • S)=(r:𝕜) • star S; rw [star_smul,RCLike.star_def,RCLike.conj_ofReal]
local instance connectionCodomainReal : NormedAlgebra ℝ D := NormedAlgebra.restrictScalars ℝ 𝕜 _
local instance connectionCodomainStar : StarModule ℝ D where
  star_smul r S := by change star ((r:𝕜) • S)=(r:𝕜) • star S; rw [star_smul,RCLike.star_def,RCLike.conj_ofReal]
local instance connectionSecondReal : NormedAlgebra ℝ (N).adjointable := NormedAlgebra.restrictScalars ℝ 𝕜 _
local instance connectionSecondStar : StarModule ℝ (N).adjointable where
  star_smul r S := by change star ((r:𝕜) • S)=(r:𝕜) • star S; rw [star_smul,RCLike.star_def,RCLike.conj_ofReal]

theorem generalTensorCreationAdjoint_pair_swapped (x : M.V) (u : (H).V) (v : (N).V) :
    (N).inner (T' x u) v=(H).inner u (T x v) := by
  simpa only [(N).inner_star,(H).inner_star] using congrArg star (c.generalTensorCreation_isAdjoint M x v u).symm

def tensorFrameTerm (P : (N).adjointable) (x : M.V) : D :=
  ⟨(T x).comp (P.val.comp (T' x)),(T x).comp ((star P).val.comp (T' x)),fun _ _ =>
    (c.generalTensorCreation_isAdjoint M x _ _).trans (((N).isAdjoint_star P _ _).trans
      (c.generalTensorCreationAdjoint_pair_swapped M x _ _))⟩

theorem tensorFrameTerm_selfAdjoint (P : (N).adjointable) (hP : star P=P) (x : M.V) :
    IsSelfAdjoint (c.tensorFrameTerm M P x) := by
  apply Subtype.ext
  refine ((H).isAdjoint_star (c.tensorFrameTerm M P x)).unique fun a b => ?_
  change (H).inner (T x (P.val (T' x a))) b = (H).inner a (T x (P.val (T' x b)))
  have he := (N).isAdjoint_star P (T' x a) (T' x b)
  rw [hP] at he
  exact (c.generalTensorCreation_isAdjoint M x _ _).trans (he.trans (c.generalTensorCreationAdjoint_pair_swapped M x _ _))

theorem tensorFrameTerm_positive (P : (N).adjointable) (hP : IsPos P) (x : M.V) :
    IsPos (c.tensorFrameTerm M P x) := by
  have hS := c.tensorFrameTerm_selfAdjoint M P hP.star_eq x
  apply (adjointable_isPos_iff_inner (H) _ hS).mpr
  intro y
  change IsPos ((H).inner y (T x (P.val (T' x y))))
  rw [← generalTensorCreationAdjoint_pair_swapped]
  exact (adjointable_isPos_iff_inner (N) _ hP.star_eq).mp hP _

theorem tensorFrameTerm_one_sub (P : (N).adjointable) (x : M.V) :
    (Amp) (M.adjointableRankOne x x)-c.tensorFrameTerm M P x=c.tensorFrameTerm M (1-P) x := by
  apply Subtype.ext
  ext y
  change ((Amp) (M.adjointableRankOne x x)).val y-T x (P.val (T' x y)) = T x (T' x y-P.val (T' x y))
  rw [tensorAmpRankOne,comp_apply,map_sub]

theorem generalTensorCreation_rightLinear (x : M.V) (y : (N).V) (b : C) :
    T x ((N).right b y)=(H).right b (T x y) := generalTensorCreation_right c M x y b

theorem tensorFiniteConnection_defect (P : (N).adjointable)
    (hP : ∀ b, P.val*c.representation b-c.representation b*P.val ∈ (N).compactOperators)
    {ι : Type*} (s : Finset ι) (w : ι → M.V) (x : M.V) :
    (∑ i ∈ s, c.tensorFrameTerm M P (w i)).val.comp (T x)-
      (T ((∑ i ∈ s, M.adjointableRankOne (w i) (w i)).val x)).comp P.val ∈ (N).mixedCompactOperators (H) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    let Q := c.tensorFrameTerm M P (w i)
    let U := ∑ j ∈ s, c.tensorFrameTerm M P (w j)
    let S := ∑ j ∈ s, M.adjointableRankOne (w j) (w j)
    let R := c.representation (M.inner (w i) x)
    have h : (T (w i)).comp (P.val*R-R*P.val) ∈ (N).mixedCompactOperators (H) :=
      (N).comp_compact_mem_mixedCompact (H) (T (w i)) (c.generalTensorCreation_rightLinear M (w i)) (hP _)
    have hEq : (Q+U).val.comp (T x)-(T ((M.adjointableRankOne (w i) (w i)+S).val x)).comp P.val =
        (T (w i)).comp (P.val*R-R*P.val)+(U.val.comp (T x)-(T (S.val x)).comp P.val) := by
      ext y
      change T (w i) (P.val (T' (w i) (T x y)))+U.val (T x y)-T (M.right (M.inner (w i) x) (w i)+S.val x) (P.val y)=
        T (w i) (P.val (R y)-R (P.val y))+(U.val (T x y)-T (S.val x) (P.val y))
      rw [generalTensorCreationAdjoint_creation,map_add,add_apply,generalTensorCreation_balanced,map_sub]
      dsimp only [R]
      abel
    rw [hEq]
    exact (N).mixedCompactOperators (H) |>.add_mem h ih

theorem tensorStrongAmplification (u : ℕ → M.adjointable) (hn : ∀ n, ‖u n‖≤1)
    (hs : ∀ x, Tendsto (fun n => (u n).val x) atTop (𝓝 x)) :
    ∀ z : (H).V, Tendsto (fun n => ((Amp) (u n)).val z) atTop (𝓝 z) := by
  have hN : ∀ n, ‖(Amp) (u n)‖≤1 := fun n => (c.tensorAmp_norm_le M (u n)).trans (hn n)
  have hDense : DenseRange (c.rawTensorPreHilbert M).embed := (c.rawTensorPreHilbert M).denseRange_embed
  have hraw (p : c.rawTensor M) : Tendsto (fun n => ((Amp) (u n)).val ((c.rawTensorPreHilbert M).embed p)) atTop (𝓝 ((c.rawTensorPreHilbert M).embed p)) := by
    induction p using TensorProduct.inductionOn with
    | tmul x y =>
      change Tendsto (fun n => ((Amp) (u n)).val (T x y)) atTop (𝓝 (T x y))
      refine (((T).flip y).continuous.continuousAt.tendsto.comp (hs x)).congr (fun n => ?_)
      exact (tensorAmpHom_creation c M (u n) x y).symm
    | add p q hp hq =>
      have he : (c.rawTensorPreHilbert M).embed (p+q)=(c.rawTensorPreHilbert M).embed p+(c.rawTensorPreHilbert M).embed q := map_add (c.rawTensorPreHilbert M).embed p q
      rw [he]
      exact (hp.add hq).congr (fun n => (map_add ((Amp) (u n)).val _ _).symm)
  intro z
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨p,hp⟩ := Metric.denseRange_iff.mp hDense z (ε/3) (by positivity)
  obtain ⟨n,hn'⟩ := Metric.tendsto_atTop.mp (hraw p) (ε/3) (by positivity)
  refine ⟨n,fun k hk => ?_⟩
  let v := (c.rawTensorPreHilbert M).embed p
  have hc : dist (((Amp) (u k)).val z) (((Amp) (u k)).val v) ≤ dist z v := by
    rw [dist_eq_norm,dist_eq_norm,← map_sub]
    exact (((Amp) (u k)).val.le_opNorm _).trans ((mul_le_mul_of_nonneg_right (hN k) (norm_nonneg _)).trans_eq (one_mul _))
  have h₁ := dist_triangle (((Amp) (u k)).val z) (((Amp) (u k)).val v) z
  have h₂ := dist_triangle (((Amp) (u k)).val v) v z
  rw [dist_comm v z] at h₂
  linarith [hn' k hk]

def tensorFrameSum (P : (N).adjointable) (a b : ℕ → M.V) (s : Finset ℕ) : D :=
  ∑ i ∈ s, (c.tensorFrameTerm M P (a i)+c.tensorFrameTerm M P (b i))

theorem tensorFrameSum_positive (P : (N).adjointable) (hP : IsPos P) (a b : ℕ → M.V) (s : Finset ℕ) :
    IsPos (c.tensorFrameSum M P a b s) := by
  classical
  have hadd (A B : D) (hA : IsPos A) (hB : IsPos B) := IsPos.add (adjointable_isCStar (H)) hA hB
  unfold tensorFrameSum
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact hadd _ _ (hadd _ _ (c.tensorFrameTerm_positive M P hP (a i)) (c.tensorFrameTerm_positive M P hP (b i))) ih

theorem tensorFrameSum_sub (P : (N).adjointable) (a b : ℕ → M.V) (n : ℕ) :
    (Amp) (M.frameBlock a b n)-c.tensorFrameSum M P a b (Finset.range n) =
      c.tensorFrameSum M (1-P) a b (Finset.range n) := by
  unfold tensorFrameSum
  dsimp only [HilbertModule.frameBlock]
  rw [map_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_add,add_sub_add_comm,tensorFrameTerm_one_sub,tensorFrameTerm_one_sub]

theorem tensorFrameSum_monotone (P : (N).adjointable) (a b : ℕ → M.V) (n m : ℕ) (hnm : n ≤ m) :
    c.tensorFrameSum M P a b (Finset.range m)-c.tensorFrameSum M P a b (Finset.range n) =
      c.tensorFrameSum M P a b (Finset.Ico n m) := by
  unfold tensorFrameSum
  rw [← Finset.sum_range_add_sum_Ico _ hnm,add_sub_cancel_left]

theorem tensorFrameSum_defect (P : (N).adjointable)
    (hP : ∀ b, P.val*c.representation b-c.representation b*P.val ∈ (N).compactOperators)
    (a b : ℕ → M.V) (x : M.V) (n : ℕ) :
    (c.tensorFrameSum M P a b (Finset.range n)).val.comp (T x)-(T ((M.frameBlock a b n).val x)).comp P.val ∈
      (N).mixedCompactOperators (H) := by
  have hA := c.tensorFiniteConnection_defect M P hP (Finset.range n) a x
  have hB := c.tensorFiniteConnection_defect M P hP (Finset.range n) b x
  let K := (N).mixedCompactOperators (H)
  let X := ∑ i ∈ Finset.range n, c.tensorFrameTerm M P (a i)
  let Y := ∑ i ∈ Finset.range n, c.tensorFrameTerm M P (b i)
  let S := ∑ i ∈ Finset.range n, M.adjointableRankOne (a i) (a i)
  let R := ∑ i ∈ Finset.range n, M.adjointableRankOne (b i) (b i)
  unfold tensorFrameSum
  dsimp only [HilbertModule.frameBlock]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib]
  change (X.val+Y.val).comp (T x)-(T (S.val x+R.val x)).comp P.val ∈ K
  rw [(T).map_add,add_comp,add_comp,add_sub_add_comm]
  exact K.add_mem hA hB

theorem tensorFrameSum_dominated (P : (N).adjointable) (hP : IsPos P) (hP₁ : IsPos (1-P))
    (a b : ℕ → M.V) (hu : ∀ n, IsPos (M.frameBlock a b n) ∧ IsPos (1-M.frameBlock a b n)) :
    (∀ n, IsPos (c.tensorFrameSum M P a b (Finset.range n)) ∧
      IsPos (1-c.tensorFrameSum M P a b (Finset.range n))) ∧
    ∀ n m, n ≤ m →
      IsPos (c.tensorFrameSum M P a b (Finset.range m)-c.tensorFrameSum M P a b (Finset.range n)) ∧
      IsPos (((Amp) (M.frameBlock a b m)-(Amp) (M.frameBlock a b n))-
        (c.tensorFrameSum M P a b (Finset.range m)-c.tensorFrameSum M P a b (Finset.range n))) := by
  have hadd (A B : D) (hA : IsPos A) (hB : IsPos B) := IsPos.add (adjointable_isCStar (H)) hA hB
  have hU₁ (n : ℕ) : IsPos (1-(Amp) (M.frameBlock a b n)) := by
    obtain ⟨q,hq⟩ := (hu n).2
    exact ⟨(Amp) q,by rw [← map_star,← map_mul,← hq,map_sub,map_one]⟩
  refine ⟨fun n => ⟨c.tensorFrameSum_positive M P hP a b _,?_⟩,fun n m hnm => ⟨?_,?_⟩⟩
  · rw [← sub_add_sub_cancel 1 ((Amp) (M.frameBlock a b n)) (c.tensorFrameSum M P a b (Finset.range n)),
      c.tensorFrameSum_sub M P a b n]
    exact hadd _ _ (hU₁ n) (c.tensorFrameSum_positive M _ hP₁ a b _)
  · rw [c.tensorFrameSum_monotone M P a b n m hnm]
    exact c.tensorFrameSum_positive M P hP a b _
  · rw [sub_sub_sub_comm,c.tensorFrameSum_sub M P a b m,c.tensorFrameSum_sub M P a b n,
      c.tensorFrameSum_monotone M (1-P) a b n m hnm]
    exact c.tensorFrameSum_positive M _ hP₁ a b _

theorem tensorConnection_of_strongLimit (P : (N).adjointable)
    (hComm : ∀ b, P.val*c.representation b-c.representation b*P.val ∈ (N).compactOperators)
    (a b : ℕ → M.V) (hs : ∀ x, Tendsto (fun n => (M.frameBlock a b n).val x) atTop (𝓝 x)) (F : D)
    (hW : ∀ n, IsPos (c.tensorFrameSum M P a b (Finset.range n)) ∧
      IsPos (1-c.tensorFrameSum M P a b (Finset.range n)))
    (hDom : ∀ n m, n ≤ m →
      IsPos (c.tensorFrameSum M P a b (Finset.range m)-c.tensorFrameSum M P a b (Finset.range n)) ∧
      IsPos (((Amp) (M.frameBlock a b m)-(Amp) (M.frameBlock a b n))-
        (c.tensorFrameSum M P a b (Finset.range m)-c.tensorFrameSum M P a b (Finset.range n))))
    (hStrong : ∀ z, Tendsto (fun n => (c.tensorFrameSum M P a b (Finset.range n)).val z) atTop (𝓝 (F.val z)))
    (x : M.V) : F.val.comp (T x)-(T x).comp P.val ∈ (N).mixedCompactOperators (H) := by
  let U (n : ℕ) := (Amp) (M.frameBlock a b n)
  let W (n : ℕ) := c.tensorFrameSum M P a b (Finset.range n)
  have hComp (n : ℕ) : (U n).val.comp (T x)=T ((M.frameBlock a b n).val x) := by
    ext y
    exact tensorAmpHom_creation c M _ x y
  have hX : Tendsto (fun n => T ((M.frameBlock a b n).val x)) atTop (𝓝 (T x)) :=
    (T).continuous.continuousAt.tendsto.comp (hs x)
  have hUL := (hX.congr (fun n => (hComp n).symm)).cauchySeq
  have hWL := (H).cauchySeq_comp_of_dominatedRealPositive W U hW hDom (T x) hUL
  have hFComp := (H).tendsto_comp_of_realStrongLimit W F (T x) hStrong hWL
  have hTail : Tendsto (fun n => (T ((M.frameBlock a b n).val x)).comp P.val) atTop (𝓝 ((T x).comp P.val)) :=
    (continuous_id.clm_comp_const P.val).continuousAt.tendsto.comp hX
  exact (Submodule.isClosed_topologicalClosure _).mem_of_tendsto (hFComp.sub hTail)
    (Eventually.of_forall fun n => c.tensorFrameSum_defect M P hComm a b x n)

theorem exists_tensorConnectionPositive [SeparableSpace M.V] (P : (N).adjointable)
    (hP : IsPos P) (hP₁ : IsPos (1-P))
    (hComm : ∀ b, P.val*c.representation b-c.representation b*P.val ∈ (N).compactOperators) :
    ∃ F : D, star F=F ∧ ∀ x, F.val.comp (T x)-(T x).comp P.val ∈ (N).mixedCompactOperators (H) := by
  obtain ⟨a,b,hu,hs⟩ := M.exists_realBlockFrame
  obtain ⟨hW,hDom⟩ := c.tensorFrameSum_dominated M P hP hP₁ a b hu
  have hU := c.tensorStrongAmplification M (M.frameBlock a b)
    (fun n => M.norm_le_one_of_positive _ (hu n).1 (hu n).2) hs
  obtain ⟨F,hF,_,hStrong⟩ := (H).exists_strongLimit_of_dominatedRealPositive
    (fun n => c.tensorFrameSum M P a b (Finset.range n)) (fun n => (Amp) (M.frameBlock a b n))
    hW hDom (fun z => (hU z).cauchySeq)
  exact ⟨F,hF,fun x => c.tensorConnection_of_strongLimit M P hComm a b hs F hW hDom hStrong x⟩

end Bost.Analytic.KasparovCycle
