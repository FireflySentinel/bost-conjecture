module

public import Bost.KK.Graded.TensorRepresentation
public import Bost.KK.Graded.TensorCreationAdjoint
public import Bost.KK.Existence.DominatedLimit
public import Bost.Analytic.HilbertModuleMixedIdeal

@[expose] public noncomputable section

namespace Bost.Analytic.KasparovCorrespondence

open Bost.KK.Fiber Bost.KK.RealCStar Bost.Statement ContinuousLinearMap Filter TopologicalSpace
open scoped Topology

variable {𝕜 : Type} [RCLike 𝕜] {G B C : Type*} [Group G]
  [NonUnitalNormedRing B] [NormedSpace 𝕜 B] [StarRing B] [CStarRing B] [StarModule 𝕜 B]
  [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)]
  [NonUnitalNormedRing C] [NormedSpace 𝕜 C] [StarRing C] [CStarRing C] [StarModule 𝕜 C]
  [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C] [CompleteSpace C] [Fact (IsCStar 𝕜 C)]
  {β : IsometricAction 𝕜 G B} {γ : IsometricAction 𝕜 G C} (c : KasparovCorrespondence β γ)
  (M : HilbertModule 𝕜 B)


local notation "H" => c.tensorHilbert M
local notation "N" => c.E.hilbert
local notation "T" => c.generalTensorCreation M
local notation "T'" => c.generalTensorCreationAdjoint M
local notation "Amp" => c.tensorAmpHom M
local notation "D" => HilbertModule.adjointable (H)

local instance gradedConnectionDomainReal : NormedAlgebra ℝ M.adjointable := NormedAlgebra.restrictScalars ℝ 𝕜 _
local instance gradedConnectionDomainStar : StarModule ℝ M.adjointable where
  star_smul r S := by change star ((r:𝕜) • S)=(r:𝕜) • star S; rw [star_smul,RCLike.star_def,RCLike.conj_ofReal]
local instance gradedConnectionCodomainReal : NormedAlgebra ℝ D := NormedAlgebra.restrictScalars ℝ 𝕜 _
local instance gradedConnectionCodomainStar : StarModule ℝ D where
  star_smul r S := by change star ((r:𝕜) • S)=(r:𝕜) • star S; rw [star_smul,RCLike.star_def,RCLike.conj_ofReal]
local instance gradedConnectionSecondReal : NormedAlgebra ℝ (N).adjointable := NormedAlgebra.restrictScalars ℝ 𝕜 _
local instance gradedConnectionSecondStar : StarModule ℝ (N).adjointable where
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

end Bost.Analytic.KasparovCorrespondence
