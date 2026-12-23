module

public import Bost.Analytic.InternalTensorCreation
public import Bost.Analytic.HilbertModuleMixedCompact

@[expose] public section

noncomputable section
open ContinuousLinearMap
open OAI.LittleFinitistic

namespace Bost.Analytic.KasparovCycle

variable {G B C : Type*} [Group G] [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    [NonUnitalCStarAlgebra C] [PartialOrder C] [StarOrderedRing C]
    {β : IsometricAction ℂ G B} {γ : IsometricAction ℂ G C} (c : KasparovCycle β γ)
    (hunit : c.representation 1 = 1) (M : HilbertModule ℂ B)

local notation "N" => c.E.hilbert
local notation "T" => c.internalTensorHilbertModule hunit M

private def tensorCreationInFirst (v : (N).V) : M.V →ₗ[ℂ] (T).V :=
  letI := M.rightCoefficientModule
  letI := c.leftCoefficientModule hunit
  (c.tensorInclusion hunit M).toLinearMap.comp
    ((c.tensorRadical hunit M).mkQ.comp ((BalancedTensor.mk ℂ B M.V (N).V).flip v))

variable {ι : Type*} [Fintype ι]

def frameConnectionOperatorWith (F : (N).adjointable) (e : ι → M.V) : (T).V →L[ℂ] (T).V :=
  ∑ i, (c.tensorCreation hunit M (e i)).comp
    (F.val.comp (c.tensorCreationAdjoint hunit M (e i)))

def adjointFrameConnectionOperatorWith (F : (N).adjointable) (e : ι → M.V) : (T).V →L[ℂ] (T).V :=
  ∑ i, (c.tensorCreation hunit M (e i)).comp
    ((star F).val.comp (c.tensorCreationAdjoint hunit M (e i)))

theorem frameConnectionWith_isAdjoint (F : (N).adjointable) (e : ι → M.V) :
    (T).IsAdjoint (c.frameConnectionOperatorWith hunit M F e) (c.adjointFrameConnectionOperatorWith hunit M F e) := by
  intro x y
  let X (i : ι) : (N).V →L[ℂ] (T).V := c.tensorCreation hunit M (e i)
  let Y (i : ι) : (T).V →L[ℂ] (N).V := c.tensorCreationAdjoint hunit M (e i)
  let P (i : ι) : (T).V →L[ℂ] (T).V := (X i).comp (F.val.comp (Y i))
  let P' (i : ι) : (T).V →L[ℂ] (T).V := (X i).comp ((star F).val.comp (Y i))
  have h (i : ι) : (T).IsAdjoint (P i) (P' i) := by
    intro u v
    change (T).inner (X i (F.val (Y i u))) v = (T).inner u (X i ((star F).val (Y i v)))
    have he (z : (N).V) (w : (T).V) : (T).inner (X i z) w = (N).inner z (Y i w) :=
      c.tensorCreation_pairing hunit M (e i) z w
    have he' (z : (N).V) (w : (T).V) : (N).inner (Y i w) z = (T).inner w (X i z) := by
      rw [← (N).inner_star, ← he, (T).inner_star]
    exact (he _ _).trans (((N).isAdjoint_star F _ _).trans (he' _ _))
  change (T).inner ((∑ i,P i) x) y = (T).inner x ((∑ i,P' i) y)
  rw [sum_apply,sum_apply]
  have hs (s : Finset ι) :
      (T).inner (∑ i ∈ s,P i x) y = (T).inner x (∑ i ∈ s,P' i y) := by
    classical
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty,Finset.sum_empty,(T).inner_zero_left,(T).inner_zero_right]
    | insert i s hi ih =>
      rw [Finset.sum_insert hi,Finset.sum_insert hi,(T).inner_add_left,(T).inner_add,h i x y,ih]
  exact hs Finset.univ

def frameConnectionWithAdjointable (F : (N).adjointable) (e : ι → M.V) : (T).adjointable :=
  ⟨c.frameConnectionOperatorWith hunit M F e, c.adjointFrameConnectionOperatorWith hunit M F e,
    c.frameConnectionWith_isAdjoint hunit M F e⟩

def frameConnectionOperator (e : ι → M.V) : (T).V →L[ℂ] (T).V :=
  c.frameConnectionOperatorWith hunit M c.operator e

def frameConnectionAdjointable (e : ι → M.V) : (T).adjointable :=
  c.frameConnectionWithAdjointable hunit M c.operator e

private theorem tensorCreation_partialFrame (e : ι → M.V) (x : M.V) (v : (N).V) :
    ∑ i, c.tensorCreation hunit M (e i) (c.representation (M.inner (e i) x) v) =
      c.tensorCreation hunit M (∑ i, M.right (M.inner (e i) x) (e i)) v := by
  simp_rw [← c.tensorCreation_balance hunit M]
  let L := c.tensorCreationInFirst hunit M v
  change ∑ i, L (M.right (M.inner (e i) x) (e i)) = L (∑ i, M.right (M.inner (e i) x) (e i))
  rw [map_sum]

theorem partialFrameConnectionWith_comp_creation_mem_mixedCompact (F : (N).adjointable)
    (hF : ∀ b, F.val*c.representation b-c.representation b*F.val ∈ (N).compactOperators)
    (e : ι → M.V) (x : M.V) :
    (c.frameConnectionOperatorWith hunit M F e).comp (c.tensorCreation hunit M x) -
      (show (N).V →L[ℂ] (T).V from c.tensorCreation hunit M (∑ i, M.right (M.inner (e i) x) (e i))).comp F.val ∈
      (N).mixedCompactOperators (T) := by
  let Bᵢ (i : ι) := c.representation (M.inner (e i) x)
  let R (i : ι) := F.val*Bᵢ i - Bᵢ i*F.val
  let Vᵢ (i : ι) : (N).V →L[ℂ] (T).V := c.tensorCreation hunit M (e i)
  let Tx : (N).V →L[ℂ] (T).V := c.tensorCreation hunit M x
  let Tf : (N).V →L[ℂ] (T).V := c.tensorCreation hunit M (∑ i, M.right (M.inner (e i) x) (e i))
  have h (i : ι) : (Vᵢ i).comp (R i) ∈ (N).mixedCompactOperators (T) :=
    (N).comp_compact_mem_mixedCompact (T) (Vᵢ i) (fun y b => (c.tensorCreation_right hunit M (e i) y b).symm)
      (hF (M.inner (e i) x))
  have heq : (c.frameConnectionOperatorWith hunit M F e).comp Tx -
      Tf.comp F.val = ∑ i, (Vᵢ i).comp (R i) := by
    apply ContinuousLinearMap.ext
    intro y
    change (c.frameConnectionOperatorWith hunit M F e) (Tx y) - Tf (F.val y) = (∑ i, (Vᵢ i).comp (R i)) y
    have hx (i : ι) : c.tensorCreationAdjoint hunit M (e i) (Tx y) = Bᵢ i y :=
      c.tensorCreationAdjoint_tmul hunit M (e i) x y
    let Aᵢ (i : ι) : (T).V →L[ℂ] (T).V :=
      (Vᵢ i).comp (F.val.comp (c.tensorCreationAdjoint hunit M (e i)))
    change (∑ i, Aᵢ i) (Tx y) - Tf (F.val y) = (∑ i, (Vᵢ i).comp (R i)) y
    rw [sum_apply, sum_apply]
    change (∑ i, Vᵢ i (F.val (c.tensorCreationAdjoint hunit M (e i) (Tx y)))) -
      Tf (F.val y) = ∑ i, Vᵢ i (R i y)
    simp_rw [hx]
    have hFrame : (∑ i, Vᵢ i (Bᵢ i (F.val y))) = Tf (F.val y) :=
      c.tensorCreation_partialFrame hunit M e x (F.val y)
    rw [← hFrame, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    change Vᵢ i (F.val (Bᵢ i y)) - Vᵢ i (Bᵢ i (F.val y)) =
      Vᵢ i (F.val (Bᵢ i y) - Bᵢ i (F.val y))
    exact (map_sub (Vᵢ i) _ _).symm
  rw [heq]
  exact (N).mixedCompactOperators (T) |>.sum_mem (fun i _ => h i)

theorem partialFrameConnectionOperator_comp_creation_mem_mixedCompact (e : ι → M.V) (x : M.V) :
    (c.frameConnectionOperator hunit M e).comp (c.tensorCreation hunit M x) -
      (show (N).V →L[ℂ] (T).V from c.tensorCreation hunit M (∑ i, M.right (M.inner (e i) x) (e i))).comp c.operator.val ∈
      (N).mixedCompactOperators (T) :=
  c.partialFrameConnectionWith_comp_creation_mem_mixedCompact hunit M c.operator c.compact_commutator e x

theorem frameConnectionOperator_comp_creation_mem_mixedCompact (e : ι → M.V)
    (he : ∀ x, ∑ i, M.right (M.inner (e i) x) (e i) = x) (x : M.V) :
    (c.frameConnectionOperator hunit M e).comp (c.tensorCreation hunit M x) -
      (show (N).V →L[ℂ] (T).V from c.tensorCreation hunit M x).comp c.operator.val ∈ (N).mixedCompactOperators (T) := by
  simpa only [he x] using c.partialFrameConnectionOperator_comp_creation_mem_mixedCompact hunit M e x

end Bost.Analytic.KasparovCycle
