module

public import Bost.Amenable.HigsonKasparovWeightDomain

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace ContinuousLinearMap
open scoped InnerProductSpace

namespace Bost.Amenable.HigsonKasparov

variable {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [SeparableSpace H] [CompleteSpace H]
  [Group G] [TopologicalSpace G] (A : AffineData H G)
  (hlinear : ∀ x, Continuous fun g => A.linear g x)
  (hcocycle : Continuous A.cocycle) (K : CompactExhaustion G)

def adaptedCoreCommutatorCLM (g : G) :
    weightCore H (adaptedN A hlinear hcocycle K) →L[ℝ] H :=
  (adaptedCoreCommutator A hlinear hcocycle K g).mkContinuousOfExistsBound <|
    let ⟨C,_,hC⟩ := norm_adaptedCoreCommutator_bound A hlinear hcocycle K g
    ⟨C,hC⟩

def adaptedCommutator (g : G) : H →L[ℝ] H :=
  (adaptedCoreCommutatorCLM A hlinear hcocycle K g).extend (weightCore H (adaptedN A hlinear hcocycle K)).subtypeL

theorem adaptedCommutator_core (g : G) (x : weightCore H (adaptedN A hlinear hcocycle K)) :
    adaptedCommutator A hlinear hcocycle K g x = adaptedCoreCommutator A hlinear hcocycle K g x := by
  exact ContinuousLinearMap.extend_eq _ (by
    change DenseRange ((↑) : weightCore H (adaptedN A hlinear hcocycle K) → H)
    rw [DenseRange,Subtype.range_coe]
    exact dense_weightCore H _ (adaptedHt A hlinear hcocycle K))
    isometry_subtype_coe.isUniformInducing x

theorem adaptedCommutator_resolvent (g : G) (x : H) :
    let n := adaptedN A hlinear hcocycle K
    let R := adaptedResolvent H n
    R (adaptedLinearOp A g x + adaptedCommutator A hlinear hcocycle K g (R x)) =
      adaptedLinearOp A g (R x) := by
  let n := adaptedN A hlinear hcocycle K
  let ht := adaptedHt A hlinear hcocycle K
  let R := adaptedResolvent H n
  let C := adaptedCommutator A hlinear hcocycle K g
  let U := adaptedLinearOp A g
  let T := adaptedWeight H n ht
  have hc : IsClosed {y : H | R (U y+C (R y)) = U (R y)} :=
    isClosed_eq (R.continuous.comp (U.continuous.add (C.continuous.comp R.continuous)))
      (U.continuous.comp R.continuous)
  apply hc.closure_subset_iff.mpr _ (dense_weightCore H n ht x)
  intro y hy
  let v : weightCore H n := ⟨R y,adaptedResolvent_core H n
    (adaptedExhaustion_strictMono A hlinear hcocycle K).monotone ⟨y,hy⟩⟩
  have hC := adaptedCommutator_core A hlinear hcocycle K g v
  have ht₁ : T (adaptedCoreInclusion A hlinear hcocycle K v) = y := by
    have he : adaptedCoreInclusion A hlinear hcocycle K v = adaptedWeight_preimage H n ht y := Subtype.ext rfl
    rw [he,adaptedWeight_apply_preimage]
  change C (R y) = T (adaptedLinearCore A hlinear hcocycle K g v) -
    U (T (adaptedCoreInclusion A hlinear hcocycle K v)) at hC
  rw [ht₁] at hC
  change R (U y+C (R y)) = U (R y)
  rw [hC,add_sub_cancel,adaptedResolvent_weight]
  rfl

theorem adaptedWeight_linear_domain (g : G)
    (x : (adaptedWeight H (adaptedN A hlinear hcocycle K) (adaptedHt A hlinear hcocycle K)).domain) :
    A.linear g (x : H) ∈ (adaptedWeight H (adaptedN A hlinear hcocycle K) (adaptedHt A hlinear hcocycle K)).domain := by
  let n := adaptedN A hlinear hcocycle K
  let ht := adaptedHt A hlinear hcocycle K
  let T := adaptedWeight H n ht
  let U := adaptedLinearOp A g
  let C := adaptedCommutator A hlinear hcocycle K g
  refine ⟨U (T x)+C x,?_⟩
  have h := adaptedCommutator_resolvent A hlinear hcocycle K g (T x)
  change adaptedResolvent H n (U (T x)+C (adaptedResolvent H n (T x))) = U (adaptedResolvent H n (T x)) at h
  rw [adaptedResolvent_weight] at h
  exact h

theorem adaptedWeight_commutator (g : G)
    (x : (adaptedWeight H (adaptedN A hlinear hcocycle K) (adaptedHt A hlinear hcocycle K)).domain) :
    adaptedWeight H (adaptedN A hlinear hcocycle K) (adaptedHt A hlinear hcocycle K)
      ⟨A.linear g x,adaptedWeight_linear_domain A hlinear hcocycle K g x⟩ -
      A.linear g (adaptedWeight H (adaptedN A hlinear hcocycle K) (adaptedHt A hlinear hcocycle K) x) =
      adaptedCommutator A hlinear hcocycle K g x := by
  let n := adaptedN A hlinear hcocycle K
  let ht := adaptedHt A hlinear hcocycle K
  let T := adaptedWeight H n ht
  let U := adaptedLinearOp A g
  let C := adaptedCommutator A hlinear hcocycle K g
  have he : T ⟨U x,adaptedWeight_linear_domain A hlinear hcocycle K g x⟩ = U (T x)+C x := by
    apply adaptedResolvent_injective H n ht
    rw [adaptedResolvent_weight]
    have h := adaptedCommutator_resolvent A hlinear hcocycle K g (T x)
    change adaptedResolvent H n (U (T x)+C (adaptedResolvent H n (T x))) = U (adaptedResolvent H n (T x)) at h
    rw [adaptedResolvent_weight] at h
    exact h.symm
  change T ⟨U x,adaptedWeight_linear_domain A hlinear hcocycle K g x⟩ - U (T x) = C x
  rw [he,add_sub_cancel_left]

theorem adaptedWeight_cocycle_domain (g : G) :
    A.cocycle g ∈ (adaptedWeight H (adaptedN A hlinear hcocycle K) (adaptedHt A hlinear hcocycle K)).domain := by
  let n := adaptedN A hlinear hcocycle K
  apply adaptedWeight_of_summable_tail H n (adaptedExhaustion_strictMono A hlinear hcocycle K).monotone
    rfl (adaptedHt A hlinear hcocycle K)
  rw [← summable_nat_add_iff 1]
  exact (summable_adaptedCocycleTail A hlinear hcocycle K g).of_norm

end Bost.Amenable.HigsonKasparov
