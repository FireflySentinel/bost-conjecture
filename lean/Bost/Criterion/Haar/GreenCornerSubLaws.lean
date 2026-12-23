module

public import Bost.Criterion.Haar.GreenCornerSub

@[expose] public noncomputable section

set_option allowUnsafeReducibility true
attribute [local irreducible] Bost.Analytic.NonUnitalK Bost.TopK.K Bost.Analytic.RelativeK
  Bost.Analytic.BanachAlgebraObject.kFunctor Bost.Analytic.nonUnitalKComparisonMap

namespace Bost.Criterion.Haar.Green

open Analytic LocallyCompact Function

universe w

variable [BottData ℂ] [NeZero (BottData.d ℂ)]

theorem subKMap_comp {E W W' : Type w} [NonUnitalCStarAlgebra E] [NonUnitalCStarAlgebra W]
    [NonUnitalCStarAlgebra W'] (S : NonUnitalStarSubalgebra ℂ E) (hS : IsClosed (S : Set E))
    (i : ↥S →⋆ₙₐ[ℂ] W) (ψ : W →⋆ₙₐ[ℂ] W') (x : SubK S hS) :
    subKMap S hS (ψ.comp i) x = nonUnitalKComparisonMap ψ.toNonUnitalAlgHom
      (continuous_nonUnitalCStarHom ψ) 0 (subKMap S hS i x) := by
  let := closedSubalgebraCStar S hS
  exact DFunLike.congr_fun (nonUnitalKComparisonMap_comp (𝕜 := ℂ) 0 i.toNonUnitalAlgHom
    ψ.toNonUnitalAlgHom (continuous_nonUnitalCStarHom i) (continuous_nonUnitalCStarHom ψ)
    (continuous_nonUnitalCStarHom (ψ.comp i))) x

def closedSubTarget {E A : Type w} [NonUnitalCStarAlgebra E] [NonUnitalSemiring A] [StarRing A]
    [Module ℂ A] (S : NonUnitalStarSubalgebra ℂ E) (hS : IsClosed (S : Set E))
    (q : A →⋆ₙₐ[ℂ] ↥S) : A →⋆ₙₐ[ℂ] ClosedSub S hS where
  toFun x := ClosedSub.mk (q x).val (q x).property
  map_smul' c x := ClosedSub.ext (congrArg Subtype.val (map_smul q c x))
  map_zero' := ClosedSub.ext (congrArg Subtype.val (map_zero q))
  map_add' x y := ClosedSub.ext (congrArg Subtype.val (map_add q x y))
  map_mul' x y := ClosedSub.ext (congrArg Subtype.val (map_mul q x y))
  map_star' x := ClosedSub.ext (congrArg Subtype.val (map_star q x))

def closedSubSource {E W : Type w} [NonUnitalCStarAlgebra E] [NonUnitalCStarAlgebra W]
    (S : NonUnitalStarSubalgebra ℂ E) (hS : IsClosed (S : Set E)) (i : ↥S →⋆ₙₐ[ℂ] W) :
    ClosedSub S hS →⋆ₙₐ[ℂ] W where
  toFun x := i ⟨x.val, x.mem⟩
  map_smul' c x := map_smul i c (⟨x.val, x.mem⟩ : S)
  map_zero' := map_zero i
  map_add' x y := map_add i (⟨x.val, x.mem⟩ : S) ⟨y.val, y.mem⟩
  map_mul' x y := map_mul i (⟨x.val, x.mem⟩ : S) ⟨y.val, y.mem⟩
  map_star' x := map_star i (⟨x.val, x.mem⟩ : S)

def subKOfClosed {E : Type w} [NonUnitalCStarAlgebra E] (S : NonUnitalStarSubalgebra ℂ E)
    (hS : IsClosed (S : Set E)) : NonUnitalK ℂ (I := ClosedSub S hS) 0 →+ SubK S hS where
  toFun x := x
  map_zero' := rfl
  map_add' _ _ := rfl

theorem subKMap_ofClosed {E W : Type w} [NonUnitalCStarAlgebra E] [NonUnitalCStarAlgebra W]
    (S : NonUnitalStarSubalgebra ℂ E) (hS : IsClosed (S : Set E)) (i : ↥S →⋆ₙₐ[ℂ] W)
    (y : NonUnitalK ℂ (I := ClosedSub S hS) 0) :
    subKMap S hS i (subKOfClosed S hS y) = nonUnitalKComparisonMap
      (closedSubSource S hS i).toNonUnitalAlgHom
      (continuous_nonUnitalCStarHom (closedSubSource S hS i)) 0 y := rfl

def subKPush {E E' : Type w} [NonUnitalCStarAlgebra E] [NonUnitalCStarAlgebra E']
    (S : NonUnitalStarSubalgebra ℂ E) (hS : IsClosed (S : Set E))
    (S' : NonUnitalStarSubalgebra ℂ E') (hS' : IsClosed (S' : Set E'))
    (q : ↥S →⋆ₙₐ[ℂ] ↥S') : SubK S hS →+ SubK S' hS' :=
  (subKOfClosed S' hS').comp (subKMap S hS (closedSubTarget S' hS' q))

theorem subKMap_push {E E' W : Type w} [NonUnitalCStarAlgebra E] [NonUnitalCStarAlgebra E']
    [NonUnitalCStarAlgebra W] (S : NonUnitalStarSubalgebra ℂ E) (hS : IsClosed (S : Set E))
    (S' : NonUnitalStarSubalgebra ℂ E') (hS' : IsClosed (S' : Set E'))
    (q : ↥S →⋆ₙₐ[ℂ] ↥S') (i' : ↥S' →⋆ₙₐ[ℂ] W) (x : SubK S hS) :
    subKMap S' hS' i' (subKPush S hS S' hS' q x) = subKMap S hS (i'.comp q) x :=
  (subKMap_ofClosed S' hS' i' _).trans
    ((subKMap_comp S hS (closedSubTarget S' hS' q) (closedSubSource S' hS' i') x).symm.trans rfl)

theorem subCornerK_natural {E F W E' F' W' : Type w} [NonUnitalCStarAlgebra E]
    [NonUnitalCStarAlgebra F] [NonUnitalCStarAlgebra W] [NonUnitalCStarAlgebra E']
    [NonUnitalCStarAlgebra F'] [NonUnitalCStarAlgebra W']
    (S : NonUnitalStarSubalgebra ℂ E) (hS : IsClosed (S : Set E))
    (T : NonUnitalStarSubalgebra ℂ F) (hT : IsClosed (T : Set F))
    (S' : NonUnitalStarSubalgebra ℂ E') (hS' : IsClosed (S' : Set E'))
    (T' : NonUnitalStarSubalgebra ℂ F') (hT' : IsClosed (T' : Set F'))
    (i : ↥S →⋆ₙₐ[ℂ] W) (j : ↥T →⋆ₙₐ[ℂ] W) (i' : ↥S' →⋆ₙₐ[ℂ] W') (j' : ↥T' →⋆ₙₐ[ℂ] W')
    (hi : SubKBijective S hS i) (hj : SubKBijective T hT j) (hi' : SubKBijective S' hS' i')
    (hj' : SubKBijective T' hT' j') (q : ↥S →⋆ₙₐ[ℂ] ↥S') (r : ↥T →⋆ₙₐ[ℂ] ↥T')
    (ψ : W →⋆ₙₐ[ℂ] W') (hA : ∀ x, ψ (i x) = i' (q x)) (hC : ∀ y, ψ (j y) = j' (r y))
    (x : SubK S hS) :
    subCornerK S' hS' T' hT' i' j' hi' hj' (subKPush S hS S' hS' q x) =
      subKPush T hT T' hT' r (subCornerK S hS T hT i j hi hj x) := by
  have eA : i'.comp q = ψ.comp i := NonUnitalStarAlgHom.ext fun a => (hA a).symm
  have eC : j'.comp r = ψ.comp j := NonUnitalStarAlgHom.ext fun a => (hC a).symm
  have h : subKMap S hS i x = subKMap T hT j (subCornerK S hS T hT i j hi hj x) :=
    (subCornerK_eq_iff S hS T hT i j hi hj x _).mp rfl
  refine (subCornerK_eq_iff S' hS' T' hT' i' j' hi' hj' _ _).mpr ?_
  rw [subKMap_push, subKMap_push, eA, eC, subKMap_comp, subKMap_comp, h]

end Bost.Criterion.Haar.Green
