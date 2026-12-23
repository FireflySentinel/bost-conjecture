module

public import Bost.Criterion.Haar.GreenCornerClass
public import Bost.LocallyCompact.UniversalReducedCrossedProduct

@[expose] public noncomputable section

set_option allowUnsafeReducibility true
attribute [local irreducible] Bost.Analytic.NonUnitalK Bost.TopK.K Bost.Analytic.RelativeK
  Bost.Analytic.BanachAlgebraObject.kFunctor Bost.Analytic.nonUnitalKComparisonMap

namespace Bost.Criterion.Haar.Green

open Analytic LocallyCompact Function

universe w

def cornerOfBijective {A B C : Type*} [AddZeroClass A] [AddZeroClass B] [AddZeroClass C]
    (f : A →+ C) (g : B →+ C) (hf : Bijective f) (hg : Bijective g) : A ≃+ B :=
  (AddEquiv.ofBijective f hf).trans (AddEquiv.ofBijective g hg).symm

theorem cornerOfBijective_eq_iff {A B C : Type*} [AddZeroClass A] [AddZeroClass B]
    [AddZeroClass C] (f : A →+ C) (g : B →+ C) (hf : Bijective f) (hg : Bijective g) (x : A)
    (y : B) : cornerOfBijective f g hf hg x = y ↔ f x = g y :=
  (AddEquiv.ofBijective g hg).symm_apply_eq

variable [BottData ℂ] [NeZero (BottData.d ℂ)]

def SubK {E : Type w} [NonUnitalCStarAlgebra E] (S : NonUnitalStarSubalgebra ℂ E)
    (hS : IsClosed (S : Set E)) : Type w :=
  letI := closedSubalgebraCStar S hS
  NonUnitalK ℂ (I := ↥S) 0

instance subKGroup {E : Type w} [NonUnitalCStarAlgebra E] (S : NonUnitalStarSubalgebra ℂ E)
    (hS : IsClosed (S : Set E)) : AddGroup (SubK S hS) :=
  letI := closedSubalgebraCStar S hS
  inferInstanceAs (AddGroup (NonUnitalK ℂ (I := ↥S) 0))

def subKMap {E W : Type w} [NonUnitalCStarAlgebra E] [NonUnitalCStarAlgebra W]
    (S : NonUnitalStarSubalgebra ℂ E) (hS : IsClosed (S : Set E)) (i : ↥S →⋆ₙₐ[ℂ] W) :
    SubK S hS →+ NonUnitalK ℂ (I := W) 0 :=
  letI := closedSubalgebraCStar S hS
  nonUnitalKComparisonMap i.toNonUnitalAlgHom (continuous_nonUnitalCStarHom i) 0

def SubKBijective {E W : Type w} [NonUnitalCStarAlgebra E] [NonUnitalCStarAlgebra W]
    (S : NonUnitalStarSubalgebra ℂ E) (hS : IsClosed (S : Set E)) (i : ↥S →⋆ₙₐ[ℂ] W) : Prop :=
  Bijective (subKMap S hS i)

theorem subKBijective_comp {E W X : Type w} [NonUnitalCStarAlgebra E] [NonUnitalCStarAlgebra W]
    [NonUnitalCStarAlgebra X] (S : NonUnitalStarSubalgebra ℂ E) (hS : IsClosed (S : Set E))
    (f : ↥S →⋆ₙₐ[ℂ] X) (hf : Bijective f) (g : X →⋆ₙₐ[ℂ] W)
    (e : NonUnitalK ℂ (I := X) 0 ≃+ NonUnitalK ℂ (I := W) 0)
    (he : ∀ x, e x = nonUnitalKComparisonMap g.toNonUnitalAlgHom
      (continuous_nonUnitalCStarHom g) 0 x) :
    SubKBijective S hS (g.comp f) := by
  let := closedSubalgebraCStar S hS
  have hg : Bijective (nonUnitalKComparisonMap g.toNonUnitalAlgHom
      (continuous_nonUnitalCStarHom g) 0) := by
    have h : ⇑(nonUnitalKComparisonMap g.toNonUnitalAlgHom (continuous_nonUnitalCStarHom g) 0) =
        e := funext fun x => (he x).symm
    rw [h]
    exact e.bijective
  have hf' := kmap_bijective_of_bijective (A := ↥S) (B := X) f hf
  exact kmap_comp_bijective (A := ↥S) (B := X) (E := W) f g hf' hg

def subCornerK {E F W : Type w} [NonUnitalCStarAlgebra E] [NonUnitalCStarAlgebra F]
    [NonUnitalCStarAlgebra W] (S : NonUnitalStarSubalgebra ℂ E) (hS : IsClosed (S : Set E))
    (T : NonUnitalStarSubalgebra ℂ F) (hT : IsClosed (T : Set F))
    (i : ↥S →⋆ₙₐ[ℂ] W) (j : ↥T →⋆ₙₐ[ℂ] W) (hi : SubKBijective S hS i)
    (hj : SubKBijective T hT j) : SubK S hS ≃+ SubK T hT :=
  cornerOfBijective (subKMap S hS i) (subKMap T hT j) hi hj

theorem subCornerK_eq_iff {E F W : Type w} [NonUnitalCStarAlgebra E] [NonUnitalCStarAlgebra F]
    [NonUnitalCStarAlgebra W] (S : NonUnitalStarSubalgebra ℂ E) (hS : IsClosed (S : Set E))
    (T : NonUnitalStarSubalgebra ℂ F) (hT : IsClosed (T : Set F))
    (i : ↥S →⋆ₙₐ[ℂ] W) (j : ↥T →⋆ₙₐ[ℂ] W) (hi : SubKBijective S hS i)
    (hj : SubKBijective T hT j) (x : SubK S hS) (y : SubK T hT) :
    subCornerK S hS T hT i j hi hj x = y ↔ subKMap S hS i x = subKMap T hT j y :=
  cornerOfBijective_eq_iff (subKMap S hS i) (subKMap T hT j) hi hj x y

def subKClass [NeZero (BottData.c ℂ)] {E : Type w} [NonUnitalCStarAlgebra E] (S : NonUnitalStarSubalgebra ℂ E)
    (hS : IsClosed (S : Set E)) (q : ↥S) (hq : q * q = q) : SubK S hS :=
  letI := closedSubalgebraCStar S hS
  idealIdempotentKZero (𝕜 := ℂ) q hq

theorem subKMap_class [NeZero (BottData.c ℂ)] {E W : Type w} [NonUnitalCStarAlgebra E] [NonUnitalCStarAlgebra W]
    (S : NonUnitalStarSubalgebra ℂ E) (hS : IsClosed (S : Set E)) (i : ↥S →⋆ₙₐ[ℂ] W) (q : ↥S)
    (hq : q * q = q) (hq' : i q * i q = i q) :
    subKMap S hS i (subKClass S hS q hq) = idealIdempotentKZero (𝕜 := ℂ) (i q) hq' := by
  let := closedSubalgebraCStar S hS
  exact map_idealIdempotentKZero_eq (𝕜 := ℂ) i.toNonUnitalAlgHom
    (continuous_nonUnitalCStarHom i) q hq (i q) hq' rfl

theorem subCornerK_idempotent [NeZero (BottData.c ℂ)] {E F W : Type w} [NonUnitalCStarAlgebra E]
    [NonUnitalCStarAlgebra F] [NonUnitalCStarAlgebra W] (S : NonUnitalStarSubalgebra ℂ E)
    (hS : IsClosed (S : Set E)) (T : NonUnitalStarSubalgebra ℂ F) (hT : IsClosed (T : Set F))
    (i : ↥S →⋆ₙₐ[ℂ] W) (j : ↥T →⋆ₙₐ[ℂ] W) (hi : SubKBijective S hS i)
    (hj : SubKBijective T hT j) (q : ↥S) (hq : q * q = q) (p : ↥T) (hp : p * p = p) (v : W)
    (hv : v * v = 0) (hsource : star v * v = i q) (hrange : v * star v = j p) :
    subCornerK S hS T hT i j hi hj (subKClass S hS q hq) = subKClass T hT p hp := by
  have hq' : i q * i q = i q := (map_mul i q q).symm.trans (congrArg i hq)
  have hp' : j p * j p = j p := (map_mul j p p).symm.trans (congrArg j hp)
  refine (subCornerK_eq_iff S hS T hT i j hi hj _ _).mpr ?_
  rw [subKMap_class S hS i q hq hq', subKMap_class T hT j p hp hp']
  exact idempotentClass_of_partialIsometry W v _ _ hv hsource hrange _ _

end Bost.Criterion.Haar.Green
