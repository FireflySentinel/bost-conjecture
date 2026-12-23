module
public import Bost.Criterion.Haar.BasisDensity
public import Bost.Criterion.Haar.ReducedMatrixTypes
@[expose] public noncomputable section
open ContinuousLinearMap MeasureTheory MeasureTheory.Measure
namespace Bost.Criterion.Haar
open KK Statement Analytic LocallyCompact Universal
universe u v
variable {G : Type v} [Group G] [TopologicalSpace G]
  (V : GHilbertSpace ℂ G) (X : Obj.{u} ℂ G)
  {ι : Type*} (b : HilbertBasis ι ℂ V.H)
set_option backward.isDefEq.respectTransparency false
local notation "B" => X.alg.carrier
local notation "M" => hilb (𝕜 := ℂ) B V.H
local notation "E" => stabilizationModule V X
local notation "K" => compact E
local notation "D" => HilbertModule.adjointable M
local notation "c" => fun i => create (pointV V (dir V b i)) X
local notation "d" => fun i => annihilate (pointV V (dir V b i)) X
local notation "F" => basisFamily V X b

local instance (priority := 2000) basisCompactRing : NonUnitalNormedRing K := (@NonUnitalCStarAlgebra.toNonUnitalNormedRing _ (compactCStarOfModule X E))
local instance (priority := 2000) basisCompactSpace : NormedSpace ℂ K :=
  @NonUnitalCStarAlgebra.toNormedSpace _ (compactCStarOfModule X E)
local instance (priority := 2000) basisCompactSemiring : NonUnitalNonAssocSemiring K :=
  @NonUnitalSemiring.toNonUnitalNonAssocSemiring _
    (@NonUnitalRing.toNonUnitalSemiring _ (@NonUnitalNormedRing.toNonUnitalRing _ (@NonUnitalCStarAlgebra.toNonUnitalNormedRing _ (compactCStarOfModule X E))))

local instance (priority := 2000) basisCompactStar : Star K :=
  (@NonUnitalCStarAlgebra.toStarRing _ (compactCStarOfModule X E)).toStarMul.toInvolutiveStar.toStar
local instance (priority := 2000) basisCompactScalar : DistribMulAction ℂ K :=
  (@NonUnitalCStarAlgebra.toNormedSpace _ (compactCStarOfModule X E)).toModule.toDistribMulAction
local instance (priority := 2000) basisCoeffStar : Star B :=
  X.alg.starRing.toStarMul.toInvolutiveStar.toStar
local instance (priority := 2000) basisCoeffScalar : DistribMulAction ℂ B :=
  X.alg.normedSpace.toModule.toDistribMulAction

def basisMultiplier (i j : ι) : D :=
  ⟨((c) i).comp ((d) j), ((c) j).comp ((d) i), fun x y => by
    change (M).inner ((c) i ((d) j x)) y = (M).inner x ((c) j ((d) i y))
    rw [point_adjoint,point_inner]⟩

theorem basisMultiplier_apply (i j : ι) (x : (M).V) :
    (basisMultiplier V X b i j).val x = (c) i ((d) j x) := rfl

def basisCornerStar (p : ι) : B →⋆ₙₐ[ℂ] K where
  toNonUnitalAlgHom := (F).atCorner p
  map_star' a := by
    apply Subtype.ext
    change (elementary V X (dir V b p) (dir V b p) (star a)).val =
      star (elementary V X (dir V b p) (dir V b p) a).val
    apply Subtype.ext
    exact ((M).isAdjoint_star (elementary V X (dir V b p) (dir V b p) a).val).unique
      (elementaryOp_adjoint V X (dir V b p) (dir V b p) a) |>.symm

theorem basisCornerStar_apply (p : ι) (a : B) :
    basisCornerStar V X b p a = elementary V X (dir V b p) (dir V b p) a := rfl

theorem basisCornerStar_injective (p : ι) : Function.Injective (basisCornerStar V X b p) := by
  have h : Function.LeftInverse ((F).extract p p) ((F).includeEntry p p) := (F).extract_entry p p
  have hh := h.injective
  exact hh

private theorem sandwich_pointwise {A U : Type*} [Mul A]
    (ci cp : A → U) (dp dj : U → A) (hp : Function.LeftInverse dp cp)
    (a : A) (x : U) : ci (a * dj x) = ci (dp (cp (a * dp (cp (dj x))))) :=
  congrArg ci ((hp (a * dp (cp (dj x)))).trans (congrArg (a * ·) (hp (dj x)))).symm

private theorem basisMultiplier_include_pointwise (p i j : ι) (a : B) (x : (M).V) :
    (elementary V X (dir V b i) (dir V b j) a).val.val x =
    (basisMultiplier V X b i p).val ((elementary V X (dir V b p) (dir V b p) a).val.val
      ((basisMultiplier V X b p j).val x)) := by
  have h := sandwich_pointwise ((c) i) ((c) p) ((d) p) ((d) j)
    (point_diag V X b p) a x
  exact h

theorem basisMultiplier_include (p i j : ι) (a : B) :
    ((F).includeEntry i j a).val =
      basisMultiplier V X b i p * (basisCornerStar V X b p a).val * basisMultiplier V X b p j := by
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro x
  have h := basisMultiplier_include_pointwise V X b p i j a x
  exact h

theorem basisExtract_readEntry (i j : ι) (k : K) :
    (F).extract i j k = readEntry V X (dir V b i) (dir V b j) k := rfl

private theorem basisMultiplier_extract_pointwise (p i j : ι) (k : K) (x : (M).V) :
    (elementary V X (dir V b p) (dir V b p) (readEntry V X (dir V b i) (dir V b j) k)).val.val x =
    (basisMultiplier V X b p i).val (k.val.val ((basisMultiplier V X b j p).val x)) := by
  rw [elementary_apply,basisMultiplier_apply,basisMultiplier_apply]
  exact congrArg ((c) p) (readEntry_apply V X (dir V b i) (dir V b j) k ((d) p x))

theorem basisMultiplier_extract (p i j : ι) (k : K) :
    (basisCornerStar V X b p ((F).extract i j k)).val =
      basisMultiplier V X b p i * k.val * basisMultiplier V X b j p := by
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro x
  have h := basisMultiplier_extract_pointwise V X b p i j k x
  exact h

set_option backward.isDefEq.respectTransparency true in
theorem basisExtract_equivariant (i j : ι) (g : G) (k : K) :
    (F).extract i j (plainAction V X g k) = X.alg.action g ((F).extract i j k) := by
  apply (left_isometry X).injective
  apply ContinuousLinearMap.ext
  intro a
  change readEntry V X (dir V b i) (dir V b j) (plainAction V X g k) * a =
    X.alg.action g (readEntry V X (dir V b i) (dir V b j) k) * a
  rw [readEntry_apply,plain_apply]
  have h₁ : actionCLM (trivialV V) X g⁻¹ ((c) j a) = (c) j (X.alg.action g⁻¹ a) :=
    create_equivariant (pointV V (dir V b j)) X (fun _ => rfl) g⁻¹ a
  have h₂ (z : (M).V) : (d) i (actionCLM (trivialV V) X g z) = X.alg.action g ((d) i z) :=
    annihilate_equivariant (pointV V (dir V b i)) X (fun _ => rfl) g z
  rw [h₁,h₂,← readEntry_apply,map_mul,← X.alg.action.mul_apply,mul_inv_cancel,X.alg.action.one_apply]

end Bost.Criterion.Haar
