module

public import Bost.LocallyCompact.HaarCanonicalAdjointable
public import Bost.LocallyCompact.HaarAdjointableDescentHom

@[expose] public section

noncomputable section
open MeasureTheory MeasureTheory.Measure ContinuousLinearMap

namespace Bost.Analytic.EquivariantHilbertModule

open LocallyCompact

def changeModuleCoefficientsAdjointableHom {C D₀ : Type*} [NonUnitalCStarAlgebra C]
    [NonUnitalCStarAlgebra D₀] (S : NonUnitalStarSubalgebra ℂ C) (T : NonUnitalStarSubalgebra ℂ D₀)
    (hS : IsClosed (S : Set C)) (hT : IsClosed (T : Set D₀))
    (M : HilbertModule ℂ ↥S) (e : IsometricStarAlgebraEquiv ℂ ↥S ↥T) :
    ↥M.adjointable →⋆ₙₐ[ℂ] ↥(changeModuleCoefficients S T hS hT M e).adjointable where
  toFun := changeModuleCoefficientsAdjointable S T hS hT M e
  map_zero' := Subtype.ext rfl
  map_add' _ _ := Subtype.ext rfl
  map_mul' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl
  map_star' U := Subtype.ext (changeModuleCoefficientsAdjointable_star_val S T hS hT M e U).symm

def changeModuleCoefficientsAdjointableComp {C D₀ A : Type*} [NonUnitalCStarAlgebra C]
    [NonUnitalCStarAlgebra D₀] [NonUnitalNonAssocSemiring A] [Module ℂ A] [Star A]
    (S : NonUnitalStarSubalgebra ℂ C) (T : NonUnitalStarSubalgebra ℂ D₀)
    (hS : IsClosed (S : Set C)) (hT : IsClosed (T : Set D₀))
    (M : HilbertModule ℂ ↥S) (e : IsometricStarAlgebraEquiv ℂ ↥S ↥T)
    (N : HilbertModule ℂ ↥T) (h : changeModuleCoefficients S T hS hT M e = N)
    (f : A →⋆ₙₐ[ℂ] ↥M.adjointable) : A →⋆ₙₐ[ℂ] ↥N.adjointable :=
  h ▸ (changeModuleCoefficientsAdjointableHom S T hS hT M e).comp f

theorem changeModuleCoefficientsAdjointableComp_apply {C D₀ A : Type*} [NonUnitalCStarAlgebra C]
    [NonUnitalCStarAlgebra D₀] [NonUnitalNonAssocSemiring A] [Module ℂ A] [Star A]
    (S : NonUnitalStarSubalgebra ℂ C) (T : NonUnitalStarSubalgebra ℂ D₀)
    (hS : IsClosed (S : Set C)) (hT : IsClosed (T : Set D₀))
    (M : HilbertModule ℂ ↥S) (e : IsometricStarAlgebraEquiv ℂ ↥S ↥T)
    (f : A →⋆ₙₐ[ℂ] ↥M.adjointable) (x : A) (y : ↥M.adjointable) (h : f x = y) :
    changeModuleCoefficientsAdjointableComp S T hS hT M e _ rfl f x =
      changeModuleCoefficientsAdjointable S T hS hT M e y :=
  congrArg (changeModuleCoefficientsAdjointable S T hS hT M e) h

theorem changeModuleCoefficientsAdjointableComp_one {C D₀ A : Type*} [NonUnitalCStarAlgebra C]
    [NonUnitalCStarAlgebra D₀] [NonAssocSemiring A] [Module ℂ A] [Star A]
    (S : NonUnitalStarSubalgebra ℂ C) (T : NonUnitalStarSubalgebra ℂ D₀)
    (hS : IsClosed (S : Set C)) (hT : IsClosed (T : Set D₀))
    (M : HilbertModule ℂ ↥S) (e : IsometricStarAlgebraEquiv ℂ ↥S ↥T)
    (f : A →⋆ₙₐ[ℂ] ↥M.adjointable) (h : f 1 = 1) :
    changeModuleCoefficientsAdjointableComp S T hS hT M e _ rfl f 1 = 1 :=
  (congrArg (changeModuleCoefficientsAdjointable S T hS hT M e) h).trans (Subtype.ext rfl)

variable {G B : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    {β : IsometricAction ℂ G B} [β.PreservesStar] [β.StronglyContinuous]
    (E : EquivariantHilbertModule β) [E.StronglyContinuous]
    [NormedSpace ℝ E.hilbert.V] [IsScalarTower ℝ ℂ E.hilbert.V]
    (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]

local notation "R" => E.haarCanonicalRectangularModule μ
local notation "L" => E.haarCompactLinkingRectangularModule μ
local notation "J" => E.haarCanonicalRectangularVector μ

def haarCanonicalAdjointableDescentHom :=
  changeModuleCoefficientsAdjointableComp _ _ _ _ _ (E.haarReducedRightCoefficientEquiv μ) (R) rfl
    (E.haarAdjointableDescentHom μ)

theorem haarCanonicalAdjointableDescentHom_apply (T : E.hilbert.adjointable)
    (hT : Continuous fun g : G => E.translate g T) :
    E.haarCanonicalAdjointableDescentHom μ (E.mkNormContinuousEndomorphism T hT) =
      E.haarCanonicalDescendedAdjointable μ T hT :=
  changeModuleCoefficientsAdjointableComp_apply _ _ _ _ _ (E.haarReducedRightCoefficientEquiv μ)
    (E.haarAdjointableDescentHom μ) _ _ (E.haarAdjointableDescentHom_mkNormContinuousEndomorphism μ T hT)

@[simp] theorem haarCanonicalAdjointableDescentHom_one :
    E.haarCanonicalAdjointableDescentHom μ 1=1 :=
  changeModuleCoefficientsAdjointableComp_one _ _ _ _ _ (E.haarReducedRightCoefficientEquiv μ)
    (E.haarAdjointableDescentHom μ) (E.haarAdjointableDescentHom_one μ)

end Bost.Analytic.EquivariantHilbertModule
