module

public import Bost.Criterion.Haar.ReducedFunctorBase
public import Bost.LocallyCompact.UniversalReducedComparisonK
public import Mathlib.CategoryTheory.Whiskering

@[expose] public noncomputable section

open CategoryTheory MeasureTheory MeasureTheory.Measure
open scoped Classical CStarAlgebra ComplexOrder

namespace Bost.Criterion.Haar

open Analytic Statement LocallyCompact KK

universe u v


variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]
  {X Y : Obj.{u} ℂ G}

omit [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G]
  [T2Space G] [MeasurableSpace G] [BorelSpace G] [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ] in
theorem realNormedSpace_eq (B : GAlgebra.{u} ℂ G) : B.realSpace = NormedSpace.complexToReal := by
  apply NormedSpace.ext
  funext r a
  change @SMul.smul ℝ B.carrier B.realSpace.toModule.toSMul r a = (r : ℂ) • a
  exact RCLike.real_smul_eq_coe_smul (K := ℂ) r a

omit [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G]
  [T2Space G] [MeasurableSpace G] [BorelSpace G] [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ] in
theorem alg_ofCStar_eq (B : GAlgebra.{u} ℂ G) : GAlgebra.ofCStar B.carrier B.action = B := by
  have h := realNormedSpace_eq B
  cases B with
  | @mk carrier normedRing starRing cstarRing normedSpace starModule scalarTower smulCommClass complete realSpace realTower realScalarTower realSMulCommClass action =>
    change realSpace = NormedSpace.complexToReal at h
    subst realSpace
    rfl

def cstarObj (A : Type u) [NonUnitalCStarAlgebra A] (α : IsometricAction ℂ G A)
    [α.PreservesStar] [α.StronglyContinuous] [TopologicalSpace.SeparableSpace A] : Obj.{u} ℂ G where
  alg := GAlgebra.ofCStar A α
  admissible := GAlgebra.ofCStar_admissible _ _
  continuous := inferInstanceAs α.StronglyContinuous

def canonicalObj (X : Obj.{u} ℂ G) : Obj.{u} ℂ G := cstarObj X.alg.carrier X.alg.action

omit [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] in

theorem canonicalObj_eq (X : Obj.{u} ℂ G) : canonicalObj X = X := by
  have h : (canonicalObj X).alg = X.alg := alg_ofCStar_eq X.alg
  generalize canonicalObj X = Y at h ⊢
  cases X
  cases Y
  cases h
  rfl

local instance reducedComparisonCoeffOrder (X : Obj.{u} ℂ G) : PartialOrder X.alg.carrier := CStarAlgebra.spectralOrder _
local instance reducedComparisonCoeffStarOrder (X : Obj.{u} ℂ G) : StarOrderedRing X.alg.carrier := CStarAlgebra.spectralOrderedRing _

local instance reducedComparisonPackedAdd (X : Obj.{u} ℂ G) :
    AddCommMonoid (reducedCarrier μ X) :=
  (reducedCarrierCStar (μ := μ) (X := X)).toNonUnitalNormedRing.toNormedAddCommGroup.toAddCommGroup.toAddCommMonoid

local instance reducedComparisonCoefficientAdd {A : Type u} [NonUnitalCStarAlgebra A]
    (α : IsometricAction ℂ G A) [α.PreservesStar] [α.StronglyContinuous] :
    AddCommMonoid ↥(UniversalReducedHaarCrossedProduct α μ) :=
  (universalReducedHaarCStarAlgebra α μ).toNonUnitalNormedRing.toNormedAddCommGroup.toAddCommGroup.toAddCommMonoid

def cstarComparison (A : Type u) [NonUnitalCStarAlgebra A] (α : IsometricAction ℂ G A)
    [α.PreservesStar] [α.StronglyContinuous] [TopologicalSpace.SeparableSpace A] :
    algebra μ (cstarObj A α) ⟶ reducedAlgebra μ (cstarObj A α) :=
  ⟨(universalRegularHaarComparison α μ).toNonUnitalAlgHom,
    continuous_universalRegularHaarComparison α μ⟩

def canonicalComparison (X : Obj.{u} ℂ G) : algebra μ (canonicalObj X) ⟶ reducedAlgebra μ (canonicalObj X) :=
  cstarComparison μ X.alg.carrier X.alg.action

def reducedComparison (X : Obj.{u} ℂ G) : algebra μ X ⟶ reducedAlgebra μ X :=
  canonicalObj_eq X ▸ canonicalComparison μ X

theorem reducedComparison_canonical (X : Obj.{u} ℂ G) :
    reducedComparison μ (canonicalObj X) = canonicalComparison μ X := rfl

theorem reducedComparison_square (f : EquivHom X Y) :
    (reducedCrossed μ f).comp (reducedComparison μ X).hom = (reducedComparison μ Y).hom.comp (crossed μ f) := by
  obtain ⟨A, rfl⟩ : ∃ A, canonicalObj A = X := ⟨X, canonicalObj_eq X⟩
  obtain ⟨B, rfl⟩ : ∃ B, canonicalObj B = Y := ⟨Y, canonicalObj_eq Y⟩
  rw [reducedComparison_canonical, reducedComparison_canonical]
  apply NonUnitalAlgHom.ext
  intro a
  have h := universalReducedHaarMap_apply μ f.toHom f.equivariant a
  exact h

theorem reducedComparison_apply (f : EquivHom X Y) (a : GAlgebra.Crossed μ X.alg) :
    reducedCrossed μ f ((reducedComparison μ X).hom a) = (reducedComparison μ Y).hom (crossed μ f a) :=
  DFunLike.congr_fun (reducedComparison_square μ f) a

theorem denseRange_reducedComparison (X : Obj.{u} ℂ G) : DenseRange (reducedComparison μ X).hom := by
  obtain ⟨A, rfl⟩ : ∃ A, canonicalObj A = X := ⟨X,canonicalObj_eq X⟩
  rw [reducedComparison_canonical]
  have h := denseRange_universalRegularHaarComparison (canonicalObj A).alg.action μ
  exact h

def reducedComparisonAlgebraNat : crossedFunctor μ ⟶ reducedCrossedFunctor μ where
  app X := reducedComparison μ X
  naturality _ _ f := BanachAlgebraObject.Hom.ext (reducedComparison_square μ f).symm

variable [BottData ℂ] [NeZero (BottData.d ℂ)]

def reducedComparisonStar (j : ℤ) : functor μ j ⟶ reducedFunctor μ j :=
  CategoryTheory.Functor.whiskerRight (reducedComparisonAlgebraNat μ) (BanachAlgebraObject.kFunctor j)

end Bost.Criterion.Haar
