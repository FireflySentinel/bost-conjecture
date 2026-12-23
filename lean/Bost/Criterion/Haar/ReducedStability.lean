module

public import Bost.Criterion.Haar.ReducedCornerModelInclusion
public import Bost.Criterion.Haar.ReducedUntwistStabilizationResult
public import Bost.Criterion.Haar.ReducedMatrixFamily
public import Bost.Criterion.Haar.ReducedFunctorBase
public import Bost.Criterion.Haar.FixedCorner
public import Bost.Criterion.Haar.RankInclusion
public import Bost.Criterion.Universal.Properties
public import Mathlib.CategoryTheory.ConcreteCategory.EpiMono

@[expose] public noncomputable section

open CategoryTheory MeasureTheory MeasureTheory.Measure

namespace Bost.Criterion.Haar

open KK Statement Analytic LocallyCompact Universal

open scoped CStarAlgebra ComplexOrder

universe u v
variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]
  [BottData ℂ] [NeZero (BottData.d ℂ)]

set_option Elab.async false
set_option backward.isDefEq.respectTransparency true

local instance reducedStableCoeffOrder (X : Obj.{u} ℂ G) : PartialOrder X.alg.carrier :=
  CStarAlgebra.spectralOrder _
local instance reducedStableCoeffStarOrder (X : Obj.{u} ℂ G) : StarOrderedRing X.alg.carrier :=
  CStarAlgebra.spectralOrderedRing _

local instance reducedStableCompactOrder (V : GHilbertSpace ℂ G) (X : Obj.{u} ℂ G) :
    PartialOrder ↥(compact (stabilizationModule V X)) :=
  CStarAlgebra.spectralOrder _
local instance reducedStableCompactStarOrder (V : GHilbertSpace ℂ G) (X : Obj.{u} ℂ G) :
    StarOrderedRing ↥(compact (stabilizationModule V X)) :=
  CStarAlgebra.spectralOrderedRing _

theorem isIso_comp_kFunctor.{w,x,y} {C : Type x} [Category.{y} C]
    (H : C ⥤ BanachAlgebraObject.{w} ℂ) {X Y : C} (g : X ⟶ Y) (j : ℤ)
    (h : KBijective (H.map g).hom j) : IsIso ((H ⋙ BanachAlgebraObject.kFunctor j).map g) :=
  (ConcreteCategory.isIso_iff_bijective _).mpr (h (H.map g).continuous)

set_option allowUnsafeReducibility true in
attribute [local irreducible] Bost.Analytic.NonUnitalK Bost.TopK.K Bost.Analytic.RelativeK
  Bost.Analytic.BanachAlgebraObject.kFunctor

theorem reducedFixed_iso (j : ℤ) (V : GHilbertSpace ℂ G) (A : Obj.{u} ℂ G)
    (hV : ∀ g, V.U g V.unit = V.unit) :
    IsIso ((reducedFunctor μ j).map (stabilizationCorner V (A : StarObj.{u} ℂ G) hV)) := by
  obtain ⟨s,b,p,hp⟩ := exists_pointed_basis V
  delta reducedFunctor
  refine isIso_comp_kFunctor (reducedCrossedFunctor.{u,v} μ) _ j ?_
  have h := reducedModelFixed_K_bijective (A := A.alg.carrier)
    (B := ↥(compact (stabilizationModule V A))) μ
    (α := A.alg.action) (β := compactAction (stabilizationModule V A)) (β₀ := plainAction V A)
    (U := innerUntwisting V A) (F := basisFamily V A b) (hF := basisFamily_equivariant V A b)
    (reducedUntwistResult V A μ) (reducedPlainFamilyData V A μ b p) p
    (cornerHom V A hV).toHom (cornerHom V A hV).equivariant (basis_corner V A b hV p hp) j
  dsimp only [reducedCrossedFunctor, reducedAlgebraMap, reducedCrossed]
  exact h

theorem reducedStable (j : ℤ) : Stable (reducedFunctor.{u,v} μ j) := by
  refine ⟨fun V X hV => reducedFixed_iso μ j V (X : Obj.{u} ℂ G) hV, ?_⟩
  intro V W X f hf
  obtain ⟨i,hi,hf⟩ := hf
  obtain ⟨s,b,p,hp⟩ := exists_pointed_basis V
  let W' : GHilbertSpace ℂ G :=
    { W with unit := i (b p), norm_unit := by rw [i.norm_map,b.orthonormal.1 p] }
  obtain ⟨t,c,q,hq⟩ := exists_pointed_basis W'
  delta reducedFunctor
  refine isIso_comp_kFunctor (reducedCrossedFunctor.{u,v} μ) _ j ?_
  have h := reducedModelInclusion_K_bijective (A := X.alg.carrier)
    (B := ↥(compact (stabilizationModule V X))) (C := ↥(compact (stabilizationModule W X))) μ
    (α := X.alg.action) (β := compactAction (stabilizationModule V X)) (β₀ := plainAction V X)
    (γ := compactAction (stabilizationModule W X)) (γ₀ := plainAction W X)
    (U := innerUntwisting V X) (T := innerUntwisting W X)
    (F := basisFamily V X b) (D := basisFamily W X c)
    (hF := basisFamily_equivariant V X b) (hD := basisFamily_equivariant W X c)
    (reducedUntwistResult V X μ) (reducedPlainFamilyData V X μ b p) p
    (reducedUntwistResult W X μ) (reducedPlainFamilyData W X μ c q) q
    f.toHom f.equivariant (intertwine_entry V W X b p c q f i hi hf hq.symm) j
  dsimp only [reducedCrossedFunctor, reducedAlgebraMap, reducedCrossed]
  exact h

end Bost.Criterion.Haar
