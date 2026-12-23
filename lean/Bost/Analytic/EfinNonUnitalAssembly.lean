module

public import Bost.Analytic.EfinCrossedAssembly
public import Bost.Analytic.NonUnitalAssemblySurjective
public import Bost.Analytic.PositionedCellularModel

@[expose] public section

noncomputable section
open scoped Classical Topology.Homotopy
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace Bost.Analytic

variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜] [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)]
    {G A : Type} [Group G] [NonUnitalNormedRing A] [NormedSpace 𝕜 A]
    [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [CompleteSpace A]
    (α : IsometricAction 𝕜 G A)

theorem nonUnitalCrossedK_subsingleton (n : ℤ) (hSource : Subsingleton (NonUnitalAssemblySource α n)) :
    Subsingleton (NonUnitalK 𝕜 (I := CrossedProduct α) n) :=
  crossedK_subsingleton_of_orbital_surjectivity α n (nonUnitalCrossedAssembly α n)
    (nonUnitalCrossedAssembly_surjective α n) hSource

variable {C : Type*} [Category C] [HasZeroObject C] [Preadditive C] [HasShift C ℤ]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
    (F : C ⥤ AddCommGrpCat) [F.IsHomological] [F.ShiftSequence ℤ]
    (triangle : Triangle C)

theorem analyticAssembly_isIso_of_nonUnital_source_vanishing
    (hTriangle : triangle ∈ distTriang C)
    (kah : ∀ n : ℤ, NonUnitalK 𝕜 (I := CrossedProduct α) n ≃+ (F.shift n).obj triangle.obj₃)
    (hSource : ∀ n, Subsingleton (NonUnitalAssemblySource α n))
    (n : ℤ) {T R : C ⥤ AddCommGrpCat} (mu : T ⟶ F.shift n) (muReduced : T ⟶ R)
    (i : F.shift n ⟶ R) (compat : mu ≫ i = muReduced)
    [IsIso (T.map triangle.mor₁)] [IsIso (i.app triangle.obj₁)]
    [IsIso (muReduced.app triangle.obj₁)] : IsIso (mu.app triangle.obj₂) :=
  analyticAssembly_isIso_of_crossed_orbital_vanishing α F triangle hTriangle kah
    (fun m => nonUnitalCrossedAssembly α m) (nonUnitalCrossedAssembly_surjective α) hSource
    n mu muReduced i compat

theorem analyticAssembly_isIso_of_finite_subgroup_vanishing
    (hTriangle : triangle ∈ distTriang C)
    (kah : ∀ n : ℤ, NonUnitalK 𝕜 (I := CrossedProduct α) n ≃+ (F.shift n).obj triangle.obj₃)
    (model : ∀ n, PositionedCellularModel α n)
    (hvan : ∀ (H : Subgroup G), Finite H → ∀ k, Subsingleton (SubgroupCrossedK α H k))
    (n : ℤ) {T R : C ⥤ AddCommGrpCat} (mu : T ⟶ F.shift n) (muReduced : T ⟶ R)
    (i : F.shift n ⟶ R) (compat : mu ≫ i = muReduced)
    [IsIso (T.map triangle.mor₁)] [IsIso (i.app triangle.obj₁)]
    [IsIso (muReduced.app triangle.obj₁)] : IsIso (mu.app triangle.obj₂) :=
  analyticAssembly_isIso_of_nonUnital_source_vanishing α F triangle hTriangle kah
    (fun m => (model m).source_subsingleton α hvan) n mu muReduced i compat

end Bost.Analytic
