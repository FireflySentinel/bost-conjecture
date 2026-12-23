module

public import Bost.Analytic.EfinVanishing
public import Bost.Analytic.NonUnitalComparison

@[expose] public section

noncomputable section
open scoped Classical Topology.Homotopy
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace Bost.Analytic

variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜] [NeZero (BottData.d 𝕜)]
    {G A : Type*} [Group G] [NonUnitalNormedRing A] [NormedSpace 𝕜 A]
    [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [CompleteSpace A]
    (α : IsometricAction 𝕜 G A)

theorem crossedK_subsingleton_of_orbital_surjectivity {H : Type*} (n : ℤ)
    (assemble : H → NonUnitalK 𝕜 (I := CrossedProduct α) n)
    (hs : Function.Surjective assemble) (hSource : Subsingleton H) :
    Subsingleton (NonUnitalK 𝕜 (I := CrossedProduct α) n) := by
  letI := hSource
  exact hs.subsingleton

variable {C : Type*} [Category C] [HasZeroObject C] [Preadditive C] [HasShift C ℤ]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
    (F : C ⥤ AddCommGrpCat) [F.IsHomological] [F.ShiftSequence ℤ]
    (triangle : Triangle C) (hTriangle : triangle ∈ distTriang C)

theorem analyticAssembly_isIso_of_crossed_orbital_vanishing
    (hTriangle : triangle ∈ distTriang C)
    (kah : ∀ n : ℤ, NonUnitalK 𝕜 (I := CrossedProduct α) n ≃+
      (F.shift n).obj triangle.obj₃)
    {H : ℤ → Type*} (assemble : ∀ n, H n → NonUnitalK 𝕜 (I := CrossedProduct α) n)
    (hs : ∀ n, Function.Surjective (assemble n)) (hSource : ∀ n, Subsingleton (H n))
    (n : ℤ) {T R : C ⥤ AddCommGrpCat} (mu : T ⟶ F.shift n) (muReduced : T ⟶ R)
    (i : F.shift n ⟶ R) (compat : mu ≫ i = muReduced)
    [IsIso (T.map triangle.mor₁)] [IsIso (i.app triangle.obj₁)]
    [IsIso (muReduced.app triangle.obj₁)] : IsIso (mu.app triangle.obj₂) :=
  analyticAssembly_isIso_of_orbital_vanishing F triangle hTriangle
    (fun m => kah m ∘ assemble m) (fun m => (kah m).surjective.comp (hs m)) hSource
    n mu muReduced i compat

end Bost.Analytic
