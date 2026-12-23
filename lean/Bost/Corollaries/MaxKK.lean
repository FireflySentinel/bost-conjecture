module

public import Bost.Corollaries.MaxFunctor
public import Bost.KK.Category
public import Mathlib.Algebra.Category.Grp.Basic

@[expose] public section

noncomputable section
open CategoryTheory MeasureTheory MeasureTheory.Measure

namespace Bost.Corollaries

open LocallyCompact Analytic Statement

universe u v

variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜] [NeZero (BottData.d 𝕜)]
  {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [T2Space G] [LocallyCompactSpace G]
  (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]

def maxKFunctor (j : ℤ) : KK.StarObj.{u} 𝕜 G ⥤ AddCommGrpCat.{max u v + 1} where
  obj X := AddCommGrpCat.of
    (NonUnitalK 𝕜 (I := MaxCStar 𝕜 (HaarCrossedProduct (X : KK.Obj.{u} 𝕜 G).alg.action μ)) j)
  map {X Y} f := AddCommGrpCat.ofHom (maxCrossedK μ (X : KK.Obj.{u} 𝕜 G).alg
    (Y : KK.Obj.{u} 𝕜 G).alg f.toHom (KK.EquivHom.norm_le f) f.equivariant j)
  map_id X :=
    (congrArg AddCommGrpCat.ofHom (maxCrossedK_id μ (X : KK.Obj.{u} 𝕜 G).alg j)).trans rfl
  map_comp {X Y Z} f f' := by
    rw [← AddCommGrpCat.ofHom_comp]
    exact congrArg AddCommGrpCat.ofHom (maxCrossedK_comp μ (X : KK.Obj.{u} 𝕜 G).alg
      (Y : KK.Obj.{u} 𝕜 G).alg (Z : KK.Obj.{u} 𝕜 G).alg f.toHom (KK.EquivHom.norm_le f)
      f.equivariant f'.toHom (KK.EquivHom.norm_le f') f'.equivariant _ _ j)

end Bost.Corollaries
