module

public import Bost.KK.Category
public import Bost.Analytic.EquivariantCrossedK
public import Bost.LocallyCompact.HaarCoefficientComposition
public import Mathlib.Algebra.Category.Grp.Preadditive

@[expose] public noncomputable section
open CategoryTheory MeasureTheory MeasureTheory.Measure
open scoped Classical

namespace Bost.Criterion.Haar

open KK Statement Analytic LocallyCompact LocallyCompact.HaarCrossedProduct

universe u v w

variable {𝕜 : Type} [RCLike 𝕜]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [IsMulLeftInvariant μ] [SFinite μ]
  {A B C : Obj.{u} 𝕜 G}


omit [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
theorem continuous (f : EquivHom A B) : Continuous f.toHom.toNonUnitalAlgHom :=
  AddMonoidHomClass.continuous_of_bound _ 1 fun a => by simpa using f.norm_le a

def crossed (f : EquivHom A B) : GAlgebra.Crossed μ A.alg →ₙₐ[𝕜] GAlgebra.Crossed μ B.alg :=
  mapCoefficients (μ := μ) f.toHom.toNonUnitalAlgHom (continuous f) f.equivariant

theorem continuous_crossed (f : EquivHom A B) : Continuous (crossed μ f) :=
  continuous_mapCoefficients _ _ _

theorem crossed_id (A : Obj.{u} 𝕜 G) :
    crossed μ (EquivHom.id A) = NonUnitalAlgHom.id 𝕜 (GAlgebra.Crossed μ A.alg) :=
  mapCoefficients_id

theorem crossed_comp (f : EquivHom A B) (g : EquivHom B C) :
    crossed μ (f.comp g) = (crossed μ g).comp (crossed μ f) :=
  mapCoefficients_comp f.toHom.toNonUnitalAlgHom g.toHom.toNonUnitalAlgHom
    (continuous f) (continuous g) f.equivariant g.equivariant

def algebra (A : Obj.{u} 𝕜 G) : BanachAlgebraObject.{max u v} 𝕜 where
  A := GAlgebra.Crossed μ A.alg

def algebraMap (f : EquivHom A B) : algebra μ A ⟶ algebra μ B :=
  ⟨crossed μ f,continuous_crossed μ f⟩

variable [LocallyCompactSpace G] [T2Space G]

def crossedFunctor : StarObj.{u} 𝕜 G ⥤ BanachAlgebraObject.{max u v} 𝕜 where
  obj X := algebra μ X
  map f := algebraMap μ f
  map_id X := BanachAlgebraObject.Hom.ext (crossed_id μ X)
  map_comp f g := BanachAlgebraObject.Hom.ext (crossed_comp μ f g)

variable [BottData 𝕜] [NeZero (BottData.d 𝕜)]

def functor (j : ℤ) : StarObj.{u} 𝕜 G ⥤ AddCommGrpCat.{max u v} :=
  crossedFunctor μ ⋙ BanachAlgebraObject.kFunctor j

end Bost.Criterion.Haar
