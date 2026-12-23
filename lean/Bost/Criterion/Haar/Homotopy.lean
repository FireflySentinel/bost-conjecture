module

public import Bost.Criterion.Haar.Functor
public import Bost.Criterion.Universal
public import Bost.LocallyCompact.HaarKHomotopy

@[expose] public noncomputable section
attribute [local irreducible] HomotopyGroup.commGroup
open CategoryTheory MeasureTheory MeasureTheory.Measure
open scoped Classical

namespace Bost.Criterion.Haar

open KK Statement Analytic LocallyCompact LocallyCompact.HaarCrossedProduct

universe u v w

variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜] [NeZero (BottData.d 𝕜)]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [IsMulLeftInvariant μ] [SFinite μ]
  [LocallyCompactSpace G] [T2Space G]


open scoped unitInterval

theorem path_eq {X Y : BanachAlgebraObject.{w} 𝕜} (j : ℤ)
    (p : I → (X ⟶ Y)) (hp : Continuous fun z : I × X.A => (p z.1).hom z.2) :
    (BanachAlgebraObject.kFunctor j).map (p 0) =
      (BanachAlgebraObject.kFunctor j).map (p 1) := by
  apply ConcreteCategory.hom_ext
  intro x
  exact DFunLike.congr_fun
    (nonUnitalK_map_eq_of_algHomotopy (fun t => (p t).hom) hp j) x

omit [LocallyCompactSpace G] [T2Space G] in
theorem homotopyInvariant (j : ℤ) : HomotopyInvariant (functor.{u,v} (𝕜 := 𝕜) μ j) := by
  intro X Y H hH he
  let a (t : I) : EquivHom (X : Obj.{u} 𝕜 G) Y := ⟨H t,he t⟩
  have hp := continuous_familyAt (μ := μ) (α := (X : Obj.{u} 𝕜 G).alg.action)
    (β := (Y : Obj.{u} 𝕜 G).alg.action) (fun t => (H t).toNonUnitalAlgHom) hH
    (fun t => (a t).norm_le) he
  have h := path_eq (X := algebra μ X) (Y := algebra μ Y) j (fun t => Haar.algebraMap μ (a t)) hp
  exact h

end Bost.Criterion.Haar
