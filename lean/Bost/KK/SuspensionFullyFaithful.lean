module

public import Bost.KK.SuspensionIteration
public import Bost.KK.BottProduct
public import Bost.KK.BottFlipCycle

@[expose] public section

noncomputable section
open CategoryTheory TopologicalSpace
namespace Bost.KK
open Statement
universe u v
variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

def suspensionPeriodicity : suspensionN.{u,v} (𝕜:=𝕜) (G:=G) 8 ≅ 𝟭 _ := by
  let F := suspensionN.{u,v} (𝕜:=𝕜) (G:=G) 8
  let α : ∀ X : Obj.{u} 𝕜 G, F.obj X ⟶ X := fun X => BottDirac.alphaClass X
  refine (iso_of_natural_split F BottCycle.beta α ?_ ?_).symm
  · intro X
    exact BottProduct.beta_alpha X
  · intro X
    exact BottCycle.beta_suspension X

instance suspensionFaithful : (suspension.{u,v} (𝕜:=𝕜) (G:=G)).Faithful :=
  suspension_faithful_of_periodicity 7 suspensionPeriodicity

instance suspensionFull : (suspension.{u,v} (𝕜:=𝕜) (G:=G)).Full :=
  suspension_full_of_periodicity 7 suspensionPeriodicity

instance suspensionEssSurj : (suspension.{u,v} (𝕜:=𝕜) (G:=G)).EssSurj where
  mem_essImage X := by
    refine ⟨(functorIterate suspension 7).obj X,⟨?_⟩⟩
    exact ((functorIterate_succ_right suspension 7).symm.app X) ≪≫
      ((suspensionIterateIso 8).symm.app X) ≪≫ (suspensionPeriodicity.app X)

end Bost.KK
