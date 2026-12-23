module

public import Bost.KK.Excision.Left
public import Bost.KK.Excision.Diagonalize
public import Bost.KK.BottProduct

@[expose] public noncomputable section

open CategoryTheory

namespace Bost.KK.Excision.SemiSplit

open Analytic Statement

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] {J A Q : Obj.{u} ℂ G}
  {i : EquivHom J A} {p : EquivHom A Q} (E : SemiSplit i p)

theorem comp_rho : ofHom E.coneInclusion ≫ E.rho = BottCycle.bottClass J :=
  E.comp_rho_diagonal.trans (E.cls_diagonal_eq.trans (cls_bott_frame J).symm)

theorem exists_leftInverse :
    ∃ u : MeyerNest.KKCone.obj p ⟶ J, ofHom E.coneInclusion ≫ u = 𝟙 J :=
  ⟨E.rho ≫ BottDirac.alphaClass J, by
    rw [← Category.assoc, E.comp_rho]
    exact BottProduct.beta_alpha J⟩

end Bost.KK.Excision.SemiSplit
