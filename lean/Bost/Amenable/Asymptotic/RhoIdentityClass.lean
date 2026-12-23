module

public import Bost.Amenable.Asymptotic.RhoCycleEquiv
public import Bost.Amenable.Asymptotic.ProductPair
public import Bost.Amenable.Asymptotic.RhoTwo

@[expose] public section

noncomputable section
open CategoryTheory

namespace Bost.Asymptotic

open Analytic Statement KK KK.Group KK.Bott11

universe u v

variable (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

theorem rhoTwo_idCycle :
    rhoTwo (B := plane2.{u} G) (Quotient.mk (moduleHomotopySetoid
        (Obj.unit (G := G) : Obj.{u} ℂ G).susp.susp (plane2.{u} G)) (idCycle G)) =
      cls (symbolCycle.{u} G productFirst productSecond pair_unimodular) :=
  (rhoTwo_mk (B := plane2.{u} G) (idCycle G)).trans
    ((cls_rho_eq_symbol.{u} G rho_unimodular).symm.trans (cls_pair_eq_rho.{u} G).symm)

end Bost.Asymptotic
