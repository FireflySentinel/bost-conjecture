module

public import Bost.Amenable.Asymptotic.RhoIdentityClass
public import Bost.KK.Bott11.GeneratorProductCycle

@[expose] public section

noncomputable section
open CategoryTheory

namespace Bost.Asymptotic

open Analytic Statement KK KK.Group KK.Bott11

universe u v

variable (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

theorem isIso_rhoTwo_idCycle :
    IsIso (rhoTwo (B := plane2.{u} G) (Quotient.mk (moduleHomotopySetoid
      (Obj.unit (G := G) : Obj.{u} ℂ G).susp.susp (plane2.{u} G)) (idCycle G))) := by
  rw [rhoTwo_idCycle]
  exact isIso_symbolPair G

end Bost.Asymptotic
