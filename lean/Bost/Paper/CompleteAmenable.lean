module

public import Bost.Amenable.Asymptotic.AssemblyProper
public import Bost.Amenable.Asymptotic.AssemblyAmenable

@[expose] public noncomputable section
open CategoryTheory

namespace Bost.Paper

open Bost.Analytic Bost.KK Bost.Amenable.HigsonKasparov

theorem exists_retract_of_invariantMean
    (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] (m : InvariantRUCMean G) :
    ∃ P : ProperSupportedObject.{0,0} G,
      ∃ b : (Obj.unit : Obj.{0} ℂ G) ⟶ P.obj.susp,
        ∃ d : P.obj.susp ⟶ Obj.unit, b ≫ d = 𝟙 _ :=
  exists_retract_of_amenable.{0}
    (fun _ _ _ _ _ _ _ _ _ _ _ _ A hlinear hcocycle hproper =>
      exists_isIso_dual_product_amenable A hlinear hcocycle hproper) G m

end Bost.Paper
