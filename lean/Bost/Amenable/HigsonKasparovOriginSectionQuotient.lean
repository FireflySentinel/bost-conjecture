module

public import Bost.Amenable.HigsonKasparovOriginSectionLift
public import Bost.Amenable.HigsonKasparovCompositeCentral
public import Bost.Amenable.HigsonKasparovVacuumScalar

@[expose] public section

noncomputable section
open Set Filter Topology TopologicalSpace
open scoped ZeroAtInfty BoundedContinuousFunction unitInterval

namespace Bost.Amenable.HigsonKasparov

open Bost.Analytic Bost.Statement Bost.KK Bost.Asymptotic Deformation ContinuousField FockSpace

universe u v

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [SeparableSpace H] (h : CompactWeight H)

theorem diracQuotient_originSectionLift {G : Type v} [Group G] [TopologicalSpace G]
    (hcompat : BasicCompatible h) (a : Susp 1 (dualUnit.{u,v} G).alg.carrier) :
    diracQuotient (basicFamily h) (basicFamily_compact h) (isBasicFamily_basicFamily h hcompat)
        (originSectionLift h hcompat
          (innerSymbol (show C₀(openCube 1, ULift.{u} ℂ) from a))) =
      baseDualDirac.{u,v} H (G := G) a :=
  diracQuotient_originSectionLift_unit h hcompat
    (innerSymbol (show C₀(openCube 1, ULift.{u} ℂ) from a))

end Bost.Amenable.HigsonKasparov
