module

public import Bost.Amenable.Asymptotic.AssemblyInvertible
public import Bost.Amenable.HigsonKasparov
public import Bost.Amenable.HigsonKasparovDualDiracCycle
public import Bost.Amenable.HigsonKasparovExtensionRepresentation

@[expose] public section

noncomputable section
open TopologicalSpace CategoryTheory

namespace Bost.Amenable.HigsonKasparov

open Bost.Analytic Bost.KK Bost.Asymptotic

universe u

theorem exists_retract_of_amenable
    (h : ∀ (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
      (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      [SeparableSpace H] (A : AffineData H G) (hlinear : ∀ x, Continuous fun g => A.linear g x)
      (hcocycle : Continuous A.cocycle),
      IsProperMap (fun z : G × Center H => (centerAction H A z.1 z.2, z.2)) →
      ∃ y : OddCycle (hilbertAlgebraObject A hlinear hcocycle) (diracCoefficient.{u,u} G),
        IsIso (oddClass (Quotient.mk (oddHomotopySetoid (dualUnit.{u,u} G)
            (hilbertAlgebraObject A hlinear hcocycle))
          (dualDiracOddCycle A hlinear hcocycle)) ≫
          KK.suspClasses (oddClass (Quotient.mk (oddHomotopySetoid
            (hilbertAlgebraObject A hlinear hcocycle) (diracCoefficient.{u,u} G)) y))))
    (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] (m : InvariantRUCMean G) :
    ∃ P : ProperSupportedObject.{u,u} G,
      ∃ b : (Obj.unit : Obj.{u} ℂ G) ⟶ P.obj.susp,
        ∃ d : P.obj.susp ⟶ Obj.unit, b ≫ d = 𝟙 _ := by
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  obtain ⟨H, hAdd, hInner, hComplete, hSeparable, A, hlinear, hcocycle, hproper⟩ :=
    amenable_proper_center m
  let _ : NormedAddCommGroup H := hAdd
  let _ : InnerProductSpace ℝ H := hInner
  let _ : CompleteSpace H := hComplete
  let _ : SeparableSpace H := hSeparable
  obtain ⟨y, hy⟩ := h G H A hlinear hcocycle hproper
  exact ⟨hilbertAlgebraProperSupported A hlinear hcocycle hproper,
    exists_retract_of_isIso_product (dualDiracOddCycle A hlinear hcocycle) y hy⟩

end Bost.Amenable.HigsonKasparov
