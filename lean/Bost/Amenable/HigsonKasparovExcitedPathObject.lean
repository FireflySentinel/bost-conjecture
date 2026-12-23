module

public import Bost.Amenable.HigsonKasparovExcitedPath
public import Bost.Amenable.HigsonKasparovExcitedSymbolRotation
public import Bost.Amenable.HigsonKasparovTransposition
public import Bost.Amenable.HigsonKasparovCompositeCentral
public import Bost.Amenable.Asymptotic.FiberCentral
public import Bost.Amenable.Asymptotic.OrbitBaire

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace ContinuousLinearMap InnerProductSpace
open scoped unitInterval ZeroAtInfty BoundedContinuousFunction InnerProductSpace

namespace Bost.Amenable.HigsonKasparov

open Bost.Analytic Bost.Statement Bost.KK Bost.Asymptotic ContinuousField FockSpace
open Bost.Criterion.Universal
open Deformation (Time zeroFilter)

universe u v

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [SeparableSpace H] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  (A : AffineData H G) (hlinear : ∀ x, Continuous fun g => A.linear g x)
  (hcocycle : Continuous A.cocycle) (h : CompactWeight H)

abbrev linearPathObj : HilbertObj (diracCoefficient.{u,v} G).path :=
  diracPathObj A hlinear hcocycle (fun _ : I => MonoidHom.id G) continuous_snd

def linearPathFiber (l : I) :
    ModuleFiber (linearPathObj A hlinear hcocycle) l
      (diracBottTarget.{u,v} A hlinear hcocycle) :=
  diracPathFiber A hlinear hcocycle (fun _ : I => MonoidHom.id G) continuous_snd l A hlinear
    hcocycle (fun _ => rfl) (fun _ => rfl)

def linearPathSection (a : C₀(openCube 1, ULift.{u} ℂ)) :
    (linearPathObj.{u,v} A hlinear hcocycle).module.hilbert.adjointable :=
  excitedPathOperator h (innerSymbol a)

end Bost.Amenable.HigsonKasparov
