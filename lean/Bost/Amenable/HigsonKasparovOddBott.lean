module

public import Bost.Amenable.HigsonKasparovBottCycle
public import Bost.Amenable.HigsonKasparovOddSuspensionCycle
public import Bost.KK.External.TensorObject
public import Bost.KK.Suspension

@[expose] public noncomputable section

open Bost.Analytic Bost.Amenable.HigsonKasparov.OddSuspension Bost.KK
open Bost.Statement ContinuousLinearMap TopologicalSpace CategoryTheory

namespace Bost.Amenable.HigsonKasparov

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [SeparableSpace H] (A : AffineData H G)
  (hlinear : ∀ x, Continuous fun g => A.linear g x) (hcocycle : Continuous A.cocycle)

local notation "P" => hilbertAlgebraObject A hlinear hcocycle
local instance : SeparableSpace (HilbertAlgebra H) := hilbertAlgebra_separable H

local instance : Fact (IsCStar ℂ (HilbertAlgebra H)) := ⟨hilbertAlgebra_isCStar⟩

def liftedScalarRepresentation : (Obj.unit (G:=G) : Obj.{u} ℂ G).alg.carrier →ₙₐ[ℂ]
    (HilbertAlgebra H →L[ℂ] HilbertAlgebra H) :=
  (scalarSelfRep (HilbertAlgebra H)).comp (Obj.unitDown (G:=G)).toNonUnitalAlgHom

def oddDualDirac : OddCycle (Obj.unit (G:=G) : Obj.{u} ℂ G).alg.action (P).alg.action := by
  let c := dualDiracCycle A hlinear hcocycle
  exact {
    E := c.E
    countablyGenerated := c.countablyGenerated
    representation := liftedScalarRepresentation
    representation_star a := c.representation_star a.down
    representation_bound a := c.representation_bound a.down
    representation_equivariant g a := c.representation_equivariant g a.down
    operator := c.operator
    operator_star := globalBottAdjointable_star H
    compact_commutator a := c.compact_commutator a.down
    compact_square a := c.compact_square a.down
    compact_equivariance g a := c.compact_equivariance g a.down
    continuous_domain := ⟨fun _ => continuous_const⟩
    continuous_codomain := c.continuous_codomain
    continuous_module := c.continuous_module
    continuous_equivariance_defect a := c.continuous_equivariance_defect a.down }

variable [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

local instance : Fact (IsCStar ℂ (P).alg.carrier) := ⟨(P).admissible.2.1⟩

def dualDiracClass : (Obj.unit (G:=G) : Obj.{u} ℂ G) ⟶ (P).susp :=
  cls (toSuspensionCycle (oddDualDirac A hlinear hcocycle))

end Bost.Amenable.HigsonKasparov
