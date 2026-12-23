module

public import Bost.KK.Orbit.InductionData
public import Bost.Analytic.C0DiscreteProduct
public import Bost.KK.BottProductSections
public import Bost.KK.Suspension
public import Bost.MeyerNest.KKCone.Basic
public import Mathlib.Topology.Metrizable.Uniformity

@[expose] public noncomputable section

open scoped Classical ZeroAtInfty
open CategoryTheory

namespace Bost.KK.Orbit

open Analytic Statement LocallyCompact

universe u v
set_option backward.isDefEq.respectTransparency false
set_option allowUnsafeReducibility true
attribute [local reducible] Obj.suspN StarObj

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  (U : OpenSubgroup G) (D : Obj.{u} 𝕜 U) (m : ℕ)

open BottCube

local notation "B" => D.alg.carrier
local notation "J" => openCube m
local notation "T" => Cosets U

local instance orbitSuspensionCosetMetric : MetricSpace T :=
  TopologicalSpace.metrizableSpaceMetric T

abbrev indSuspensionCurry (f : C₀(T,C₀(J,B))) : C₀(J,C₀(T,B)) :=
  curryC0 (X := J) (Y := T) ((uncurryC0Discrete f).comp (Homeomorph.prodComm J T).toCocompactMap)

abbrev indSuspensionUncurry (f : C₀(J,C₀(T,B))) : C₀(T,C₀(J,B)) :=
  curryC0Discrete ((uncurryC0 (X := J) (Y := T) f).comp (Homeomorph.prodComm T J).toCocompactMap)

def indSuspensionHom : EquivHom (indObj U (D.suspN m)) ((indObj U D).suspN m) where
  toHom := {
    toFun := indSuspensionCurry U D m
    map_zero' := ZeroAtInftyContinuousMap.ext fun _ => ZeroAtInftyContinuousMap.ext fun _ => rfl
    map_add' _ _ := ZeroAtInftyContinuousMap.ext fun _ => ZeroAtInftyContinuousMap.ext fun _ => rfl
    map_mul' _ _ := ZeroAtInftyContinuousMap.ext fun _ => ZeroAtInftyContinuousMap.ext fun _ => rfl
    map_smul' _ _ := ZeroAtInftyContinuousMap.ext fun _ => ZeroAtInftyContinuousMap.ext fun _ => rfl
    map_star' _ := ZeroAtInftyContinuousMap.ext fun _ => ZeroAtInftyContinuousMap.ext fun _ => rfl }
  equivariant g a := by
    apply ZeroAtInftyContinuousMap.ext
    intro j
    apply ZeroAtInftyContinuousMap.ext
    intro i
    change (show Susp m B from indAction U (D.suspN m) g a i) j =
      indAction U D g (indSuspensionCurry U D m a j) i
    rw [indAction_apply,indAction_apply]
    rfl

omit [LocallyCompactSpace G] [T2Space G] in
theorem indSuspensionHom_bijective : Function.Bijective (indSuspensionHom U D m).toHom := by
  have h : Function.LeftInverse (indSuspensionUncurry U D m) (indSuspensionCurry U D m) :=
    fun _ => ZeroAtInftyContinuousMap.ext fun _ => ZeroAtInftyContinuousMap.ext fun _ => rfl
  have h' : Function.RightInverse (indSuspensionUncurry U D m) (indSuspensionCurry U D m) :=
    fun _ => ZeroAtInftyContinuousMap.ext fun _ => ZeroAtInftyContinuousMap.ext fun _ => rfl
  exact ⟨h.injective,h'.surjective⟩

def indSuspensionIso : indObj U (D.suspN m) ≅ (indObj U D).suspN m :=
  MeyerNest.KKCone.isoOfBijective (indSuspensionHom U D m) (indSuspensionHom_bijective U D m)

end Bost.KK.Orbit
