module

public import Bost.KTheory.UncurryingRepresentative
public import Bost.KTheory.UncurryingNaturality
public import Bost.KTheory.Suspension
public import Bost.LocallyCompact.HaarHomotopyFamily
public import Bost.LocallyCompact.HaarCoefficientComposition
public import Bost.Analytic.NonUnitalKFunctoriality

@[expose] public section

noncomputable section
open scoped Classical unitInterval ZeroAtInfty Topology
open MeasureTheory MeasureTheory.Measure Bost.LocallyCompact
open Bost.Analytic Bost.Spec Bost.TopK Bost.Statement
open Bost.LocallyCompact.CellBoundary Bost.LocallyCompact.HaarCrossedProduct
open Bost.Period (changeAxes)

namespace Bost.KTheory


variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜]


section GeneralFactor

variable [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)]
  {X Y Z : Type*} [NonUnitalNormedRing X] [NormedSpace 𝕜 X] [IsScalarTower 𝕜 X X]
  [SMulCommClass 𝕜 X X] [NonUnitalNormedRing Y] [NormedSpace 𝕜 Y]
  [IsScalarTower 𝕜 Y Y] [SMulCommClass 𝕜 Y Y] [NonUnitalNormedRing Z] [NormedSpace 𝕜 Z]
  [IsScalarTower 𝕜 Z Z] [SMulCommClass 𝕜 Z Z]
  (j : ℤ) (f : X →ₙₐ[𝕜] Y) (hf : Continuous f)
  (g : Y →ₙₐ[𝕜] C₀(cubeInterior (Fin (degreeDim 𝕜 j)), Z)) (hg : Continuous g)

def EvaluationFactorEquation (h : X →ₙₐ[𝕜] C₀(cubeInterior (Fin (degreeDim 𝕜 j)), Z))
    (hh : Continuous h) : Prop :=
  evaluationKMap j h hh = (evaluationKMap j g hg).comp (nonUnitalKComparisonMap f hf 0)

theorem evaluationKMap_factor (h : X →ₙₐ[𝕜] C₀(cubeInterior (Fin (degreeDim 𝕜 j)), Z))
    (hh : Continuous h) (he : h = g.comp f) :
    evaluationKMap j h hh = (evaluationKMap j g hg).comp (nonUnitalKComparisonMap f hf 0) := by
  unfold evaluationKMap
  have e := (nonUnitalKComparisonMap_congr 0 he hh (hg.comp hf)).trans
    (nonUnitalKComparisonMap_comp 0 f g hf hg (hg.comp hf))
  rw [e,AddMonoidHom.comp_assoc]

end GeneralFactor

section CrossedClasses

universe u v
variable [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [IsMulLeftInvariant μ] [SFinite μ]
  {A C : GAlgebra.{u} 𝕜 G} [A.action.StronglyContinuous]
  (ι : C.carrier →⋆ₙₐ[𝕜] A.carrier) (hι : ∀ b, ‖ι b‖ ≤ ‖b‖)
  (he : ∀ (g : G) b, ι (C.action g b) = A.action g (ι b))
  {j : ℤ} [(C.susp (degreeDim 𝕜 j)).action.StronglyContinuous]

local notation "dim" => degreeDim 𝕜 j
local notation "P" => GAlgebra.Crossed μ (C.susp dim)
local notation "Q" => GAlgebra.Crossed μ A
local notation "V" => BanachUnitization 𝕜 P
local notation "W" => BanachUnitization 𝕜 Q
local notation "e" => crossedUncurrying μ ι hι he (j := j)
local notation "hE" => continuous_crossedUncurrying μ ι hι he (j := j)

omit [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)] in
theorem crossedEvaluationRelation {a r : ℕ} {p : Cubes V (Fin r) (axis 𝕜 0 (a+1))}
    {q : Cubes W (Fin r) (axis 𝕜 j (a+1))}
    (h : IsUncurrying μ ι hι he p q) : EvaluationRelation e p q := by
  intro t s
  have heval : (evaluateInterior (𝕜 := 𝕜) (isOpen_cubeInterior (Fin dim)) t).comp e =
      evalCrossed μ ι hι he t := by
    apply NonUnitalAlgHom.ext
    intro x
    exact crossedUncurrying_eval μ ι hι he (j := j) t x
  exact (h t s).trans (congrArg (fun g : P →ₙₐ[𝕜] Q => (p s).val.map (unitizedComparison g)) heval.symm)

def crossedClassFormula {a r : ℕ} (p : Cubes V (Fin r) (axis 𝕜 0 (a+1)))
    (q : Cubes W (Fin r) (axis 𝕜 j (a+1))) : Prop := by
  let k := uncurryingKMap μ ι hι he (j := j)
  have rel := RepresentsEvaluation (𝕜 := 𝕜) («P» := P) («Q» := Q) (j := j) (a := a) (κ := Fin r)
  exact rel k p q

theorem uncurryingKMap_apply {a r : ℕ} {p : Cubes V (Fin r) (axis 𝕜 0 (a+1))}
    {q : Cubes W (Fin r) (axis 𝕜 j (a+1))}
    (h : IsUncurrying μ ι hι he p q) : crossedClassFormula μ ι hι he p q := by
  have hrel := crossedEvaluationRelation μ ι hι he h
  have h' := evaluationKMap_apply_of_relation (𝕜 := 𝕜) («P» := P) («Q» := Q) e hE (p := p) (q := q)
  exact h' hrel

end CrossedClasses

section CrossedNaturality

universe u v
variable [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [IsMulLeftInvariant μ] [SFinite μ]
  {A C : GAlgebra.{u} 𝕜 G} [A.action.StronglyContinuous]
  (ι : C.carrier →⋆ₙₐ[𝕜] A.carrier) (hι : ∀ b, ‖ι b‖ ≤ ‖b‖)
  (he : ∀ (g : G) b, ι (C.action g b) = A.action g (ι b))
  {j : ℤ} [(C.susp (degreeDim 𝕜 j)).action.StronglyContinuous]
  [(A.susp (degreeDim 𝕜 j)).action.StronglyContinuous]

local notation "dim" => degreeDim 𝕜 j
local notation "P" => GAlgebra.Crossed μ (C.susp dim)
local notation "PA" => GAlgebra.Crossed μ (A.susp dim)
local notation "Q" => GAlgebra.Crossed μ A
local notation "IdA" => NonUnitalStarAlgHom.id 𝕜 A.carrier

theorem uncurryingKMap_factor :
    EvaluationFactorEquation (𝕜 := 𝕜) (X := P) (Y := PA) (Z := Q) j
      (crossedSuspendedCoefficient μ ι hι he (j := j))
      (continuous_crossedSuspendedCoefficient μ ι hι he (j := j))
      (crossedUncurrying μ IdA (fun _ => le_rfl) (fun _ _ => rfl) (j := j))
      (continuous_crossedUncurrying μ IdA (fun _ => le_rfl) (fun _ _ => rfl) (j := j))
      (crossedUncurrying μ ι hι he (j := j)) (continuous_crossedUncurrying μ ι hι he (j := j)) := by
  have h := evaluationKMap_factor (𝕜 := 𝕜) (X := P) (Y := PA) (Z := Q) j
    (crossedSuspendedCoefficient μ ι hι he (j := j))
    (continuous_crossedSuspendedCoefficient μ ι hι he (j := j))
    (crossedUncurrying μ IdA (fun _ => le_rfl) (fun _ _ => rfl) (j := j))
    (continuous_crossedUncurrying μ IdA (fun _ => le_rfl) (fun _ _ => rfl) (j := j))
    (crossedUncurrying μ ι hι he (j := j)) (continuous_crossedUncurrying μ ι hι he (j := j))
    (crossedUncurrying_factor μ ι hι he (j := j))
  exact h

end CrossedNaturality

end Bost.KTheory
