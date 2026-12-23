module

public import Bost.KTheory.DegreeSuspension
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


section GeneralComparison
variable [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)]
  {P Q : Type*} [NonUnitalNormedRing P] [NormedSpace 𝕜 P]
  [IsScalarTower 𝕜 P P] [SMulCommClass 𝕜 P P]
  [NonUnitalNormedRing Q] [NormedSpace 𝕜 Q]
  [IsScalarTower 𝕜 Q Q] [SMulCommClass 𝕜 Q Q]
  (j : ℤ) (f : P →ₙₐ[𝕜] C₀(cubeInterior (Fin (degreeDim 𝕜 j)), Q)) (hf : Continuous f)

def evaluationKMap : NonUnitalK 𝕜 («I» := P) 0 →+ NonUnitalK 𝕜 («I» := Q) j :=
  (degreeSuspensionK (𝕜 := 𝕜) (A := Q) j).toAddMonoidHom.comp
    (nonUnitalKComparisonMap f hf 0)

theorem evaluationKMap_apply {a : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]
    (p : Cubes (BanachUnitization 𝕜 P) κ (axis 𝕜 0 (a+1)))
    (x : NonUnitalK 𝕜 («I» := P) 0) (hx : classAt a p = x.val)
    (hn : IsNormalized (scalarQuotient 𝕜 («I» := C₀(cubeInterior (Fin (degreeDim 𝕜 j)), Q)))
      (onCubes (unitizedComparisonContinuous f hf) p)) :
    (evaluationKMap j f hf x).val =
      classAt a (degreeEv j (onCubes (unitizedComparisonContinuous f hf) p) hn) := by
  let y := nonUnitalKComparisonMap f hf 0 x
  let z := onCubes (unitizedComparisonContinuous f hf) p
  have hz : classAt a z = y.val := (map_classAt (unitizedComparisonContinuous f hf) a p).symm.trans
    (congrArg (TopK.map (unitizedComparisonContinuous f hf) 0) hx)
  exact degreeSuspensionK_apply (𝕜 := 𝕜) (A := Q) j z hn y hz

end GeneralComparison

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
local notation "Src" => GAlgebra.Crossed μ (C.susp dim)
local notation "Dst" => GAlgebra.Crossed μ A
local notation "e" => crossedUncurrying μ ι hι he (j := j)
local notation "hE" => continuous_crossedUncurrying μ ι hι he (j := j)

def uncurryingKMap : NonUnitalK 𝕜 («I» := Src) 0 →+ NonUnitalK 𝕜 («I» := Dst) j :=
  evaluationKMap (𝕜 := 𝕜) (P := Src) (Q := Dst) j e hE

omit [NeZero (BottData.c 𝕜)] in
theorem degreeDim_pos {j : ℤ} (hj : j ≠ 0) : 0 < degreeDim 𝕜 j := by
  have hd₀ := NeZero.ne (BottData.d 𝕜)
  have hd : (2 : ℤ) ≤ bdim 𝕜 := by
    unfold bdim
    exact_mod_cast (show 2 ≤ BottData.d 𝕜 + 1 by omega)
  have habs : 0 < |j| := abs_pos.mpr hj
  have hge : (2 : ℤ) * |j| ≤ (bdim 𝕜 : ℤ) * |j| :=
    mul_le_mul_of_nonneg_right hd habs.le
  have hneg := neg_abs_le j
  change 0 < (j + (bdim 𝕜 : ℤ) * |j|).toNat
  omega

omit [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)] in
theorem axisJoin_degree_zero (t : Fin (degreeDim 𝕜 0) → I) (a : ℕ)
    (s : axis 𝕜 0 a → I) : axisJoin 𝕜 0 t a s = s := by
  induction a with
  | zero =>
      funext i
      have h : degreeDim 𝕜 0 = 0 := by simp [degreeDim]
      exact Fin.elim0 (Fin.cast h i)
  | succ a ih =>
      funext i
      rcases i with i | i
      · exact congrFun (ih (s ∘ Sum.inl)) i
      · rfl


end CrossedClasses

end Bost.KTheory
