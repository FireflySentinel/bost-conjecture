module

public import Bost.KTheory.UncurryingClass

@[expose] public section

noncomputable section
open scoped Classical unitInterval ZeroAtInfty Topology
open Bost.Analytic Bost.Spec Bost.TopK Bost.Statement
open Bost.LocallyCompact Bost.LocallyCompact.CellBoundary
open Bost.Period (changeAxes)

namespace Bost.KTheory

variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜]
  [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)]
  {A : Type*} [NonUnitalNormedRing A] [NormedSpace 𝕜 A]
  [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]

local notation "dim" => degreeDim 𝕜 0
local notation "U" => cubeInterior (Fin dim)
local notation "S" => C₀(U,A)

variable (t : Fin (degreeDim 𝕜 0) → I)

local notation "e" => evaluateInterior (𝕜 := 𝕜) (A := A) (isOpen_cubeInterior (Fin dim)) t

omit [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)] in
omit [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] in
theorem continuous_degreeZeroEval : Continuous e :=
  (continuous_evaluateInterior (𝕜 := 𝕜) (A := A) (isOpen_cubeInterior (Fin dim))).comp
    (continuous_const.prodMk continuous_id)

omit [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)] in
theorem degreeEv_zero_eq {a : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]
    (p : Cubes (BanachUnitization 𝕜 S) κ (axis 𝕜 0 (a+1)))
    (hp : IsNormalized (scalarQuotient 𝕜 («I» := S)) p) :
    degreeEv 0 p hp = onCubes (unitizedComparisonContinuous e (continuous_degreeZeroEval (A := A) t)) p := by
  apply GenLoop.ext
  intro s
  have h := axisJoin_uncurryingAxes 𝕜 0 (a+1) t s
  rw [axisJoin_degree_zero t _ s] at h
  change (ev dim p hp (s ∘ uncurryingAxes 𝕜 0 (a+1))) = _
  rw [h,ev_apply]
  rfl

theorem degreeSuspensionK_zero :
    (degreeSuspensionK (𝕜 := 𝕜) (A := A) 0).toAddMonoidHom =
      nonUnitalKComparisonMap e (continuous_degreeZeroEval (A := A) t) 0 := by
  apply AddMonoidHom.ext
  intro x
  apply Subtype.ext
  obtain ⟨a,p,hp,hx⟩ := relativeK_normalized_family (scalarQuotient 𝕜 («I» := S))
    (scalarSection 𝕜) (scalarQuotient_section 𝕜) x.val x.property
  have hx' : classAt a p = x.val := (classAt_family a p).trans hx
  have h₁ := degreeSuspensionK_apply 0 p hp x hx'
  have h₂ := degreeEv_zero_eq t p hp
  change (degreeSuspensionK 0 x).val = TopK.map (unitizedComparisonContinuous e
    (continuous_degreeZeroEval (A := A) t)) 0 x.val
  exact h₁.trans ((congrArg (classAt a) h₂).trans ((map_classAt _ a p).symm.trans
    (congrArg (TopK.map _ 0) hx')))

variable {P : Type*} [NonUnitalNormedRing P] [NormedSpace 𝕜 P]
  [IsScalarTower 𝕜 P P] [SMulCommClass 𝕜 P P]
  (f : P →ₙₐ[𝕜] C₀(cubeInterior (Fin (degreeDim 𝕜 0)),A)) (hf : Continuous f)

theorem evaluationKMap_zero (g : P →ₙₐ[𝕜] A) (hg : Continuous g) (he : (e).comp f = g) :
    evaluationKMap 0 f hf = nonUnitalKComparisonMap g hg 0 := by
  unfold evaluationKMap
  rw [degreeSuspensionK_zero t]
  exact ((nonUnitalKComparisonMap_comp 0 f e hf (continuous_degreeZeroEval (A := A) t)
    ((continuous_degreeZeroEval (A := A) t).comp hf)).symm).trans
      (nonUnitalKComparisonMap_congr 0 he _ hg)

end Bost.KTheory
