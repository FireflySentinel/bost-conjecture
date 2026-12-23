module

public import Bost.LocallyCompact.CellEvaluation
public import Bost.Analytic.RelativeRepresentatives

@[expose] public section

noncomputable section
open scoped ZeroAtInfty unitInterval Matrix.Norms.Operator
open Set Topology WithLp Bost.TopK Bost.Spec Bost.Analytic

namespace Bost.LocallyCompact.CellBoundary

variable {𝕜 : Type} {A X : Type*} [RCLike 𝕜] [TopologicalSpace X] [T2Space X]
  [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
  {U : Set X} (hU : IsOpen U) {ι : Type} [Fintype ι] [DecidableEq ι]

local notation "R" => BanachUnitization 𝕜 (C₀(U,A))
local notation "D" => BanachUnitization 𝕜 A

def cellEvaluation (x : X) : R →A[𝕜] D := by
  let f : C₀(U,A) →ₙₐ[𝕜] A := evaluateInterior hU x
  have hin : Continuous (fun a : C₀(U,A) => (x,a)) := continuous_const.prodMk continuous_id
  have hf : Continuous f := (continuous_evaluateInterior (𝕜 := 𝕜) hU).comp hin
  exact unitizedComparisonContinuous f hf

theorem continuous_evalProj :
    Continuous (fun w : X × Proj R ι => onProj (cellEvaluation hU w.1) w.2) := by
  apply Continuous.subtype_mk
  apply continuous_matrix
  intro i j
  let k (w : X × Proj R ι) : X × R := (w.1,w.2.val i j)
  have hk : Continuous k := continuous_fst.prodMk (continuous_snd.subtype_val.matrix_elem i j)
  change Continuous (fun w => evaluateUnitizedInterior (𝕜 := 𝕜) hU (k w).1 (k w).2)
  exact (continuous_evaluateUnitizedInterior (𝕜 := 𝕜) hU).comp hk

theorem cellEvaluation_scalar (x : X) (f : R) :
    scalarQuotient 𝕜 («I» := A) (cellEvaluation hU x f) = scalarQuotient 𝕜 («I» := C₀(U,A)) f := by
  change scalarQuotient 𝕜 (unitizedComparison (evaluateInterior (𝕜 := 𝕜) hU x) f) = _
  exact unitizedComparison_square (𝕜 := 𝕜) (E := C₀(U,A)) («R» := A) (evaluateInterior hU x) f

theorem cellEvaluation_offInterior (x : X) (hx : x ∉ U) (f : R) :
    cellEvaluation hU x f = scalarSection 𝕜 («I» := A) (scalarQuotient 𝕜 f) := by
  change evaluateUnitizedInterior hU x f = _
  rw [evaluateUnitizedInterior_of_notMem hU x hx]
  rfl

theorem evalProj_offInterior (x : X) (hx : x ∉ U)
    (p : Proj R ι) (hp : onProj (scalarQuotient 𝕜) p = reference 𝕜 ι) :
    onProj (cellEvaluation hU x) p = reference D ι := by
  have he : onProj (cellEvaluation hU x) p =
      onProj (scalarSection 𝕜 («I» := A)) (onProj (scalarQuotient 𝕜) p) := by
    apply Subtype.ext
    exact Matrix.ext fun i j => cellEvaluation_offInterior hU x hx (p.val i j)
  rw [he,hp,onProj_ref]

end Bost.LocallyCompact.CellBoundary
