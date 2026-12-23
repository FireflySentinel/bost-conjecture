module

public import Bost.KK.BottScalarCycle
public import Bost.KK.Descent.Factorization.ComparisonPerturbation

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace ContinuousLinearMap
open scoped InnerProductSpace

namespace Bost.KK.BottScalarCycle

open Analytic Statement Criterion.Universal BottTensor Factorization Factorization.Kernel Bost.KK.Group

universe u v

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  (X : Obj.{u} 𝕜 G) (H : Type) [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  [SeparableSpace H] (v₀ : H) (hv : ‖v₀‖ = 1)
  (D D' : FredholmData (𝕜 := 𝕜) H)


local notation "A" => X.alg.carrier
local notation "M" => selfHilbertModule (𝕜 := 𝕜) (B := X.alg.carrier)
local notation "L" => HilbertTensor.hilb (𝕜 := 𝕜) M H
local notation "c" => cycle X H v₀ hv D
local notation "d" => cycle X H v₀ hv D'

local instance perturbationCStar : Fact (IsCStar 𝕜 A) := ⟨X.admissible.2.1⟩

def scalarDelta : (L).adjointable := matrixAmp X H (D'.operator-D.operator)

omit [SeparableSpace H] in
theorem scalarDelta_odd (hg : D'.grading = D.grading) :
    matrixAmp X H D.grading * scalarDelta X H D D' = -(scalarDelta X H D D' * matrixAmp X H D.grading) := by
  change ampHom X H D.grading * ampHom X H (D'.operator-D.operator) = _
  change _ = -(ampHom X H (D'.operator-D.operator) * ampHom X H D.grading)
  rw [← map_mul,← map_mul,← map_neg]
  congr 1
  have h : D.grading * D'.operator = -(D'.operator * D.grading) := by
    simpa only [hg] using D'.operator_odd
  rw [mul_sub,sub_mul,h,D.operator_odd]
  abel

omit [SeparableSpace H] in
theorem scalarDelta_right (hK : IsCompactOperator (D'.operator-D.operator)) (a : A) :
    (scalarDelta X H D D').val * representation X H a ∈ (L).compactOperators := by
  change (scalarAmpCLM' H A M (D'.operator-D.operator)).val *
    (coeffAmp H A M (fullLeftHom X a)).val ∈ _
  exact scalarCoeffAmpCompact H A M _ (compactOperator_mem_scalar H _ hK) _
    (selfLeft_mem_compact (RealCStar.mem_closure_span_mul_star_rclike X.admissible.2.1 a))

omit [SeparableSpace H] in
theorem scalarDelta_left (hK : IsCompactOperator (D'.operator-D.operator)) (a : A) :
    representation X H a * (scalarDelta X H D D').val ∈ (L).compactOperators := by
  rw [show representation X H a * (scalarDelta X H D D').val =
    (scalarDelta X H D D').val * representation X H a from (congrArg Subtype.val
      (matrixAmp_commute_repBase X H (D'.operator-D.operator) a).eq).symm]
  exact scalarDelta_right X H D D' hK a

omit [SeparableSpace H] in
theorem scalarDelta_add :
    matrixAmp X H D.operator + scalarDelta X H D D' = matrixAmp X H D'.operator := by
  change ampHom X H D.operator + ampHom X H (D'.operator-D.operator) = ampHom X H D'.operator
  rw [← map_add]
  congr 1
  abel

variable [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

theorem scalarPerturbation_class (hg : D'.grading = D.grading)
    (hK : IsCompactOperator (D'.operator-D.operator)) :
    cls (cycle X H v₀ hv D) = cls (cycle X H v₀ hv D') := by
  let T : ↥((c).E.hilbert.adjointable) := scalarDelta X H D D'
  have ho : (c).grading*T = -(T*(c).grading) := scalarDelta_odd X H D D' hg
  let hl := scalarDelta_left X H D D' hK
  let hr := scalarDelta_right X H D D' hK
  let z := localPerturbationCycle c T ho hl hr
  have he : CycleEquiv z.toKasparovCycle (d).toKasparovCycle :=
    { map := ContinuousLinearEquiv.refl 𝕜 (L).V
      right _ _ := rfl
      inner _ _ := rfl
      action _ _ := rfl
      grading x := by
        change (matrixAmp X H D.grading).val x = (matrixAmp X H D'.grading).val x
        rw [hg]
      representation _ _ := rfl
      operator x := by
        change ((c).operator + T).val x = (d).operator.val x
        exact DFunLike.congr_fun (congrArg Subtype.val (scalarDelta_add X H D D')) x }
  exact (localPerturbation_class c T ho hl hr).trans he.mk_eq

end Bost.KK.BottScalarCycle
