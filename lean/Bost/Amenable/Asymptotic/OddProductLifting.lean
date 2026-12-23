module

public import Bost.Amenable.Asymptotic.OddProductOperators

@[expose] public section

noncomputable section
open TopologicalSpace ContinuousLinearMap Matrix
open scoped ZeroAtInfty BoundedContinuousFunction

namespace Bost.Asymptotic

open Analytic Statement KK KK.Group KK.Suspension Criterion.Universal
  Amenable.HigsonKasparov.OddSuspension

universe u v

set_option Elab.async false
set_option quotPrecheck false

variable {G : Type v} [Group G] [TopologicalSpace G] {A B : Obj.{u} ℂ G}
  (x : OddCycle (Obj.unit (G := G) : Obj.{u} ℂ G) A) (y : OddCycle A B)
  (κ : x.target.module.hilbert.V ≃L[ℂ] A.alg.carrier)

local instance oddCoefficientALift : Fact (IsCStar ℂ A.alg.carrier) := ⟨A.admissible.2.1⟩
local instance oddCoefficientBLift : Fact (IsCStar ℂ B.alg.carrier) := ⟨B.admissible.2.1⟩

local notation "E" => y.target
local notation "π" => y.representation
local notation "M" => y.target.module.hilbert
local notation "Mx" => x.target.module.hilbert
local notation "W" => squareModule y.target
local notation "Z" => cliffordModule y.target
local notation "Vx" => C₀(openCube 1, (sumModule x.target.module.hilbert x.target.module.hilbert).V)
local notation "Vy" => C₀(openCube 1, C₀(openCube 1,
  (sumModule y.target.module.hilbert y.target.module.hilbert).V))
local notation "Uc" => oddUnitary

variable [IsTopologicalGroup G]

local notation "x'" => (OddCycle.suspensionCycle x)
local notation "y'" => (Bost.KK.Suspension.suspCycle B.susp.admissible.2.1 1
  (OddCycle.suspensionCycle y))

theorem kappaPr_operator (a : Fin 2) (e : Vx) (s : openCube 1) :
    kappaPr x κ a ((x').operator.val e) s =
      cosineWeight s • κ (x.symmetry.val (sumProjection Mx a.rev (e s))) +
        (sineWeight s * cliffordPhase a) • κ (sumProjection Mx a.rev (e s)) := by
  change κ (sumProjection Mx a (cosineWeight s • (pairReal Mx x.symmetry).val (e s) +
    sineWeight s • (pairImag Mx).val (e s))) = _
  have h1 : sumProjection Mx a (cosineWeight s • (pairReal Mx x.symmetry).val (e s) +
      sineWeight s • (pairImag Mx).val (e s)) =
      cosineWeight s • x.symmetry.val (sumProjection Mx a.rev (e s)) +
        (sineWeight s * cliffordPhase a) • sumProjection Mx a.rev (e s) := by
    rw [map_add, map_smul, map_smul, mul_smul]
    fin_cases a
    · rfl
    · change cosineWeight s • x.symmetry.val (e s).1 + sineWeight s • (Complex.I • (-(e s).1)) =
        cosineWeight s • x.symmetry.val (e s).1 + sineWeight s • ((-Complex.I) • (e s).1)
      rw [smul_neg, neg_smul]
  rw [h1, map_add, map_smul, map_smul]

theorem oddProduct_lift {R : (M).adjointable} (hR : Lifts E π x κ x.symmetry R) (e : Vx)
    (η : Vy) :
    (oddLift y R).val (oddProductMap x y κ e η) =
      oddProductMap x y κ ((x').operator.val e) η := by
  refine (cliffordSlots E).ext fun p => ?_
  let e1 : Vx := (x').operator.val e
  change cliffordComp E p ((oddLift y R).val (oddProductMap x y κ e η)) =
    cliffordComp E p (oddProductMap x y κ e1 η)
  rw [oddLift, comp_clifford_oddProductMap, comp_oddProductMap]
  refine Finset.sum_congr rfl fun q _ => congrArg (Uc p q • ·) ?_
  obtain ⟨a, b⟩ := q
  have h0 (v : (W).V) : (0 : (W).adjointable).val v = 0 := rfl
  have h2 : (![oddXs y R, oddSigmaS y, 0, 0] : Fin 4 → (W).adjointable) 2 = 0 := rfl
  have h3 : (![oddXs y R, oddSigmaS y, 0, 0] : Fin 4 → (W).adjointable) 3 = 0 := rfl
  rw [Fin.sum_univ_four, h2, h3]
  simp only [h0, smul_zero, Finset.sum_const_zero, add_zero]
  change (∑ q', oddSource 0 (a, b) q' • (oddXs y R).val (oddProductTerm x y κ e η q')) +
      (∑ q', oddSource 1 (a, b) q' • (oddSigmaS y).val (oddProductTerm x y κ e η q')) =
    oddProductTerm x y κ e1 η (a, b)
  rw [source_sum_zero, source_sum_one]
  refine squareValue_ext E fun s r => ?_
  change cosineWeight s • R.val ((π (κ (sumProjection Mx a.rev (e s)))).val
        (sumProjection M b (η s r))) +
      cliffordPhase a • (sineWeight s • (π (κ (sumProjection Mx a.rev (e s)))).val
        (sumProjection M b (η s r))) =
    (π (kappaPr x κ a e1 s)).val (sumProjection M b (η s r))
  have h1 : kappaPr x κ a e1 s =
      cosineWeight s • κ (x.symmetry.val (sumProjection Mx a.rev (e s))) +
        (sineWeight s * cliffordPhase a) • κ (sumProjection Mx a.rev (e s)) :=
    kappaPr_operator x κ a e s
  rw [h1, hR (sumProjection Mx a.rev (e s)), map_add π, map_smul π, map_smul π,
    smul_smul, mul_comm (cliffordPhase a)]
  rfl

end Bost.Asymptotic
