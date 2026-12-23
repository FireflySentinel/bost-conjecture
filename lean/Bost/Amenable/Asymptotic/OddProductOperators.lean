module

public import Bost.Amenable.Asymptotic.OddProductMapCore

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

local instance oddCoefficientAOps : Fact (IsCStar ℂ A.alg.carrier) := ⟨A.admissible.2.1⟩
local instance oddCoefficientBOps : Fact (IsCStar ℂ B.alg.carrier) := ⟨B.admissible.2.1⟩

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

def oddXs (R : y.target.module.hilbert.adjointable) : (W).adjointable :=
  biHom E (outerScalar E cosineWeight.toBCF * squareConstant E R)

def oddSigmaS : (W).adjointable := biHom E (outerScalar E sineWeight)

def oddTr : (W).adjointable :=
  biHom E (innerScalar E cosineWeight.toBCF * squareConstant E y.symmetry)

def oddSigmaR : (W).adjointable := biHom E (innerScalar E sineWeight)

omit [IsTopologicalGroup G] in
theorem squareValue_oddXs (R : (M).adjointable) (w : (W).V) (s r : openCube 1) :
    squareValue E ((oddXs y R).val w) s r = cosineWeight s • R.val (squareValue E w s r) := rfl

omit [IsTopologicalGroup G] in
theorem squareValue_oddSigmaS (w : (W).V) (s r : openCube 1) :
    squareValue E ((oddSigmaS y).val w) s r = sineWeight s • squareValue E w s r := rfl

omit [IsTopologicalGroup G] in
theorem squareValue_oddTr (w : (W).V) (s r : openCube 1) :
    squareValue E ((oddTr y).val w) s r =
      cosineWeight r • y.symmetry.val (squareValue E w s r) := rfl

omit [IsTopologicalGroup G] in
theorem squareValue_oddSigmaR (w : (W).V) (s r : openCube 1) :
    squareValue E ((oddSigmaR y).val w) s r = sineWeight r • squareValue E w s r := rfl

def sineField (f : C₀(openCube 1, A.alg.carrier)) : C₀(openCube 1, A.alg.carrier) where
  toFun s := sineWeight s • f s
  continuous_toFun := sineWeight.continuous.smul f.continuous
  zero_at_infty' := by
    refine squeeze_zero_norm (fun s => ?_) (tendsto_zero_iff_norm_tendsto_zero.mp f.zero_at_infty')
    rw [norm_smul]
    refine mul_le_of_le_one_left (norm_nonneg _) ?_
    rw [sineWeight_apply, Complex.norm_real]
    exact norm_cubeSine_le s.val

def cosineField (f : C₀(openCube 1, A.alg.carrier)) : C₀(openCube 1, A.alg.carrier) where
  toFun s := cosineWeight s • leftElement x κ x.symmetry (f s)
  continuous_toFun := cosineWeight.continuous.smul
    ((leftElement x κ x.symmetry).continuous.comp f.continuous)
  zero_at_infty' := by
    have h := (leftElement x κ x.symmetry).continuous.tendsto 0
    rw [map_zero] at h
    have hh := Filter.Tendsto.smul (show Filter.Tendsto cosineWeight
      (Filter.cocompact (openCube 1)) (nhds 0) from cosineWeight.zero_at_infty')
      (h.comp f.zero_at_infty')
    rwa [zero_smul] at hh

omit [IsTopologicalGroup G] in
theorem oddSigmaS_oddPhi (f : C₀(openCube 1, A.alg.carrier)) :
    oddSigmaS y * oddPhi y f = oddPhi y (sineField f) :=
  Subtype.ext (ContinuousLinearMap.ext fun w => squareValue_ext E fun s r => by
    change sineWeight s • (π (f s)).val (squareValue E w s r) =
      (π (sineWeight s • f s)).val (squareValue E w s r)
    rw [map_smul π]
    rfl)

omit [IsTopologicalGroup G] in
theorem oddXs_oddPhi {R : (M).adjointable} (hR : Lifts E π x κ x.symmetry R)
    (f : C₀(openCube 1, A.alg.carrier)) :
    oddXs y R * oddPhi y f = oddPhi y (cosineField x κ f) :=
  Subtype.ext (ContinuousLinearMap.ext fun w => squareValue_ext E fun s r => by
    change cosineWeight s • R.val ((π (f s)).val (squareValue E w s r)) =
      (π (cosineWeight s • leftElement x κ x.symmetry (f s))).val (squareValue E w s r)
    rw [hR.apply, map_smul π]
    rfl)

omit [IsTopologicalGroup G] in
theorem oddSigmaR_oddPhi (f : C₀(openCube 1, A.alg.carrier)) :
    oddSigmaR y * oddPhi y f = oddPhi y f * oddSigmaR y :=
  Subtype.ext (ContinuousLinearMap.ext fun w => squareValue_ext E fun s r => by
    change sineWeight r • (π (f s)).val (squareValue E w s r) =
      (π (f s)).val (sineWeight r • squareValue E w s r)
    rw [map_smul])

omit [IsTopologicalGroup G] in
theorem oddTr_commutator_mem (f : C₀(openCube 1, A.alg.carrier)) :
    (oddTr y * oddPhi y f - oddPhi y f * oddTr y).val ∈ (W).compactOperators := by
  have hπc : Continuous π := AddMonoidHomClass.continuous_of_bound π 1 fun b =>
    (NonUnitalStarAlgHom.norm_apply_le π b).trans_eq (one_mul _).symm
  let U : C₀(openCube 1, (M).adjointable) :=
    { toFun := fun s => y.symmetry * π (f s) - π (f s) * y.symmetry
      continuous_toFun := (continuous_const.mul (hπc.comp f.continuous)).sub
        ((hπc.comp f.continuous).mul continuous_const)
      zero_at_infty' := by
        have h := (hπc.tendsto 0).comp f.zero_at_infty'
        rw [map_zero] at h
        have hh := (h.const_mul y.symmetry).sub (h.mul_const y.symmetry)
        rwa [mul_zero, zero_mul, sub_zero] at hh }
  have hU (s : openCube 1) : (U s).val ∈ (M).compactOperators := by
    have h := (M).compactOperators.neg_mem (y.symmetry_commutator (f s))
    have e : (U s).val = -(π (f s) * y.symmetry - y.symmetry * π (f s)).val :=
      congrArg Subtype.val (neg_sub (π (f s) * y.symmetry) (y.symmetry * π (f s))).symm
    rw [e]
    exact h
  have e : oddTr y * oddPhi y f - oddPhi y f * oddTr y = biHom E (squareTensor E U cosineWeight) :=
    Subtype.ext (ContinuousLinearMap.ext fun w => squareValue_ext E fun s r => by
      change cosineWeight r • y.symmetry.val ((π (f s)).val (squareValue E w s r)) -
          (π (f s)).val (cosineWeight r • y.symmetry.val (squareValue E w s r)) =
        cosineWeight r • (y.symmetry.val ((π (f s)).val (squareValue E w s r)) -
          (π (f s)).val (y.symmetry.val (squareValue E w s r)))
      rw [map_smul, smul_sub])
  rw [e]
  exact biHom_squareTensor_mem E U cosineWeight hU

def oddOperator (R : y.target.module.hilbert.adjointable) (α β : (W).adjointable) :
    (Z).adjointable :=
  (cliffordSlots E).clifford
    ![(2⁻¹ : ℂ) • (α * oddXs y R + oddXs y R * α), α * oddSigmaS y,
      (2⁻¹ : ℂ) • (β * oddTr y + oddTr y * β), β * oddSigmaR y]

def oddLift (R : y.target.module.hilbert.adjointable) : (Z).adjointable :=
  (cliffordSlots E).clifford ![oddXs y R, oddSigmaS y, 0, 0]

end Bost.Asymptotic
