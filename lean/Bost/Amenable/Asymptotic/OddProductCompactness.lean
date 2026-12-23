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

local instance oddCoefficientAComp : Fact (IsCStar ℂ A.alg.carrier) := ⟨A.admissible.2.1⟩
local instance oddCoefficientBComp : Fact (IsCStar ℂ B.alg.carrier) := ⟨B.admissible.2.1⟩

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

theorem targetPr_operator (b : Fin 2) (η : Vy) :
    targetPr y b ((y').operator.val η) =
      (oddTr y).val (targetPr y b.rev η) +
        cliffordPhase b • (oddSigmaR y).val (targetPr y b.rev η) := by
  refine squareValue_ext E fun s r => ?_
  change sumProjection M b (cosineWeight r • (pairReal M y.symmetry).val (η s r) +
      sineWeight r • (pairImag M).val (η s r)) =
    cosineWeight r • y.symmetry.val (sumProjection M b.rev (η s r)) +
      cliffordPhase b • (sineWeight r • sumProjection M b.rev (η s r))
  rw [map_add, map_smul, map_smul]
  fin_cases b
  · change cosineWeight r • y.symmetry.val (η s r).2 + sineWeight r • (Complex.I • (η s r).2) =
      cosineWeight r • y.symmetry.val (η s r).2 + Complex.I • (sineWeight r • (η s r).2)
    rw [smul_comm (sineWeight r)]
  · change cosineWeight r • y.symmetry.val (η s r).1 + sineWeight r • (Complex.I • (-(η s r).1)) =
      cosineWeight r • y.symmetry.val (η s r).1 + (-Complex.I) • (sineWeight r • (η s r).1)
    rw [smul_neg, smul_neg, neg_smul, smul_comm (sineWeight r)]

theorem target_mem_mixedCompact (p : CliffordIndex) (b : Fin 2) {k : (W).V →L[ℂ] (W).V}
    (hk : k ∈ (W).compactOperators) :
    ((cliffordSlots E).ins p).comp (k.comp (targetPr y b)) ∈
      (y').E.hilbert.mixedCompactOperators (Z) := by
  refine slot_mem_mixedCompact (cliffordSlots E) p (N := (y').E.hilbert) (targetPr y b)
    (fun w => targetIns y b w) (fun w η => ?_) hk
  let η1 : Vy := η
  refine ZeroAtInftyContinuousMap.ext fun s => ZeroAtInftyContinuousMap.ext fun r => ?_
  change (sumModule M M).inner (sumInjection M b (squareValue E w s r)) (η1 s r) =
    (M).inner (squareValue E w s r) (sumProjection M b (η1 s r))
  rw [sum_inner_projections, Finset.sum_eq_single b]
  · rw [sumProjection_sumInjection, ite_eq_left rfl]
  · intro i _ hi
    rw [sumProjection_sumInjection, ite_eq_right hi, (M).inner_zero_left]
  · exact fun hb => absurd (Finset.mem_univ b) hb

omit [IsTopologicalGroup G] in
theorem oddProduct_compact_zero {R : (M).adjointable} (hR : Lifts E π x κ x.symmetry R)
    (α : (W).adjointable)
    (hα : ∀ f : C₀(openCube 1, A.alg.carrier), (α * oddPhi y f).val ∈ (W).compactOperators)
    (f : C₀(openCube 1, A.alg.carrier)) :
    (((2⁻¹ : ℂ) • (α * oddXs y R + oddXs y R * α)) * oddPhi y f).val ∈ (W).compactOperators := by
  have h : ((2⁻¹ : ℂ) • (α * oddXs y R + oddXs y R * α)) * oddPhi y f =
      (2⁻¹ : ℂ) • (α * oddPhi y (cosineField x κ f) + oddXs y R * (α * oddPhi y f)) := by
    rw [smul_mul_assoc, add_mul, mul_assoc, mul_assoc, ← oddXs_oddPhi x y κ hR]
  rw [h]
  exact (W).compactOperators.smul_mem _ ((W).compactOperators.add_mem (hα _)
    ((W).adjointable_mul_mem_compact (oddXs y R) (hα _)))

omit [IsTopologicalGroup G] in
theorem oddProduct_compact_one (α : (W).adjointable)
    (hα : ∀ f : C₀(openCube 1, A.alg.carrier), (α * oddPhi y f).val ∈ (W).compactOperators)
    (f : C₀(openCube 1, A.alg.carrier)) :
    (α * oddSigmaS y * oddPhi y f).val ∈ (W).compactOperators := by
  have h : α * oddSigmaS y * oddPhi y f = α * oddPhi y (sineField f) := by
    rw [mul_assoc, ← oddSigmaS_oddPhi]
  rw [h]
  exact hα _

omit [IsTopologicalGroup G] in
theorem oddProduct_compact_two (β : (W).adjointable)
    (hβ : ∀ f : C₀(openCube 1, A.alg.carrier),
      (β * oddPhi y f - oddPhi y f).val ∈ (W).compactOperators)
    (f : C₀(openCube 1, A.alg.carrier)) :
    (oddPhi y f * oddTr y - ((2⁻¹ : ℂ) • (β * oddTr y + oddTr y * β)) * oddPhi y f).val ∈
      (W).compactOperators := by
  have hl (T : (W).adjointable) {S : (W).adjointable} (hS : S.val ∈ (W).compactOperators) :
      (T * S).val ∈ (W).compactOperators := (W).adjointable_mul_mem_compact T hS
  have hr (T : (W).adjointable) {S : (W).adjointable} (hS : S.val ∈ (W).compactOperators) :
      (S * T).val ∈ (W).compactOperators := (W).mul_adjointable_mem_compact T hS
  have hadd {S T : (W).adjointable} (hS : S.val ∈ (W).compactOperators)
      (hT : T.val ∈ (W).compactOperators) : (S + T).val ∈ (W).compactOperators :=
    (W).compactOperators.add_mem hS hT
  have hC := oddTr_commutator_mem y f
  have hD := hβ f
  have h : oddPhi y f * oddTr y - ((2⁻¹ : ℂ) • (β * oddTr y + oddTr y * β)) * oddPhi y f =
      -((2⁻¹ : ℂ) • ((β * oddPhi y f - oddPhi y f) * oddTr y +
        β * (oddTr y * oddPhi y f - oddPhi y f * oddTr y) +
        (oddTr y * oddPhi y f - oddPhi y f * oddTr y) +
        oddTr y * (β * oddPhi y f - oddPhi y f))) := by
    generalize oddPhi y f = φ
    generalize oddTr y = T
    have e1 : (β * φ - φ) * T + β * (T * φ - φ * T) + (T * φ - φ * T) + T * (β * φ - φ) =
        (β * T + T * β) * φ - (2 : ℂ) • (φ * T) := by
      rw [two_smul]
      noncomm_ring
    rw [e1, smul_sub, smul_smul, inv_mul_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0), one_smul,
      smul_mul_assoc, neg_sub]
  rw [h]
  exact (W).compactOperators.neg_mem ((W).compactOperators.smul_mem _
    (hadd (hadd (hadd (hr _ hD) (hl _ hC)) hC) (hl _ hD)))

omit [IsTopologicalGroup G] in
theorem oddProduct_compact_three (β : (W).adjointable)
    (hβ : ∀ f : C₀(openCube 1, A.alg.carrier),
      (β * oddPhi y f - oddPhi y f).val ∈ (W).compactOperators)
    (f : C₀(openCube 1, A.alg.carrier)) :
    (oddPhi y f * oddSigmaR y - β * oddSigmaR y * oddPhi y f).val ∈ (W).compactOperators := by
  have h : oddPhi y f * oddSigmaR y - β * oddSigmaR y * oddPhi y f =
      -((β * oddPhi y f - oddPhi y f) * oddSigmaR y) := by
    rw [mul_assoc, oddSigmaR_oddPhi, ← mul_assoc, sub_mul, neg_sub]
  rw [h]
  exact (W).compactOperators.neg_mem ((W).mul_adjointable_mem_compact (oddSigmaR y) (hβ _))

end Bost.Asymptotic
