module

public import Bost.Amenable.Asymptotic.OddProductOperators
public import Bost.Amenable.Asymptotic.OddProductSymmetries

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

local instance oddCoefficientAValue : Fact (IsCStar ℂ A.alg.carrier) := ⟨A.admissible.2.1⟩
local instance oddCoefficientBValue : Fact (IsCStar ℂ B.alg.carrier) := ⟨B.admissible.2.1⟩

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

def oddDifference (R : (M).adjointable) (α β : (W).adjointable) (e : Vx) (q : CliffordIndex) :
    Vy →L[ℂ] (W).V :=
  (oddPhi y (kappaPr x κ q.1 e) * oddTr y - ((2⁻¹ : ℂ) • (β * oddTr y + oddTr y * β)) *
      oddPhi y (kappaPr x κ q.1 e)).val.comp (targetPr y q.2.rev) +
    cliffordPhase q.2 • (oddPhi y (kappaPr x κ q.1 e) * oddSigmaR y -
      β * oddSigmaR y * oddPhi y (kappaPr x κ q.1 e)).val.comp (targetPr y q.2.rev) -
    cliffordSign q.1.rev •
      ((((2⁻¹ : ℂ) • (α * oddXs y R + oddXs y R * α)) *
          oddPhi y (kappaPr x κ q.1.rev e)).val.comp (targetPr y q.2) +
        cliffordPhase q.1 •
          (α * oddSigmaS y * oddPhi y (kappaPr x κ q.1.rev e)).val.comp (targetPr y q.2))

theorem oddConnection_value (R : (M).adjointable) (α β : (W).adjointable) (e e1 : Vx)
    (he : ∀ a, kappaPr x κ a e1 = cliffordSign a • kappaPr x κ a e) (η η1 : Vy)
    (hη : ∀ b, targetPr y b η1 = (oddTr y).val (targetPr y b.rev η) +
      cliffordPhase b • (oddSigmaR y).val (targetPr y b.rev η)) :
    oddProductMap x y κ e η1 - (oddOperator y R α β).val (oddProductMap x y κ e1 η) =
      ∑ p, ∑ q, oddUnitary p q • (cliffordSlots E).ins p (oddDifference x y κ R α β e q η) := by
  refine (cliffordSlots E).ext fun p => ?_
  change cliffordComp E p (oddProductMap x y κ e η1 -
      (oddOperator y R α β).val (oddProductMap x y κ e1 η)) =
    (cliffordSlots E).comp p (∑ p', ∑ q, oddUnitary p' q • (cliffordSlots E).ins p'
      (oddDifference x y κ R α β e q η))
  rw [comp_sum_ins, map_sub, comp_oddProductMap, oddOperator, comp_clifford_oddProductMap,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [← smul_sub]
  refine congrArg (oddUnitary p q • ·) ?_
  obtain ⟨a, b⟩ := q
  let X : Fin 4 → (W).adjointable :=
    ![(2⁻¹ : ℂ) • (α * oddXs y R + oddXs y R * α), α * oddSigmaS y,
      (2⁻¹ : ℂ) • (β * oddTr y + oddTr y * β), β * oddSigmaR y]
  let φ := fun a : Fin 2 => oddPhi y (kappaPr x κ a e)
  have hg (q' : CliffordIndex) : oddProductTerm x y κ e1 η q' =
      cliffordSign q'.1 • (φ q'.1).val (targetPr y q'.2 η) := by
    rw [oddProductTerm, he, oddPhi_smul]
  have hs (c : Fin 2) : cliffordSign c * cliffordSign c = 1 := by
    fin_cases c <;> simp [cliffordSign]
  have ht : oddProductTerm x y κ e η1 (a, b) =
      (φ a).val ((oddTr y).val (targetPr y b.rev η)) +
        cliffordPhase b • (φ a).val ((oddSigmaR y).val (targetPr y b.rev η)) := by
    rw [oddProductTerm, hη, map_add, map_smul]
  have hsum : (∑ k, ∑ q', oddSource k (a, b) q' • (X k).val (oddProductTerm x y κ e1 η q')) =
      cliffordSign a.rev • (X 0 * φ a.rev).val (targetPr y b η) +
        cliffordPhase a • (cliffordSign a.rev • (X 1 * φ a.rev).val (targetPr y b η)) +
        cliffordSign a • (cliffordSign a • (X 2 * φ a).val (targetPr y b.rev η)) +
        (cliffordSign a * cliffordPhase b) •
          (cliffordSign a • (X 3 * φ a).val (targetPr y b.rev η)) := by
    simp only [hg, map_smul]
    rw [Fin.sum_univ_four, source_sum_zero, source_sum_one, source_sum_two, source_sum_three]
    rfl
  change oddProductTerm x y κ e η1 (a, b) -
    (∑ k, ∑ q', oddSource k (a, b) q' • (X k).val (oddProductTerm x y κ e1 η q')) = _
  rw [hsum]
  exact odd_slot_identity _ _ _ _ _ _ _ _ _ _ _ (hs a) ht

end Bost.Asymptotic
