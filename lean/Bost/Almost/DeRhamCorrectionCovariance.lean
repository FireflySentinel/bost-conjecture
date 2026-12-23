module

public import Bost.Almost.DeRhamWedgeCovariance

@[expose] public section

noncomputable section
open Set Filter Topology MeasureTheory ContinuousLinearMap
open scoped ENNReal

namespace Bost.Lafforgue

section CompactAlgebra

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

theorem compact_difference_mul {A B C D : X →L[ℂ] X}
    (hA : IsCompactOperator (↑(A-B) : X → X)) (hC : IsCompactOperator (↑(C-D) : X → X)) :
    IsCompactOperator (↑(A*C-B*D) : X → X) := by
  have he : A*C-B*D = (A-B)*C+B*(C-D) := by noncomm_ring
  rw [he]
  exact (hA.comp_clm C).add (hC.clm_comp B)

theorem compact_difference_add {A B C D : X →L[ℂ] X}
    (hA : IsCompactOperator (↑(A-B) : X → X)) (hC : IsCompactOperator (↑(C-D) : X → X)) :
    IsCompactOperator (↑(A+C-(B+D)) : X → X) := by
  rw [show A+C-(B+D)=(A-B)+(C-D) by abel]
  exact hA.add hC

theorem compact_difference_sub {A B C D : X →L[ℂ] X}
    (hA : IsCompactOperator (↑(A-B) : X → X)) (hC : IsCompactOperator (↑(C-D) : X → X)) :
    IsCompactOperator (↑(A-C-(B-D)) : X → X) := by
  rw [show A-C-(B-D)=(A-B)-(C-D) by abel]
  exact hA.sub hC

theorem compact_difference_smul (c : ℂ) {A B : X →L[ℂ] X}
    (hA : IsCompactOperator (↑(A-B) : X → X)) : IsCompactOperator (↑(c • A-c • B) : X → X) := by
  rw [← smul_sub]
  exact hA.smul c

theorem compact_difference_inv (A B : (X →L[ℂ] X)ˣ)
    (h : IsCompactOperator (↑(A.val-B.val) : X → X)) :
    IsCompactOperator (↑(A⁻¹.val-B⁻¹.val) : X → X) := by
  have he : A⁻¹.val-B⁻¹.val = -(A⁻¹.val*(A.val-B.val)*B⁻¹.val) := by
    symm
    calc
      _ = -(A⁻¹.val*A.val*B⁻¹.val-A⁻¹.val*(B.val*B⁻¹.val)) := by noncomm_ring
      _ = _ := by rw [A.inv_mul,B.mul_inv,one_mul,mul_one,neg_sub]
  rw [he]
  exact ((h.clm_comp A⁻¹.val).comp_clm B⁻¹.val).neg

theorem compact_difference_self (A : X →L[ℂ] X) : IsCompactOperator (↑(A-A) : X → X) := by
  rw [sub_self]
  exact isCompactOperator_zero

theorem compact_difference_change (φ : (X →L[ℂ] X) →+* (X →L[ℂ] X)) (S : ℕ → X →L[ℂ] X)
    (hS : ∀ j, IsCompactOperator (↑(φ (S j)-S j) : X → X)) (n : ℕ) :
    IsCompactOperator (↑(φ (differentialChange S n)-differentialChange S n) : X → X) := by
  induction n with
  | zero => rw [differentialChange,map_one]; exact compact_difference_self 1
  | succ n ih =>
    rw [differentialChange,map_mul]
    exact compact_difference_mul (hS n) ih

theorem compact_difference_remainder (φ : (X →L[ℂ] X) →+* (X →L[ℂ] X))
    (S B : ℕ → X →L[ℂ] X) (hS : ∀ j, IsCompactOperator (↑(φ (S j)-S j) : X → X))
    (hB : ∀ j, IsCompactOperator (↑(φ (B j)-B j) : X → X)) (n : ℕ) :
    IsCompactOperator (↑(φ (differentialRemainder S B n)-differentialRemainder S B n) : X → X) := by
  induction n with
  | zero => rw [differentialRemainder,map_zero]; exact compact_difference_self 0
  | succ n ih =>
    rw [differentialRemainder,map_add,map_mul,map_mul]
    exact compact_difference_add (compact_difference_mul (hS n) ih)
      (compact_difference_mul (hB n) (compact_difference_change φ S hS n))


theorem conjugation_eq_of_mul {R : Type*} [Ring R] (L M A B : R) (h : L*A=B*L) (hi : L*M=1) :
    L*A*M=B := by rw [h,mul_assoc,hi,mul_one]

theorem compact_commute_cut_mul {L W K : X →L[ℂ] X} (h : W*L=L*W)
    (hc : IsCompactOperator (↑(L*K) : X → X)) : IsCompactOperator (↑(L*(W*K)) : X → X) := by
  rw [← mul_assoc,← h,mul_assoc]
  exact hc.clm_comp W

theorem conj_step_aux (φ : (X →L[ℂ] X) ≃ₐ[ℂ] (X →L[ℂ] X)) (W K δ U : X →L[ℂ] X) (a : ℂ)
    (hW : φ W=W+δ) (hK : φ K=K) (hU : U=1+(a • W)*K) :
    φ U=U+a • (δ*K) := by
  rw [hU,map_add,map_one,map_mul,map_smul,hW,hK,smul_add,add_mul,smul_mul_assoc]
  abel

theorem compact_conj_step_aux (φ : (X →L[ℂ] X) ≃ₐ[ℂ] (X →L[ℂ] X)) (U D : X →L[ℂ] X) (a : ℂ)
    (hU : φ U=U+a • D) (hD : IsCompactOperator (↑D : X → X)) : IsCompactOperator (↑(φ U-U) : X → X) := by
  rw [hU,add_sub_cancel_left]
  exact hD.smul a

theorem compact_difference_orderedUnits (φ : (X →L[ℂ] X) ≃ₐ[ℂ] (X →L[ℂ] X))
    (S : ℕ → (X →L[ℂ] X)ˣ) (hS : ∀ j, IsCompactOperator (↑(φ (S j).val-(S j).val) : X → X)) (n : ℕ) :
    IsCompactOperator (↑(φ (orderedStepUnits S n).val-(orderedStepUnits S n).val) : X → X) := by
  rw [orderedStepUnits_val]
  exact compact_difference_change φ.toRingHom (fun j => (S j).val) hS n

end CompactAlgebra

theorem correction_clmComplete {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X] :
    CompleteSpace (X →L[ℂ] X) := inferInstance

namespace Chart

set_option backward.isDefEq.respectTransparency false

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V] (C : Chart V Q)
    {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

local notation "Y" => C.wLp s p
local notation "w" => C.rhoWedgeOp s p
local notation "k" => C.KOp (s := s)

local instance : CompleteSpace (Y →L[ℂ] Y) := correction_clmComplete

def chartConjugation (g : Q) : (Y →L[ℂ] Y) ≃ₐ[ℂ] (Y →L[ℂ] Y) :=
  (C.chartActEquiv s p g).conjContinuousAlgEquiv.toAlgEquiv

theorem chartConjugation_eq (g : Q) (T : Y →L[ℂ] Y) : C.chartConjugation (s := s) (p := p) g T = C.chartAct s p g*T*C.chartAct s p g⁻¹ := rfl

theorem chartConjugation_of_intertwine (g : Q) (T U : Y →L[ℂ] Y)
    (h : C.chartAct s p g*T=U*C.chartAct s p g) : C.chartConjugation (s := s) (p := p) g T=U := by
  have hi : C.chartAct s p g*C.chartAct s p g⁻¹=1 :=
    ContinuousLinearMap.ext (fun x => (C.chartActEquiv s p g).apply_symm_apply x)
  exact (C.chartConjugation_eq (s := s) (p := p) g T).trans (conjugation_eq_of_mul _ _ _ _ h hi)

theorem chartConjugation_W (g : Q) : C.chartConjugation (s := s) (p := p) g w=w+C.deltaWedgeOp (s := s) (p := p) g :=
  C.chartConjugation_of_intertwine (s := s) (p := p) g _ _ (C.chartAct_W_conj (s := s) (p := p) g)

theorem chartConjugation_K (hp : p ≠ ∞) (g : Q) : C.chartConjugation (s := s) (p := p) g (k hp)=k hp :=
  C.chartConjugation_of_intertwine (s := s) (p := p) g _ _ (C.chartAct_K_comm (s := s) (p := p) hp g)

theorem chartConjugation_E (hp : p ≠ ∞) (g : Q) : C.chartConjugation (s := s) (p := p) g (C.EOp (s := s) hp)=C.EOp hp :=
  C.chartConjugation_of_intertwine (s := s) (p := p) g _ _ (C.chartAct_E_comm (s := s) (p := p) hp g)

theorem rhoWedge_comm_restrict (R : ℝ) : w*C.restrictWOp (s := s) (p := p) R=C.restrictWOp (s := s) (p := p) R*w :=
  C.pointFieldOp_comm_restrict (s := s) (p := p) _ _ _ _ R

theorem deltaWedge_WK_compact (hp₁ : 1 < p) (hp : p ≠ ∞) (g : Q) :
    IsCompactOperator (↑(C.deltaWedgeOp (s := s) (p := p) g*(w*k hp)) : Y → Y) := by
  apply C.pointField_compact_local_left (s := s) (p := p) (w*k hp) _ _ (C.wedgeField_continuous (C.continuous_fderiv_weightDelta g)) _ _ (C.deltaWedgeField_far g)
  intro R
  change IsCompactOperator (↑(C.restrictWOp (s := s) (p := p) R*(w*k hp)) : Y → Y)
  exact compact_commute_cut_mul (C.rhoWedge_comm_restrict (s := s) (p := p) R)
    (C.KOp_local_compact_all (s := s) (p := p) hp₁ hp R)

theorem chartConjugation_correctionStep (hp : p ≠ ∞) (g : Q) (a : ℝ)
    (hA : ‖((a:ℂ) • w)*k hp‖ < 1) :
    C.chartConjugation (s := s) (p := p) g ((C.deRhamCorrectionAmbientStep (t := s) (p := p) hp a hA).val) =
      (C.deRhamCorrectionAmbientStep (t := s) (p := p) hp a hA).val + (a:ℂ) • (C.deltaWedgeOp (s := s) (p := p) g*k hp) := by
  exact conj_step_aux (C.chartConjugation (s := s) (p := p) g) w (k hp) (C.deltaWedgeOp (s := s) (p := p) g)
    (C.deRhamCorrectionAmbientStep (t := s) (p := p) hp a hA).val (a:ℂ)
    (C.chartConjugation_W (s := s) (p := p) g) (C.chartConjugation_K (s := s) (p := p) hp g)
    (differentialStepUnit_val _ _ hA)

theorem correctionStep_groupCompact (hp₁ : 1 < p) (hp : p ≠ ∞) (g : Q) (a : ℝ)
    (hA : ‖((a:ℂ) • w)*k hp‖ < 1) :
    IsCompactOperator (↑(C.chartConjugation (s := s) (p := p) g (C.deRhamCorrectionAmbientStep (t := s) (p := p) hp a hA).val-
      (C.deRhamCorrectionAmbientStep (t := s) (p := p) hp a hA).val) : Y → Y) := by
  exact compact_conj_step_aux (C.chartConjugation (s := s) (p := p) g) _
    (C.deltaWedgeOp (s := s) (p := p) g*k hp) (a:ℂ)
    (C.chartConjugation_correctionStep (s := s) (p := p) hp g a hA)
    (C.deltaWedge_K_compact (s := s) (p := p) hp₁ hp g)

theorem deRhamCorrectionAmbient_groupCompact (hp₁ : 1 < p) (hp : p ≠ ∞) (g : Q) (a : ℝ) (n : ℕ)
    (hA : ‖(((a/n:ℝ):ℂ) • w)*k hp‖ < 1) :
    IsCompactOperator (↑(C.chartConjugation (s := s) (p := p) g (C.deRhamCorrectionAmbient (t := s) (p := p) hp a n hA).val-
      (C.deRhamCorrectionAmbient (t := s) (p := p) hp a n hA).val) : Y → Y) :=
  compact_difference_orderedUnits (C.chartConjugation (s := s) (p := p) g)
    (fun _ => C.deRhamCorrectionAmbientStep (t := s) (p := p) hp (a/n) hA)
    (fun _ => C.correctionStep_groupCompact (s := s) (p := p) hp₁ hp g (a/n) hA) n

theorem deRhamCorrectionAmbient_inv_groupCompact (hp₁ : 1 < p) (hp : p ≠ ∞) (g : Q) (a : ℝ) (n : ℕ)
    (hA : ‖(((a/n:ℝ):ℂ) • w)*k hp‖ < 1) :
    IsCompactOperator (↑(C.chartConjugation (s := s) (p := p) g (C.deRhamCorrectionAmbient (t := s) (p := p) hp a n hA)⁻¹.val-
      (C.deRhamCorrectionAmbient (t := s) (p := p) hp a n hA)⁻¹.val) : Y → Y) :=
  compact_difference_inv (Units.map (C.chartConjugation (s := s) (p := p) g).toMonoidHom (C.deRhamCorrectionAmbient (t := s) (p := p) hp a n hA))
    (C.deRhamCorrectionAmbient (t := s) (p := p) hp a n hA) (C.deRhamCorrectionAmbient_groupCompact (s := s) (p := p) hp₁ hp g a n hA)

end Chart

end Bost.Lafforgue
