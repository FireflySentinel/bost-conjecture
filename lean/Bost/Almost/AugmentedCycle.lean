module

public import Bost.Almost.GraphJointCompact
public import Bost.Almost.GraphGradeOperator
public import Bost.Lafforgue.Homotopy.Perturb

@[expose] public section

noncomputable section
open scoped ENNReal
open Bost.Analytic Bost.Analytic.BanachPair Bost.LocallyCompact
open ContinuousLinearMap

namespace Bost.Lafforgue.Chart

set_option backward.isDefEq.respectTransparency false

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [MulAction Q V] (C : Chart V Q)
  {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
  (hz : C.regionA s 0 p) (hq : q ≠ ∞)

local notation "𝓔" => C.augmentedPair (q := q) hz
local notation "U" => C.augmentedCovariance hz hq
local notation "D" => C.augmentedPairD (q := q) hz
local notation "J" => C.augmentedPairJ (q := q) hz
local notation "F" => C.augmentedOperator (q := q) hz
local notation "Γ" => C.augmentedGrade (q := q) hz

local notation "hr" => C.region_of_regionA_zero hz

omit [IsTopologicalGroup Q] in
theorem augmentedD_invariant (g : Q) : (U).group.translate g D = D := by
  apply Prod.ext <;> apply ContinuousLinearMap.ext
  · intro (y : C.EhatLA s 0 p q)
    apply Subtype.ext
    change (C.hatFormAct (-s) q g (C.hatFormAct (-s) q g⁻¹ y.val.2), C.hatFormAct (-s) q g 0) = (y.val.2,0)
    rw [map_zero]
    exact Prod.ext (act_act_inv (C.hatWeightedAction (-s) q hq) g y.val.2) rfl
  · intro (x : C.EhatA s 0 p)
    apply Subtype.ext
    change (C.hatFormAct s p g (C.hatFormAct s p g⁻¹ x.val.2), C.hatFormAct s p g 0) = (x.val.2,0)
    rw [map_zero]
    exact Prod.ext (act_act_inv (C.hatWeightedAction s p hr.2.1) g x.val.2) rfl

theorem conjugateGrade_pair {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (A B G : X →L[ℂ] X) (hA : ∀ x, A (B x) = x) (hG : ∀ x, A (G x) = G (A x))
    (x : X × X) : (A (G (B x.1)), A (-G (B x.2))) = (G x.1,-G x.2) := by
  exact Prod.ext ((hG _).trans (congrArg G (hA _)))
    ((map_neg A _).trans (congrArg Neg.neg ((hG _).trans (congrArg G (hA _)))))

omit [IsTopologicalGroup Q] in
theorem augmentedGrade_invariant (g : Q) : (U).group.translate g Γ = Γ := by
  apply Prod.ext <;> apply ContinuousLinearMap.ext
  · intro (y : C.EhatLA s 0 p q)
    apply Subtype.ext
    exact conjugateGrade_pair (C.hatFormAct (-s) q g) (C.hatFormAct (-s) q g⁻¹) (C.hatGrading (-s) q)
      (act_act_inv (C.hatWeightedAction (-s) q hq) g) (C.hatGrading_act g) y.val
  · intro (x : C.EhatA s 0 p)
    apply Subtype.ext
    exact conjugateGrade_pair (C.hatFormAct s p g) (C.hatFormAct s p g⁻¹) (C.hatGrading s p)
      (act_act_inv (C.hatWeightedAction s p hr.2.1) g) (C.hatGrading_act g) x.val

omit [IsTopologicalGroup Q] in
theorem augmentedF_formula : F = D + composeOperator (composeOperator J D) J := by
  apply Prod.ext
  · let d : C.EhatLA s 0 p q →L[ℂ] C.EhatLA s 0 p q := C.augmentedLeftDifferential hz
    let j : C.EhatLA s 0 p q →L[ℂ] C.EhatLA s 0 p q := C.augmentedLeftContraction hz
    change d+j*d*j = d+j*(d*j)
    exact congrArg (d+·) (mul_assoc j d j)
  · rfl

omit [IsTopologicalGroup Q] in
theorem augmentedF_square : composeOperator F F = operatorId 𝓔 := by
  apply Prod.ext
  · change C.augmentedLeftFredholm hz * C.augmentedLeftFredholm hz = (1 : C.EhatLA s 0 p q →L[ℂ] C.EhatLA s 0 p q)
    exact graphFredholm_square (C.EhatLA s 0 p q) (C.JAtop s 0 p q) (C.mem_EhatLA_d hz) (C.JAtop_mem_EhatLA hz)
  · change C.augmentedRightFredholm hz * C.augmentedRightFredholm hz = (1 : C.EhatA s 0 p →L[ℂ] C.EhatA s 0 p)
    exact graphFredholm_square (C.EhatA s 0 p) (C.JAop s 0 p) (C.mem_EhatA_d hz) (C.JAop_mem_EhatA hz)

omit [IsTopologicalGroup Q] in
theorem augmentedGrade_square : composeOperator Γ Γ = operatorId 𝓔 := by
  apply Prod.ext
  · exact graphGrading_square (C.EhatLA s 0 p q) (C.hatGrading (-s) q) (C.hatGrading_EhatLA hr) (C.hatGrading_square (s := -s) (p := q))
  · exact graphGrading_square (C.EhatA s 0 p) (C.hatGrading s p) (C.augmentedRightGrade_mem hz) (C.hatGrading_square (s := s) (p := p))

omit [IsTopologicalGroup Q] in
theorem augmentedF_odd : composeOperator Γ F = -composeOperator F Γ := by
  apply Prod.ext
  · have h := graphGrading_F (C.EhatLA s 0 p q) (C.hatGrading (-s) q) (C.hatGrading_EhatLA hr)
      (C.mem_EhatLA_d hz) (C.JAtop s 0 p q) (C.JAtop_mem_EhatLA hz) (C.JAtop_zero_grade hz)
    change C.augmentedLeftFredholm hz * C.augmentedLeftGrade hz = -(C.augmentedLeftGrade hz * C.augmentedLeftFredholm hz)
    exact (neg_neg _).symm.trans (congrArg Neg.neg h).symm
  · exact graphGrading_F (C.EhatA s 0 p) (C.hatGrading s p) (C.augmentedRightGrade_mem hz) (C.mem_EhatA_d hz) (C.JAop s 0 p)
      (C.JAop_mem_EhatA hz) (C.JAop_zero_grade hz)

theorem augmentedF_defects : (U).HasCompactDefects F := by
  rw [C.augmentedF_formula hz]
  have hd : (U).HasCompactDefects D := scalarDefects 𝓔 (fun _ _ => rfl) (fun _ _ => rfl) _ _ _ D
    (fun g => by change (U).group.translate g D-D ∈ (𝓔).compactOperators; rw [C.augmentedD_invariant hz hq,sub_self]; exact (𝓔).compactOperators.zero_mem)
    (continuous_const.congr fun g => by change (0 : (𝓔).Operator) = (U).group.translate g D-D; rw [C.augmentedD_invariant hz hq,sub_self])
  have hj : (U).HasCompactDefects J := scalarDefects 𝓔 (fun _ _ => rfl) (fun _ _ => rfl) _ _ _ J
    (C.augmentedJDefect_compact hz hq) (C.augmentedJDefect_continuous hz hq)
  have hDm := C.augmentedPairD_module (q := q) hz
  have hJm := C.augmentedPairJ_module (q := q) hz
  exact defects_add U hd (defects_compose U (compose_isModuleOperator hJm hDm) hJm
    (defects_compose U hJm hDm hj hd) hj)

def augmentedGraphCycle : BanachCycle (IsometricAction.trivial : IsometricAction ℂ Q ℂ)
    (IsometricAction.trivial : IsometricAction ℂ Q ℂ) (C.graphLength (s := s)) where
  E := 𝓔
  cov := U
  dense_left := scalar_dense_left 𝓔 (fun _ _ => rfl)
  dense_right := scalar_dense_right 𝓔 (fun _ _ => rfl)
  grading := Γ
  grading_module := C.augmentedGrade_module hz
  grading_sq := C.augmentedGrade_square hz
  grading_source a := by
    change composeOperator Γ (a • operatorId 𝓔) = composeOperator (a • operatorId 𝓔) Γ
    rw [compose_smul_left,compose_smul_right,compose_id_left,compose_id_right]
  grading_translate := C.augmentedGrade_invariant hz hq
  op := F
  op_module := C.augmentedOperator_module hz
  op_odd := C.augmentedF_odd hz
  defects := C.augmentedF_defects hz hq
  square a := by rw [C.augmentedF_square hz,sub_self,compose_zero_left]; exact (𝓔).compactOperators.zero_mem

end Bost.Lafforgue.Chart
