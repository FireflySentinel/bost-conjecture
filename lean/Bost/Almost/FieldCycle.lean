module

public import Bost.Almost.FieldCovariance

@[expose] public section

noncomputable section
open Set Filter Topology ContinuousLinearMap
open scoped unitInterval
open Bost.Analytic Bost.Analytic.BanachPair Bost.LocallyCompact

namespace Bost.Lafforgue.FieldPair

variable {Z : Type} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
  {G : Type*} [Group G] [TopologicalSpace G] {L : ContinuousLength G}
  (P : FieldPair.{0,0,0} Z) (A : P.ActionData L)

local notation "α" => (IsometricAction.trivial : IsometricAction ℂ G ℂ)
local notation "β" => sectionAction (J := Z) α
local notation "Cov" => A.sectionCovariance P
local notation "W" => A.fiberCovariance P

omit [T2Space Z] in
theorem section_dense_left : Dense ((leftSpan P.toBanachPair Set.univ : Submodule ℂ (P.toBanachPair).Left) : Set (P.toBanachPair).Left) := by
  intro x
  apply subset_closure
  apply Submodule.subset_span
  refine ⟨1,mem_univ _,x,?_⟩
  apply Subtype.ext
  apply lp.ext
  funext z
  change (1 : C(Z,ℂ)) z • x.val z = x.val z
  exact one_smul ℂ _

omit [T2Space Z] in
theorem section_dense_right : Dense ((rightSpan P.toBanachPair Set.univ : Submodule ℂ (P.toBanachPair).Right) : Set (P.toBanachPair).Right) := by
  intro x
  apply subset_closure
  apply Submodule.subset_span
  refine ⟨1,mem_univ _,x,?_⟩
  apply Subtype.ext
  apply lp.ext
  funext z
  change (1 : C(Z,ℂ)) z • x.val z = x.val z
  exact one_smul ℂ _

variable (Γ T : (P.toBanachPair).Operator) (γ τ : ∀ z, (P.fiberPair z).Operator)
  (hΓ : P.Evaluates Γ γ) (hT : P.Evaluates T τ)

omit [T2Space Z] in
theorem evaluates_compact {S : (P.toBanachPair).Operator} {s : ∀ z, (P.fiberPair z).Operator} (hS : P.Evaluates S s)
    (h : ∀ ε > 0, ∃ (n : ℕ) (x : Fin n → P.R.sections) (y : Fin n → P.L.sections),
      ∀ z, ‖s z-∑ i, (P.fiberPair z).rankOne ((x i).val z) ((y i).val z)‖ ≤ ε) : S ∈ (P.toBanachPair).compactOperators := by
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨n,x,y,hxy⟩ := h (ε/2) (half_pos hε)
  let U : (P.toBanachPair).Operator := ∑ i, (P.toBanachPair).rankOne (x i) (y i)
  have hU : P.Evaluates U (fun z => ∑ i, (P.fiberPair z).rankOne ((x i).val z) ((y i).val z)) :=
    Evaluates.sum Finset.univ fun i _ => Evaluates.rankOne (x i) (y i)
  refine ⟨U,Submodule.sum_mem _ (fun i _ => Submodule.subset_span ⟨(x i,y i),rfl⟩),?_⟩
  rw [dist_eq_norm]
  exact ((hS.sub hU).norm_le (half_pos hε).le hxy).trans_lt (half_lt_self hε)

variable (hΓm : ∀ z, (P.fiberPair z).IsModuleOperator (γ z)) (hTm : ∀ z, (P.fiberPair z).IsModuleOperator (τ z))
  (hΓsq : ∀ z, composeOperator (γ z) (γ z) = operatorId (P.fiberPair z))
  (hΓtr : ∀ g z, (A.fiberGroup P z).translate g (γ z) = γ z)
  (hodd : ∀ z, composeOperator (γ z) (τ z) = -composeOperator (τ z) (γ z))
  (hK : ∀ g, (A.sectionGroup P).translate g T-T ∈ (P.toBanachPair).compactOperators)
  (hC : Continuous fun g => (A.sectionGroup P).translate g T-T)
  (hsq : composeOperator T T-operatorId P.toBanachPair ∈ (P.toBanachPair).compactOperators)

def sectionCycle : BanachCycle.{0} α β L where
  E := P.toBanachPair
  cov := A.sectionCovariance P
  dense_left := P.section_dense_left
  dense_right := P.section_dense_right
  grading := Γ
  grading_module := hΓ.moduleOperator hΓm
  grading_sq := (hΓ.comp hΓ).eq Evaluates.id hΓsq
  grading_source a := by
    rw [scalarSourceCov_source,compose_smul_right,compose_smul_left,compose_id_right,compose_id_left]
  grading_translate g := (hΓ.translate A g).eq hΓ (hΓtr g)
  op := T
  op_module := hT.moduleOperator hTm
  op_odd := (hΓ.comp hT).eq (hT.comp hΓ).neg hodd
  defects := scalarSourceCov_defects β P.toBanachPair (A.sectionGroup P) T hK hC
  square a := by
    rw [scalarSourceCov_source,compose_smul_right,compose_id_right]
    exact (P.toBanachPair).compactOperators.smul_mem a hsq

end Bost.Lafforgue.FieldPair

namespace Bost.Lafforgue.BanachField

variable (F : BanachField I)

theorem fieldEval_left_ker (P : FieldPair I) (z : I) (x : P.L.sections)
    (hx : P.L.evalSec z x = 0) : x ∈ (leftSpan P.toBanachPair {b | b z = 0}).topologicalClosure := by
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨f,hf,hfx⟩ := P.L.fieldEval_cutoff z x hx (half_pos hε)
  exact ⟨P.L.secMul f x,Submodule.subset_span ⟨f,hf,x,rfl⟩,
    (show dist x (P.L.secMul f x) ≤ ε/2 by rwa [dist_eq_norm]).trans_lt (half_lt_self hε)⟩

theorem fieldEval_right_ker (P : FieldPair I) (z : I) (x : P.R.sections)
    (hx : P.R.evalSec z x = 0) : x ∈ (rightSpan P.toBanachPair {b | b z = 0}).topologicalClosure := by
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨f,hf,hfx⟩ := P.R.fieldEval_cutoff z x hx (half_pos hε)
  exact ⟨P.R.secMul f x,Submodule.subset_span ⟨f,hf,x,rfl⟩,
    (show dist x (P.R.secMul f x) ≤ ε/2 by rwa [dist_eq_norm]).trans_lt (half_lt_self hε)⟩

end Bost.Lafforgue.BanachField

namespace Bost.Lafforgue.FieldPair

variable {G : Type*} [Group G] [TopologicalSpace G] {L : ContinuousLength G}
  (P : FieldPair.{0,0,0} I) (A : P.ActionData L)
local notation "α" => (IsometricAction.trivial : IsometricAction ℂ G ℂ)
local notation "β" => sectionAction (J := I) α

variable (Γ T : P.toBanachPair.Operator) (γ τ : ∀ z, (P.fiberPair z).Operator)
  (hΓ : P.Evaluates Γ γ) (hT : P.Evaluates T τ)
  (hΓm : ∀ z, (P.fiberPair z).IsModuleOperator (γ z)) (hTm : ∀ z, (P.fiberPair z).IsModuleOperator (τ z))
  (hΓsq : ∀ z, composeOperator (γ z) (γ z) = operatorId (P.fiberPair z))
  (hΓtr : ∀ g z, (A.fiberGroup P z).translate g (γ z) = γ z)
  (hodd : ∀ z, composeOperator (γ z) (τ z) = -composeOperator (τ z) (γ z))
  (hK : ∀ g, (A.sectionGroup P).translate g T-T ∈ P.toBanachPair.compactOperators)
  (hC : Continuous fun g => (A.sectionGroup P).translate g T-T)
  (hsq : composeOperator T T-operatorId P.toBanachPair ∈ P.toBanachPair.compactOperators)

local notation "Zc" => P.sectionCycle A Γ T γ τ hΓ hT hΓm hTm hΓsq hΓtr hodd hK hC hsq

variable (hL : ∀ z, DenseRange (P.L.emb z)) (hR : ∀ z, DenseRange (P.R.emb z))
  (hKf : ∀ z g, (A.fiberGroup P z).translate g (τ z)-τ z ∈ (P.fiberPair z).compactOperators)
  (hCf : ∀ z, Continuous fun g => (A.fiberGroup P z).translate g (τ z)-τ z)
  (hsqf : ∀ z, composeOperator (τ z) (τ z)-operatorId (P.fiberPair z) ∈ (P.fiberPair z).compactOperators)

def fiberCycle (z : I) : BanachCycle.{0} α α L where
  E := P.fiberPair z
  cov := A.fiberCovariance P z
  dense_left := scalar_dense_left _ (fun _ _ => rfl)
  dense_right := scalar_dense_right _ (fun _ _ => rfl)
  grading := γ z
  grading_module := hΓm z
  grading_sq := hΓsq z
  grading_source a := by
    rw [scalarSourceCov_source,compose_smul_right,compose_smul_left,compose_id_right,compose_id_left]
  grading_translate g := hΓtr g z
  op := τ z
  op_module := hTm z
  op_odd := hodd z
  defects := scalarSourceCov_defects α _ (A.fiberGroup P z) _ (hKf z) (hCf z)
  square a := by
    rw [scalarSourceCov_source,compose_smul_right,compose_id_right]
    exact (P.fiberPair z).compactOperators.smul_mem a (hsqf z)

local notation "Xc" => P.fiberCycle A γ τ hΓm hTm hΓsq hΓtr hodd hKf hCf hsqf

def fieldEvaluation (t : I) : (Zc).Evaluation t ((Xc) t) where
  left := P.L.evalSec t
  right := P.R.evalSec t
  left_surjective := P.L.fieldEval_surjective hL t
  right_surjective := P.R.fieldEval_surjective hR t
  left_ker := BanachField.fieldEval_left_ker P t
  right_ker := BanachField.fieldEval_right_ker P t
  left_coeff _ _ := rfl
  right_coeff _ _ := rfl
  pairing _ _ := rfl
  left_group _ _ := rfl
  right_group _ _ := rfl
  left_source := map_smul (P.L.evalSec t)
  right_source := map_smul (P.R.evalSec t)
  left_grading y := hΓ.left y t
  right_grading x := hΓ.right x t
  left_op y := hT.left y t
  right_op x := hT.right x t

def fieldHomotopy : BanachHomotopy ((Xc) 0) ((Xc) 1) where
  path := Zc
  start := P.fieldEvaluation A Γ T γ τ hΓ hT hΓm hTm hΓsq hΓtr hodd hK hC hsq hL hR hKf hCf hsqf 0
  finish := P.fieldEvaluation A Γ T γ τ hΓ hT hΓm hTm hΓsq hΓtr hodd hK hC hsq hL hR hKf hCf hsqf 1

end Bost.Lafforgue.FieldPair
