module

public import Bost.KK.External.GradedTensorModule
public import Bost.Analytic.GradedExteriorCycle

@[expose] public noncomputable section

open Bost.Analytic OAI.WeakPureInfiniteness ContinuousLinearMap TopologicalSpace

namespace Bost.KK.External.TensorModel

universe u v

section Generic

variable {A N : Type u} {H : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra N]
  [NormedAddCommGroup H] [NormedSpace ℂ H]

theorem tensorGrade_rep_of_elementary
    (R : MinimalTensor A N →L[ℂ] (H →L[ℂ] H)) (q : MinimalTensor A N →L[ℂ] MinimalTensor A N)
    (J : H →L[ℂ] H)
    (h : ∀ b n, J * R (minimalElementary b n) = R (q (minimalElementary b n)) * J)
    (a : MinimalTensor A N) : J * R a = R (q a) * J := by
  let F : MinimalTensor A N →L[ℂ] (H →L[ℂ] H) :=
    (ContinuousLinearMap.mul ℂ (H →L[ℂ] H) J).comp R -
      ((ContinuousLinearMap.mul ℂ (H →L[ℂ] H)).flip J).comp (R.comp q)
  have hclosed : IsClosed ((⊥ : Submodule ℂ (H →L[ℂ] H)) : Set (H →L[ℂ] H)) := by
    simpa only [Submodule.bot_coe] using (isClosed_singleton : IsClosed ({0} : Set (H →L[ℂ] H)))
  have he (b : A) (n : N) : F (minimalElementary b n) ∈ (⊥ : Submodule ℂ (H →L[ℂ] H)) := by
    change J * R (minimalElementary b n) - R (q (minimalElementary b n)) * J = 0
    exact sub_eq_zero.mpr (h b n)
  have h' := ContinuousKasparovCycle.tensorLinear_mem_of_elementary F _ hclosed he a
  exact sub_eq_zero.mp h'

end Generic

variable {G : Type v} [Group G] [TopologicalSpace G] {A B N L₀ : Type u}
  [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra N] [NonUnitalCStarAlgebra L₀]
  [SeparableSpace B] [SeparableSpace N] {α : IsometricAction ℂ G A} [α.PreservesStar]
  {β : IsometricAction ℂ G B} [β.PreservesStar]
  (c : ContinuousKasparovCycle.{v,0,u,u,u} α β)
  {e : ModuleEmbedding (N := N) (L₀ := L₀) c.E.hilbert} (o : OperatorEmbedding e)
  (ν : IsometricAction ℂ G N) [ν.PreservesStar] [ν.StronglyContinuous]
  {δ : IsometricAction ℂ G L₀} [δ.PreservesStar] (eqv : EquivariantEmbedding e δ)
  (κ : CoefficientGrading ν)

local notation "W" => vectors e

omit [SeparableSpace B] [SeparableSpace N] [α.PreservesStar] [β.PreservesStar]
    [ν.PreservesStar] [ν.StronglyContinuous] in
theorem gradeVector_exteriorRep (a : MinimalTensor A N) (x : W) :
    gradeVector κ e (exteriorRep c o a x) =
      exteriorRep c o (minimalTensorGrade κ A a) (gradeVector κ e x) := by
  let R : MinimalTensor A N →L[ℂ] (W →L[ℂ] W) := exteriorRepCLM c o
  let J : W →L[ℂ] W := (gradeVector κ e).toContinuousLinearMap
  let q : MinimalTensor A N →L[ℂ] MinimalTensor A N :=
    (minimalTensorGrade κ A : MinimalTensor A N →ₗ[ℂ] MinimalTensor A N).mkContinuous 1
      (fun a => (NonUnitalStarAlgHom.norm_apply_le (minimalTensorGrade κ A) a).trans (by simp))
  have he : ∀ b n, J * R (minimalElementary b n) = R (q (minimalElementary b n)) * J := by
    intro b n
    apply ext_tmul e
    intro v m
    change gradeVector κ e (exteriorRep c o (minimalElementary b n) (tmul e v m)) =
      exteriorRep c o (minimalTensorGrade κ A (minimalElementary b n)) (gradeVector κ e (tmul e v m))
    rw [exteriorRep_tmul,minimalTensorGrade_elementary,gradeVector_tmul,gradeVector_tmul,exteriorRep_tmul,map_mul]
  have h := tensorGrade_rep_of_elementary R q J he a
  exact DFunLike.congr_fun h x

def exteriorGradingTransport : GradingTransport (exterior c o ν eqv)
    (minimalCoefficientGrading κ α) (minimalCoefficientGrading κ β) where
  J := gradeVector κ e
  square := gradeVector_square κ e
  right := gradeVector_right κ e
  inner := gradeVector_inner κ e
  equivariant g x := Subtype.ext (minimalTensorGrade_equivariant κ δ g x.val)
  grading := gradeVector_amp κ e o c.grading
  operator := gradeVector_amp κ e o c.operator
  representation := gradeVector_exteriorRep c o ν κ

def gradedExterior : GradedKasparovCycle
    (minimalCoefficientGrading κ α) (minimalCoefficientGrading κ β) :=
  gradedExteriorCycle (exterior c o ν eqv) (minimalCoefficientGrading κ α)
    (minimalCoefficientGrading κ β) (exteriorGradingTransport c o ν eqv κ)

end Bost.KK.External.TensorModel
