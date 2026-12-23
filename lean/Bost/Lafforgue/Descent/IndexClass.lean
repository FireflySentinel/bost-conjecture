module

public import Bost.Lafforgue.Descent.Index
public import Bost.Lafforgue.Descent.PairDiff

@[expose] public section

noncomputable section
open scoped Topology
open WithLp ContinuousLinearMap Bost.Analytic Bost.Analytic.BanachPair Bost.TopK Bost.Spec Matrix

namespace Bost.Lafforgue

variable {B : Type*} [NonUnitalNormedRing B] [NormedSpace ℂ B] [IsScalarTower ℂ B B]
  [SMulCommClass ℂ B B]

local notation "D" => BanachUnitization ℂ B

structure IndexProblem (Z : BanachPair ℂ B) (X : Type*) [TopologicalSpace X] (A : Set X) where
  P : X → Z.Operator
  Q : X → Z.Operator
  continuous_P : Continuous P
  continuous_Q : Continuous Q
  module_P (x : X) : Z.IsModuleOperator (P x)
  module_Q (x : X) : Z.IsModuleOperator (Q x)
  idem_P (x : X) : composeOperator (P x) (P x) = P x
  idem_Q (x : X) : composeOperator (Q x) (Q x) = Q x
  compact (x : X) : P x - Q x ∈ Z.compactOperators
  boundary : ∀ x ∈ A, P x = Q x

namespace IndexProblem

variable {Z : BanachPair ℂ B} {X : Type*} [TopologicalSpace X] {A : Set X}

omit [IsScalarTower ℂ B B] [SMulCommClass ℂ B B] in
theorem idem_P_right (π : IndexProblem Z X A) (x : X) : (π.P x).2 * (π.P x).2 = (π.P x).2 :=
  congrArg Prod.snd (π.idem_P x)

omit [IsScalarTower ℂ B B] [SMulCommClass ℂ B B] in
theorem idem_Q_right (π : IndexProblem Z X A) (x : X) : (π.Q x).2 * (π.Q x).2 = (π.Q x).2 :=
  congrArg Prod.snd (π.idem_Q x)

omit [IsScalarTower ℂ B B] [SMulCommClass ℂ B B] in
theorem rightLinear_P (π : IndexProblem Z X A) (x : X) : RightLinear (π.P x).2 :=
  (π.module_P x).right_linear

omit [IsScalarTower ℂ B B] [SMulCommClass ℂ B B] in
theorem rightLinear_Q (π : IndexProblem Z X A) (x : X) : RightLinear (π.Q x).2 :=
  (π.module_Q x).right_linear

end IndexProblem

variable {Z : BanachPair ℂ B} {X : Type*} [TopologicalSpace X] {A : Set X}

structure StepOne (π : IndexProblem Z X A) (σ : Type) [Fintype σ] [DecidableEq σ] where
  y : X → σ → Z.Right
  ξ : X → σ → Z.Left
  continuous_y : Continuous y
  continuous_ξ : Continuous ξ
  small_v (x : X) : ‖embZ (π.Q x).2 * (kOp (π.P x).2 (π.Q x).2 - rowOp (y x) * colOp (ξ x)) *
    embZ (π.Q x).2‖ < 1
  boundary_y : ∀ x ∈ A, y x = 0
  boundary_ξ : ∀ x ∈ A, ξ x = 0

def StepOne.q {π : IndexProblem Z X A} {σ : Type} [Fintype σ] [DecidableEq σ] (s : StepOne π σ)
    (x : X) : YR Z σ →L[ℂ] YR Z σ :=
  qOp (π.P x).2 (π.Q x).2 (s.y x) (s.ξ x)

structure IndexData (π : IndexProblem Z X A) (σ τ : Type) [Fintype σ] [DecidableEq σ]
    [Fintype τ] extends StepOne π σ where
  y' : X → σ ⊕ τ → YR Z σ
  ξ' : X → σ ⊕ τ → YL Z σ
  continuous_y' : Continuous y'
  continuous_ξ' : Continuous ξ'
  small_c (x : X) : ‖toStepOne.q x * (toStepOne.q x - sigOp (y' x) (ξ' x)) * toStepOne.q x‖ < 1
  boundary_y' : ∀ x ∈ A, y' x = stdRight
  boundary_ξ' : ∀ x ∈ A, ξ' x = stdLeft

def blockOne (σ τ : Type) [Fintype σ] [DecidableEq σ] [Fintype τ] : Idempotent D (σ ⊕ τ) :=
  ⟨fromBlocks 1 0 0 0, by simp [fromBlocks_multiply]⟩

namespace IndexData

variable [CompleteSpace B] {π : IndexProblem Z X A} {σ τ : Type} [Fintype σ] [DecidableEq σ]
  [Fintype τ] (d : IndexData π σ τ)

def q (x : X) : YR Z σ →L[ℂ] YR Z σ := d.toStepOne.q x

theorem isUnit_v (x : X) : IsUnit (vOp (π.P x).2 (π.Q x).2 (d.y x) (d.ξ x)) :=
  isUnit_one_sub_of_norm_lt_one (R := YR Z σ →L[ℂ] YR Z σ) (d.small_v x)

theorem isUnit_c (x : X) : IsUnit (cOp (d.q x) (sigOp (d.y' x) (d.ξ' x))) :=
  isUnit_one_sub_of_norm_lt_one (R := YR Z σ →L[ℂ] YR Z σ) (d.small_c x)

theorem q_mul_q (x : X) : d.q x * d.q x = d.q x :=
  qOp_mul_qOp (π.idem_P_right x) (π.idem_Q_right x) (d.isUnit_v x)

omit [CompleteSpace B] in
theorem rlin_q (x : X) : RLin (d.q x) :=
  rlin_qOp (π.rightLinear_P x) (π.rightLinear_Q x)

omit [CompleteSpace B] [DecidableEq σ] in
theorem continuous_embZ_comp {T : X → Z.Right →L[ℂ] Z.Right} (hT : Continuous T) :
    Continuous fun x => embZ (σ := σ) (T x) :=
  continuous_const.clm_comp (hT.clm_comp continuous_const)

omit [CompleteSpace B] in
theorem continuous_rowOp_comp {y : X → σ → Z.Right} (hy : Continuous y) :
    Continuous fun x => rowOp (y x) :=
  continuous_finsetSum _ fun i _ => continuous_yrank
    (((continuous_apply i).comp hy).prodMk continuous_const) continuous_const

omit [CompleteSpace B] in
theorem continuous_colOp_comp {ξ : X → σ → Z.Left} (hξ : Continuous ξ) :
    Continuous fun x => colOp (ξ x) :=
  continuous_finsetSum _ fun i _ => continuous_yrank continuous_const
    (((continuous_apply i).comp hξ).prodMk continuous_const)

omit [CompleteSpace B] [DecidableEq σ] in
theorem continuous_sigOp_comp {κ : Type} [Fintype κ] {y' : X → κ → YR Z σ}
    {ξ' : X → κ → YL Z σ} (hy : Continuous y') (hξ : Continuous ξ') :
    Continuous fun x => sigOp (y' x) (ξ' x) :=
  continuous_finsetSum _ fun l _ => continuous_yrank ((continuous_apply l).comp hy)
    ((continuous_apply l).comp hξ)

omit [DecidableEq σ] in
theorem continuous_inverse_comp {f : X → YR Z σ →L[ℂ] YR Z σ} (hf : Continuous f)
    (hu : ∀ x, IsUnit (f x)) : Continuous fun x => Ring.inverse (f x) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  obtain ⟨u, hu'⟩ := hu x
  have h := NormedRing.inverse_continuousAt (R := YR Z σ →L[ℂ] YR Z σ) u
  rw [hu'] at h
  exact h.comp hf.continuousAt

theorem continuous_q : Continuous d.q := by
  have hP := continuous_embZ_comp (σ := σ) (continuous_snd.comp π.continuous_P)
  have hQ := continuous_embZ_comp (σ := σ) (continuous_snd.comp π.continuous_Q)
  have hR := continuous_rowOp_comp d.continuous_y
  have hS := continuous_colOp_comp d.continuous_ξ
  have hV : Continuous fun x => vOp (π.P x).2 (π.Q x).2 (d.y x) (d.ξ x) :=
    continuous_const.sub ((hQ.mul ((hQ.sub ((hQ.mul hP).mul hQ)).sub (hR.mul hS))).mul hQ)
  have hW := continuous_inverse_comp hV d.isUnit_v
  exact (hP.add continuous_const).sub ((((hP.add hS).mul hQ).mul hW).mul (hQ.mul (hP.add hR)))

theorem continuous_t : Continuous fun x => tOp (d.q x) (sigOp (d.y' x) (d.ξ' x)) := by
  have hq := d.continuous_q
  have hs := continuous_sigOp_comp d.continuous_y' d.continuous_ξ'
  have hc : Continuous fun x => cOp (d.q x) (sigOp (d.y' x) (d.ξ' x)) :=
    continuous_const.sub ((hq.mul (hq.sub hs)).mul hq)
  exact (hq.mul (continuous_inverse_comp hc d.isUnit_c)).mul hq

def outMatAt (x : X) : Matrix (σ ⊕ τ) (σ ⊕ τ) D := outMat (d.q x) (d.y' x) (d.ξ' x)

theorem outMatAt_mul (x : X) : d.outMatAt x * d.outMatAt x = d.outMatAt x :=
  outMat_mul_outMat (d.q_mul_q x) (d.rlin_q x) (d.isUnit_c x)

theorem continuous_outMatAt : Continuous d.outMatAt := by
  refine continuous_pi fun k => continuous_pi fun l => ?_
  exact ypair.continuous₂.comp
    (((continuous_apply k).comp d.continuous_ξ').prodMk
      (d.continuous_t.clm_apply ((continuous_apply l).comp d.continuous_y')))

def out : C(X, Idempotent D (σ ⊕ τ)) :=
  ⟨fun x => ⟨d.outMatAt x, d.outMatAt_mul x⟩, d.continuous_outMatAt.subtype_mk _⟩

omit [CompleteSpace B] in
theorem q_boundary {x : X} (hx : x ∈ A) : d.q x = iotaD := by
  rw [q, StepOne.q, d.boundary_y x hx, d.boundary_ξ x hx, π.boundary x hx]
  exact qOp_boundary (π.idem_Q_right x)

theorem out_boundary {x : X} (hx : x ∈ A) : d.out x = blockOne σ τ := by
  apply Subtype.ext
  change outMat (d.q x) (d.y' x) (d.ξ' x) = fromBlocks 1 0 0 0
  rw [d.q_boundary hx, d.boundary_y' x hx, d.boundary_ξ' x hx]
  exact outMat_boundary

end IndexData

section Cube

variable [CompleteSpace B] {j : ℤ} {a : ℕ}

def IndexData.cube {π : IndexProblem Z (axis ℂ j (a+1) → unitInterval) (Cube.boundary (axis ℂ j (a+1)))}
    {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]
    (d : IndexData π σ τ) : Cubes D (σ ⊕ τ) (axis ℂ j (a+1)) :=
  pairDifferenceCube d.out (ContinuousMap.const _ (blockOne σ τ)) fun _ hx => d.out_boundary hx

def IndexData.cls {π : IndexProblem Z (axis ℂ j (a+1) → unitInterval) (Cube.boundary (axis ℂ j (a+1)))}
    {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]
    (d : IndexData π σ τ) : TopK.K ℂ D j :=
  classAt a d.cube

end Cube

end Bost.Lafforgue
