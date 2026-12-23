module

public import Bost.Lafforgue.Descent.IndexMix
public import Bost.Lafforgue.Descent.IndexExpand

@[expose] public section

noncomputable section
open scoped Topology
open WithLp ContinuousLinearMap Bost.Analytic Bost.Analytic.BanachPair Bost.TopK Bost.Spec Matrix

namespace Bost.Lafforgue


variable {B : Type*} [NonUnitalNormedRing B] [NormedSpace ℂ B] [IsScalarTower ℂ B B]
  [SMulCommClass ℂ B B] [CompleteSpace B] {Z : BanachPair ℂ B} {j : ℤ} {a : ℕ}

variable {σ : Type} [Fintype σ] [DecidableEq σ]

section Homotopy

variable {X : Type*} [TopologicalSpace X] {A : Set X}

def IndexProblem.cylinder (π : IndexProblem Z X A) :
    IndexProblem Z (unitInterval × X) (Prod.snd ⁻¹' A) where
  P x := π.P x.2
  Q x := π.Q x.2
  continuous_P := π.continuous_P.comp continuous_snd
  continuous_Q := π.continuous_Q.comp continuous_snd
  module_P x := π.module_P x.2
  module_Q x := π.module_Q x.2
  idem_P x := π.idem_P x.2
  idem_Q x := π.idem_Q x.2
  compact x := π.compact x.2
  boundary x hx := π.boundary x.2 hx

variable {π : IndexProblem Z X A}

def StepOne.atTime (s : StepOne π.cylinder σ) (t : unitInterval) : StepOne π σ where
  y x := s.y (t, x)
  ξ x := s.ξ (t, x)
  continuous_y := s.continuous_y.comp (continuous_const.prodMk continuous_id)
  continuous_ξ := s.continuous_ξ.comp (continuous_const.prodMk continuous_id)
  small_v x := s.small_v (t, x)
  boundary_y x hx := s.boundary_y (t, x) hx
  boundary_ξ x hx := s.boundary_ξ (t, x) hx

def IndexData.atTime {τ : Type} [Fintype τ] (d : IndexData π.cylinder σ τ) (t : unitInterval) :
    IndexData π σ τ where
  toStepOne := d.toStepOne.atTime t
  y' x := d.y' (t, x)
  ξ' x := d.ξ' (t, x)
  continuous_y' := d.continuous_y'.comp (continuous_const.prodMk continuous_id)
  continuous_ξ' := d.continuous_ξ'.comp (continuous_const.prodMk continuous_id)
  small_c x := d.small_c (t, x)
  boundary_y' x hx := d.boundary_y' (t, x) hx
  boundary_ξ' x hx := d.boundary_ξ' (t, x) hx

omit [CompleteSpace B] in
theorem StepOne.ext_arrays {s s' : StepOne π σ} (hy : s.y = s'.y) (hξ : s.ξ = s'.ξ) : s = s' := by
  cases s
  cases s'
  cases hy
  cases hξ
  rfl

omit [CompleteSpace B] in
theorem rowCol_mix {ν : Type} [Fintype ν] [DecidableEq ν] (t : unitInterval)
    (y : σ → Z.Right) (ξ : σ → Z.Left) (y' : ν → Z.Right) (ξ' : ν → Z.Left) :
    rowOp (mix t y y') * colOp (mix t ξ ξ') =
      ((1 - (t : ℝ) : ℝ) : ℂ) •
        (rowOp (pad (Equiv.refl (σ ⊕ ν)) y) * colOp (pad (Equiv.refl (σ ⊕ ν)) ξ)) +
      ((t : ℝ) : ℂ) •
        (rowOp (pad (Equiv.sumComm σ ν) y') * colOp (pad (Equiv.sumComm σ ν) ξ')) := by
  rw [rowOp_mul_colOp, rowOp_mul_colOp, rowOp_mul_colOp]
  apply ContinuousLinearMap.ext
  intro w
  simp only [embZ_apply, _root_.add_apply, _root_.smul_apply]
  refine Prod.ext ?_ (funext fun k => ?_)
  · simp [Fintype.sum_sum_type, mix, Equiv.sumComm, map_smul,
      ← mul_smul, mixLeft_mul_self, mixRight_mul_self, Finset.smul_sum]
  · simp

def StepOne.join {ν : Type} [Fintype ν] [DecidableEq ν] (s : StepOne π σ) (s' : StepOne π ν) :
    StepOne π.cylinder (σ ⊕ ν) where
  y p := mix p.1 (s.y p.2) (s'.y p.2)
  ξ p := mix p.1 (s.ξ p.2) (s'.ξ p.2)
  continuous_y := continuous_mix s.continuous_y s'.continuous_y
  continuous_ξ := continuous_mix s.continuous_ξ s'.continuous_ξ
  boundary_y p hp := by
    rw [s.boundary_y p.2 hp, s'.boundary_y p.2 hp]
    funext i; rcases i with i | i <;> simp [mix]
  boundary_ξ p hp := by
    rw [s.boundary_ξ p.2 hp, s'.boundary_ξ p.2 hp]
    funext i; rcases i with i | i <;> simp [mix]
  small_v p := by
    change ‖embZ (π.Q p.2).2 * (kOp (π.P p.2).2 (π.Q p.2).2 -
      rowOp (mix p.1 (s.y p.2) (s'.y p.2)) * colOp (mix p.1 (s.ξ p.2) (s'.ξ p.2))) *
        embZ (π.Q p.2).2‖ < 1
    rw [rowCol_mix]
    exact compress_mix_general _ _ _ _ p.1 ((s.expand (Equiv.refl (σ ⊕ ν))).small_v p.2)
      ((s'.expand (Equiv.sumComm σ ν)).small_v p.2)

omit [CompleteSpace B] in
theorem StepOne.join_zero {ν : Type} [Fintype ν] [DecidableEq ν]
    (s : StepOne π σ) (s' : StepOne π ν) :
    (s.join s').atTime 0 = s.expand (Equiv.refl (σ ⊕ ν)) := by
  apply StepOne.ext_arrays <;> funext x i <;> rcases i with i | i <;> simp [StepOne.join, StepOne.atTime, StepOne.expand, mix]

omit [CompleteSpace B] in
theorem StepOne.join_one {ν : Type} [Fintype ν] [DecidableEq ν]
    (s : StepOne π σ) (s' : StepOne π ν) :
    (s.join s').atTime 1 = s'.expand (Equiv.sumComm σ ν) := by
  apply StepOne.ext_arrays <;> funext x i <;> rcases i with i | i <;> simp [StepOne.join, StepOne.atTime, StepOne.expand, mix]

end Homotopy

theorem IndexData.cls_eq
    {π : IndexProblem Z (axis ℂ j (a+1) → unitInterval) (Cube.boundary (axis ℂ j (a+1)))}
    {σ τ σ' τ' : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]
    [Fintype σ'] [DecidableEq σ'] [Fintype τ'] [DecidableEq τ']
    (d : IndexData π σ τ) (d' : IndexData π σ' τ') : d.cls = d'.cls := by
  have hA : IsClosed (Cube.boundary (axis ℂ j (a+1))) := by
    have he : Cube.boundary (axis ℂ j (a+1)) = ⋃ i, (fun u : axis ℂ j (a+1) → unitInterval => u i) ⁻¹'
        ({0, 1} : Set unitInterval) := by ext u; simp [Cube.boundary]
    rw [he]
    exact isClosed_iUnion_of_finite fun i =>
      (isClosed_singleton.union isClosed_singleton).preimage (continuous_apply i)
  let s := d.toStepOne.join d'.toStepOne
  obtain ⟨m, h, hs, -⟩ := s.exists_indexData (hA.preimage continuous_snd) one_pos
  have h0 : (h.atTime 0).toStepOne = (d.expand (Equiv.refl (σ ⊕ σ'))).toStepOne := by
    change h.toStepOne.atTime 0 = _
    rw [hs]
    exact StepOne.join_zero _ _
  have h1 : (h.atTime 1).toStepOne = (d'.expand (Equiv.sumComm σ σ')).toStepOne := by
    change h.toStepOne.atTime 1 = _
    rw [hs]
    exact StepOne.join_one _ _
  have hpath : (h.atTime 0).cls = (h.atTime 1).cls := by
    unfold IndexData.cls IndexData.cube
    exact classAt_pairDifferenceCube_homotopy a (fun x hx => (h.atTime 0).out_boundary hx)
      (fun x hx => (h.atTime 1).out_boundary hx) h.out (ContinuousMap.const _ (blockOne (σ ⊕ σ') (Fin m)))
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun t x hx => h.out_boundary (show (t, x) ∈ Prod.snd ⁻¹' Cube.boundary (axis ℂ j (a+1)) from hx))
  exact (d.cls_expand (Equiv.refl (σ ⊕ σ'))).symm.trans
    ((IndexData.cls_eq_same_step _ _ h0.symm).trans
      (hpath.trans ((IndexData.cls_eq_same_step _ _ h1).trans (d'.cls_expand (Equiv.sumComm σ σ')))))

end Bost.Lafforgue
