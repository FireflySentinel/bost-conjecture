import Bost.An.Rows.UniformOp

/-! # Summing with uniformly bounded rows -/
noncomputable section
open scoped ContDiff
open BoundedContinuousFunction
namespace Bost.An.Rows
variable {ι κ : Type} {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  {w : ι → κ → A} {C : ℝ}

structure Weight (w : ι → κ → A) (C : ℝ) : Prop where
  nn : 0 ≤ C
  sum : ∀ i, Summable fun j => ‖w i j‖
  bound : ∀ i, ∑' j, ‖w i j‖ ≤ C

namespace Weight

theorem summable (h : Weight w C) (x : BFamily (ι × κ) A) (i : ι) :
    Summable fun j => w i j * atLabel (i,j) x :=
  .of_norm_bounded ((h.sum i).mul_right ‖x‖) fun _ =>
    (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (norm_coe_le_norm _ _) (norm_nonneg _))

omit [CompleteSpace A] in
theorem le (h : Weight w C) (x : BFamily (ι × κ) A) (i : ι) :
    ‖∑' j, w i j * atLabel (i,j) x‖ ≤ C * ‖x‖ := by
  have hb (j : κ) : ‖w i j * atLabel (i,j) x‖ ≤ ‖w i j‖ * ‖x‖ :=
    (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (norm_coe_le_norm _ _) (norm_nonneg _))
  have hn : Summable fun j => ‖w i j * atLabel (i,j) x‖ :=
    .of_nonneg_of_le (fun _ => norm_nonneg _) hb ((h.sum i).mul_right _)
  refine (norm_tsum_le_tsum_norm hn).trans ((hn.tsum_le_tsum hb ((h.sum i).mul_right _)).trans ?_)
  rw [tsum_mul_right]
  exact mul_le_mul_of_nonneg_right (h.bound i) (norm_nonneg _)

def op (h : Weight w C) : BFamily (ι × κ) A →L[ℝ] BFamily ι A :=
  LinearMap.mkContinuous {
    toFun := fun x => bf _ _ (h.le x)
    map_add' := by
      intro x y
      ext a
      let i := a.ofTopology
      change ∑' j, w i j * atLabel (i,j) (x+y) =
        (∑' j, w i j * atLabel (i,j) x) + ∑' j, w i j * atLabel (i,j) y
      rw [← (h.summable x i).tsum_add (h.summable y i)]
      simp only [map_add,mul_add]
    map_smul' := by
      intro c x
      ext a
      let i := a.ofTopology
      change ∑' j, w i j * atLabel (i,j) (c • x) =
        c • ∑' j, w i j * atLabel (i,j) x
      simp only [map_smul,mul_smul_comm,tsum_const_smul'']
  } C (fun x => (BoundedContinuousFunction.norm_le (mul_nonneg h.nn (norm_nonneg x))).mpr
    fun i => h.le x i.ofTopology)

theorem smooth (h : Weight w C) {f : ι × κ → (ℤ → ℝ) → A} (hf : SmoothFamily f) :
    SmoothFamily fun i v => ∑' j, w i j * f (i,j) v := by
  constructor
  intro E _ _ _ v hv
  obtain ⟨a,ha,ea⟩ := hf.run v hv
  refine ⟨_,h.op.contDiff.comp ha,fun x i => ?_⟩
  change ∑' j, w i j * atLabel (i,j) (a x) = _
  simp only [ea]

end Weight
end Bost.An.Rows
