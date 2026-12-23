module

public import Bost.Spec.Bound

@[expose] public section

open scoped unitInterval Topology
noncomputable section
namespace Bost.Spec
variable {𝕜 : Type} [RCLike 𝕜] {G : Type*} [Group G]
    {X : Type*} [TopologicalSpace X] [MulAction G X] {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {V W : Type} [TopologicalSpace V] [TopologicalSpace W]

open Matrix
open scoped Topology.Homotopy
variable {N : Type} [Fintype N]

variable [Center X]
namespace Std
variable {c : Std 𝕜 G X (Euclid N)} {r : ℝ}

theorem cut_encode (h : c.Bound r) (v : Euclid N) :
    cut h (expand 1 (encode v)) = cut h v := by
  rcases le_total ‖v‖ 1 with hv|hv
  · rw [expand_encode _ hv,one_smul]
  · rw [cut_outer h hv,cut_outer h (expand_boundary zero_le_one (encode_boundary hv))]

theorem pi_loop (p : Loops 𝕜 G X ι N) : (fromLoop p).pi = Quotient.mk _ p := by
  have h : (fromLoop p).Bound 1 :=
    ⟨le_rfl, fun v hv => congrArg (fun a => a.val.2) (p.property _ (encode_boundary hv))⟩
  rw [pi_eq_at h]
  refine pi_eq (p := loop h) (q := p)
    (fun z => p (encode (interp 2 1 z.1 • expand 1 z.2)))
    (p.val.continuous.comp (continuous_encode.comp
      (Continuous.smul (show Continuous fun z : I × (I^N) => interp 2 1 z.1 by unfold interp; fun_prop) (cont_expand continuous_const continuous_snd))))
    ?_ ?_ ?_
  · intro x
    apply Subtype.ext
    rw [interp_zero]
    apply Prod.ext
    · funext i
      change (p (encode ((2 : ℝ) • expand 1 x))).val.1 i =
        Center.hom (rate (expand 1 x)) ((p (encode ((2 * (1 : ℝ)) • expand 1 x))).val.1 i)
      rw [mul_one]
      rcases le_total ‖expand 1 x‖ (1/2) with hv|hv
      · rw [rate_small hv,Center.start]
      · have he : 1 ≤ ‖(2 : ℝ) • expand 1 x‖ := by
          rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          linarith
        rw [show p (encode ((2 : ℝ) • expand 1 x)) = origin _ _ _ _ from p.property _ (encode_boundary he)]
        exact (Center.fix _).symm
    · change _ = (p (encode ((2 * (1 : ℝ)) • expand 1 x))).val.2
      rw [mul_one]
  · intro x
    rw [interp_one,one_smul,encode_expand]
    rfl
  · intro t x hx
    apply p.property
    apply encode_boundary
    have ht : 1 ≤ interp 2 1 t := by simpa using interp_le 2 1 t
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by linarith : 0 ≤ interp 2 1 t)]
    exact one_le_mul_of_one_le_of_one_le ht (expand_boundary zero_le_one hx)

end Std
end Bost.Spec
