module

public import Bost.Spec.Retract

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

theorem eval_pi [BottData 𝕜] (c : Std 𝕜 G X (Euclid N)) : evalPi c.pi = c.cls := by
  obtain ⟨r,h⟩ := c.hasBound
  rw [pi_eq_at h]
  apply (comparison (𝕜 := 𝕜) (G := G) (X := X) (V := Euclid N)).injective
  change eval (fromLoop (loop h)).cls = eval c.cls
  rw [eval_cls,eval_cls]
  let H := c.f.pull (fun z : Euclid N × I => interp 1 (2*r) z.2 • z.1)
    (by unfold interp; fun_prop) (by
      refine ⟨Metric.closedBall 0 r ×ˢ Set.univ,(isCompact_closedBall _ _).prod isCompact_univ,
        fun z hz => h.2 _ ?_⟩
      have hv : r ≤ ‖z.1‖ := by
        by_contra! e
        exact hz ⟨by simpa using e.le,Set.mem_univ _⟩
      have ht : 1 ≤ interp 1 (2*r) z.2 :=
        le_trans (le_min le_rfl (by linarith [h.1])) (interp_le _ _ _)
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by linarith : 0 ≤ interp 1 (2*r) z.2)]
      exact hv.trans (le_mul_of_one_le_left (norm_nonneg _) ht))
  have h0 : H.at' 0 = c.f := by
    apply Fam.ext <;> simp [H,Fam.at',Fam.comap,Fam.pull,Function.comp_def]
  rw [← show (H.at' 1).cls = c.f.cls from (Fam.cls_htpy H).symm.trans (congrArg Fam.cls h0)]
  symm
  have e : ∀ v, (fromLoop (loop h)).f.p v = c.f.p ((2*r) • v) :=
    fun v => congrArg (fun a => a.val.2) (cut_encode h v)
  refine Fam.cls_eq_of_lab (by funext v; rw [e]; change c.f.p (interp 1 (2*r) 1 • v) = _; rw [interp_one])
    (by funext v; exact c.fixed _) (fun i z => Center.hom (z.2 * rate z.1) (c.f.lab i ((2*r) • z.1)))
    (fun i => Center.cont.comp ((continuous_snd.mul (cont_rate.comp continuous_fst)).prodMk
      ((c.f.cont_lab i).comp (continuous_fst.const_smul (2*r))))) ?_ ?_ ?_ ?_
  · intro i v
    change Center.hom (0 * rate v) _ = c.f.lab i (interp 1 (2*r) 1 • v)
    rw [zero_mul,Center.start,interp_one]
  · intro i v
    rw [one_mul]
    exact congrArg (fun a => a.val.1 i) (cut_encode h v).symm
  · intro z
    change Ctrl _ (c.f.p (interp 1 (2*r) 1 • z.1))
    rw [interp_one]
    exact h.control _ _
  · intro z
    change Ctrl _ (c.f.q _)
    rw [c.fixed]
    exact ctrl_base _

end Std
end Bost.Spec
