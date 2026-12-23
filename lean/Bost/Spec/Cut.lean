module

public import Bost.Spec.Loop
public import Bost.KRadial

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

def rate (v : Euclid N) := clip (2 * ‖v‖ - 3/2)
@[fun_prop] theorem cont_rate : Continuous (rate (N := N)) := by
  unfold rate
  fun_prop

theorem rate_small {v : Euclid N} (h : ‖v‖ ≤ 1/2) : rate v = 0 :=
  Subtype.ext (ramp_of_le (by linarith))
theorem rate_big {v : Euclid N} (h : 1 ≤ ‖v‖) : rate v = 1 :=
  Subtype.ext (ramp_of_ge (by linarith))

namespace Std
variable (c : Std 𝕜 G X (Euclid N))

def Bound (r : ℝ) := 1 ≤ r ∧ ∀ v, r ≤ ‖v‖ → c.f.p v = c.f.q v
omit [Center X] in
theorem hasBound : ∃ r, c.Bound r := by
  obtain ⟨r,_,e⟩ := c.f.exists_radius
  exact ⟨max 1 r,le_max_left _ _, fun v hv => e v ((le_max_right _ _).trans hv)⟩

variable {c} {r s : ℝ}

omit [Center X] in
theorem Bound.mono (h : c.Bound r) (e : r ≤ s) : c.Bound s :=
  ⟨h.1.trans e, fun v hv => h.2 v (e.trans hv)⟩

omit [Center X] in
theorem Bound.outer (h : c.Bound r) {v : Euclid N} (hv : 1/2 ≤ ‖v‖) :
    c.f.p ((2*r) • v) = base c.idx (Ell1 G 𝕜) := by
  rw [h.2, c.fixed]
  have hr := h.1
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by linarith : 0 ≤ 2*r)]
  nlinarith

theorem Bound.control (h : c.Bound r) (v : Euclid N) (t : I) :
    Ctrl (fun i => Center.hom (t * rate v) (c.f.lab i ((2*r) • v))) (c.f.p ((2*r) • v)) := by
  rcases le_total (1/2) ‖v‖ with hv|hv
  · rw [h.outer hv]
    exact ctrl_base _
  · simp only [rate_small hv,mul_zero,Center.start]
    exact c.f.ctrl_p _

def cut (h : c.Bound r) (v : Euclid N) : Idems 𝕜 G X c.idx :=
  ⟨(fun i => Center.hom (rate v) (c.f.lab i ((2*r) • v)),c.f.p ((2*r) • v)),
    c.f.idem_p _, by simpa only [one_mul] using h.control v 1⟩

theorem cut_outer (h : c.Bound r) {v : Euclid N} (hv : 1 ≤ ‖v‖) :
    cut h v = origin _ _ _ _ := by
  apply Subtype.ext
  exact Prod.ext (funext fun i => by change Center.hom (rate v) _ = _; rw [rate_big hv,Center.finish]; rfl)
    (h.outer (by linarith))

theorem cont_cut {r : V → ℝ} {v : V → Euclid N} (h : ∀ z, c.Bound (r z))
    (hr : Continuous r) (hv : Continuous v) : Continuous fun z => cut (h z) (v z) := by
  have hc : Continuous fun z => (2*r z) • v z := by fun_prop
  apply Continuous.subtype_mk
  exact (continuous_pi fun i => Center.cont.comp
    ((cont_rate.comp hv).prodMk ((c.f.cont_lab i).comp hc))).prodMk (c.f.cont_p.comp hc)

def loop (h : c.Bound r) : Loops 𝕜 G X c.idx N :=
  ⟨⟨fun x => cut h (expand 1 x),cont_cut (fun _ => h) continuous_const
    (cont_expand continuous_const continuous_id)⟩,fun _ hx => cut_outer h (expand_boundary zero_le_one hx)⟩

def piAt (h : c.Bound r) : PiN 𝕜 G X c.idx N := Quotient.mk _ (loop h)

end Std
end Bost.Spec
