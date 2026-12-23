module

public import Bost.Spec.Cut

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

omit [DecidableEq ι] [Center X] in
theorem cont_idems (y : V → Idems 𝕜 G X ι) (h : Continuous fun z => (y z).val) : Continuous y :=
  h.subtype_mk (fun z => (y z).property)

omit [Fintype N] in
theorem pi_eq {p q : Loops 𝕜 G X ι N} (F : I × (I^N) → Idems 𝕜 G X ι)
    (hf : Continuous F) (h0 : ∀ x, F (0,x) = p x) (h1 : ∀ x, F (1,x) = q x)
    (hb : ∀ t x, x ∈ Cube.boundary N → F (t,x) = origin _ _ _ _) :
    (Quotient.mk _ p : PiN 𝕜 G X ι N) = Quotient.mk _ q := by
  apply Quotient.sound
  exact ⟨⟨⟨⟨F,hf⟩,h0,h1⟩,fun t x hx => (hb t x hx).trans (p.property x hx).symm⟩⟩

namespace Std
variable {c : Std 𝕜 G X (Euclid N)} {r s : ℝ}

def interp (r s : ℝ) (t : I) := (1 - (t : ℝ)) * r + t * s
theorem interp_le (r s : ℝ) (t : I) : min r s ≤ interp r s t := by
  unfold interp
  nlinarith [mul_le_mul_of_nonneg_left (min_le_left r s) (sub_nonneg.mpr t.2.2),
    mul_le_mul_of_nonneg_left (min_le_right r s) t.2.1]
@[simp] theorem interp_zero (r s : ℝ) : interp r s 0 = r := by simp [interp]
@[simp] theorem interp_one (r s : ℝ) : interp r s 1 = s := by simp [interp]

theorem piAt_eq (h : c.Bound r) (k : c.Bound s) : piAt h = piAt k := by
  have m : c.Bound (min r s) := by rcases min_choice r s with e|e <;> rw [e] <;> assumption
  refine pi_eq (p := loop h) (q := loop k)
    (fun z => cut (m.mono (interp_le r s z.1)) (expand 1 z.2))
    (cont_cut _ (by unfold interp; fun_prop) (cont_expand continuous_const continuous_snd))
    ?_ ?_ (fun t x hx => cut_outer _ (expand_boundary zero_le_one hx))
  · intro x
    simp only [interp_zero]
    rfl
  · intro x
    simp only [interp_one]
    rfl

def pi (c : Std 𝕜 G X (Euclid N)) := piAt c.hasBound.choose_spec
theorem pi_eq_at (h : c.Bound r) : c.pi = piAt h := piAt_eq _ _

theorem pi_htpy (H : Std 𝕜 G X (Euclid N × I)) : (H.at' 0).pi = (H.at' 1).pi := by
  obtain ⟨r,_,e⟩ := H.f.exists_radius_cyl
  have h : ∀ t, (H.at' t).Bound (max 1 r) :=
    fun t => ⟨le_max_left _ _, fun v hv => e v t ((le_max_right _ _).trans hv)⟩
  rw [pi_eq_at (h 0),pi_eq_at (h 1)]
  refine pi_eq (p := loop (h 0)) (q := loop (c := H.at' 1) (h 1))
    (fun z => cut (c := H.at' z.1) (h z.1) (expand 1 z.2)) ?_ (fun _ => rfl) (fun _ => rfl)
      (fun t x hx => cut_outer (c := H.at' t) (h t) (expand_boundary zero_le_one hx))
  have hv : Continuous fun z : I × (I^N) => expand 1 z.2 :=
    cont_expand continuous_const continuous_snd
  have hc := (hv.const_smul (2 * max 1 r)).prodMk continuous_fst
  apply cont_idems
  exact (continuous_pi fun i => Center.cont.comp
    ((cont_rate.comp hv).prodMk ((H.f.cont_lab i).comp hc))).prodMk (H.f.cont_p.comp hc)

end Std
end Bost.Spec
