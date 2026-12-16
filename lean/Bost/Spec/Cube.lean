import Bost.Spec.Comparison
import Bost.DL.Fixed
open scoped unitInterval Topology
noncomputable section
namespace Bost.Spec
variable {𝕜 : Type} [RCLike 𝕜] {G : Type*} [Group G]
    {X : Type*} [TopologicalSpace X] [MulAction G X] {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {V W : Type} [TopologicalSpace V] [TopologicalSpace W]

open Matrix
open scoped Topology.Homotopy
variable {N : Type} [Fintype N]
/-- The space `ℝ^N`. -/
abbrev Euclid (N : Type) := N → ℝ

def clip (x : ℝ) : I := ⟨ramp x,ramp_nonneg _,ramp_le_one _⟩
@[fun_prop] theorem continuous_clip : Continuous clip := continuous_ramp.subtype_mk _

/-- The affine map from the cube `I^N` onto `[-r, r]^N`. -/
def expand (r : ℝ) (x : I^N) (i : N) := (2 * (x i : ℝ) - 1) * r

def encode (v : Euclid N) (i : N) := clip (v i / 2)

omit [Fintype N] in
@[fun_prop] theorem continuous_encode : Continuous (encode (N := N)) :=
  continuous_pi fun i => continuous_clip.comp ((continuous_apply i).div_const _)

omit [Fintype N] in
theorem cont_expand {r : V → ℝ} {x : V → (I^N)} (hr : Continuous r) (hx : Continuous x) :
    Continuous fun z => expand (r z) (x z) := by
  unfold expand
  fun_prop

theorem expand_encode (r : ℝ) {v : Euclid N} (h : ‖v‖ ≤ 1) :
    expand r (encode v) = r • v := by
  funext i
  have hi := le_trans (norm_le_pi_norm v i) h
  rw [Real.norm_eq_abs,abs_le] at hi
  change (2*ramp (v i/2)-1)*r = r*v i
  rw [ramp,min_eq_right (by linarith),max_eq_right (by linarith)]
  ring

omit [Fintype N] in
theorem encode_expand (x : I^N) : encode (expand 1 x) = x := by
  funext i
  apply Subtype.ext
  have h := (x i).2
  change ramp ((2*(x i : ℝ)-1)*1/2) = _
  have h0 := h.1
  have h1 := h.2
  rw [ramp,min_eq_right (by linarith),max_eq_right (by linarith)]
  ring

theorem expand_boundary {r : ℝ} (hr : 0 ≤ r) {x : I^N} (hx : x ∈ Cube.boundary N) :
    r ≤ ‖expand r x‖ := by
  obtain ⟨i,hi⟩ := hx
  apply le_trans _ (norm_le_pi_norm _ i)
  rcases hi with hi|hi <;> simp [expand,hi,abs_of_nonneg hr]; norm_num

theorem encode_boundary {v : Euclid N} (h : 1 ≤ ‖v‖) : encode v ∈ Cube.boundary N := by
  have he : ¬ ‖v‖ < 1 := h.not_gt
  rw [pi_norm_lt_iff zero_lt_one] at he
  push Not at he
  obtain ⟨i,hi⟩ := he
  rw [Real.norm_eq_abs,le_abs] at hi
  refine ⟨i,?_⟩
  rcases hi with hi|hi
  · exact Or.inr (Subtype.ext (ramp_of_ge (by linarith)))
  · exact Or.inl (Subtype.ext (ramp_of_le (by linarith)))

class Center (X : Type*) [TopologicalSpace X] where
  pt : X
  hom : I → X → X
  cont : Continuous fun z : I × X => hom z.1 z.2
  start : ∀ x, hom 0 x = x
  finish : ∀ x, hom 1 x = pt
  fix : ∀ t, hom t pt = pt

instance : Center Pt where
  pt := default
  hom _ x := x
  cont := continuous_snd
  start _ := rfl
  finish _ := Subsingleton.elim _ _
  fix _ := rfl

instance : Center (EFin G) where
  pt := (EFin.center (⊥ : Subgroup G)).1
  hom t x := EFin.mix t x (EFin.center (⊥ : Subgroup G)).1
  cont := EFin.continuous_mix continuous_fst continuous_snd continuous_const
  start _ := EFin.mix_zero _ _
  finish _ := EFin.mix_one _ _
  fix t := by
    apply EFin.ext
    intro g
    rw [EFin.mix_apply]
    ring

end Bost.Spec
