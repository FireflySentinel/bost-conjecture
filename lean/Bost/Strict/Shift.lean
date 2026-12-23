module

public import Bost.Strict.Together

@[expose] public section

open scoped unitInterval Topology
noncomputable section
namespace Bost.Strict
variable {𝕜 : Type} [RCLike 𝕜] {G : Type*} [Group G]
    {X : Type*} [TopologicalSpace X] [MulAction G X] {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {V W : Type} [TopologicalSpace V] [TopologicalSpace W]

open EFin

open Spec Matrix Cyc
variable [BottData 𝕜]

theorem cont_along {Z : Type*} [TopologicalSpace Z] {y : Z → Y 𝕜 G ι}
    {f : Z → EFin G → Euclid (B 𝕜)}
    (hf : ∀ z, ∀ g : G, ∀ x, f z (g • x) = f z x)
    (hy : Continuous y) (hc : Continuous fun z : Z × EFin G => f z.1 z.2) :
    Continuous fun z => along (y z) (f z) (hf z) := by
  unfold along
  apply Continuous.subtype_mk
  refine Continuous.prodMk (continuous_pi fun i =>
    (continuous_apply (rootIdx i)).comp hy.subtype_val.fst) (continuous_matrix ?_)
  intro i j
  have hv := hc.comp (continuous_id.prodMk ((continuous_apply (rootIdx i)).comp hy.subtype_val.fst))
  exact (structure_cont hy hv).subtype_val.snd.matrix_elem i j

theorem along_dead {y : Y 𝕜 G ι} {f : EFin G → Euclid (B 𝕜)}
    {hf : ∀ g : G, ∀ x, f (g • x) = f x} (h : y.val.2 = base ι _) :
    (along y f hf).val.2 = base (Next 𝕜 ι) _ := by
  apply eq_of_dead
  intro i hi
  obtain ⟨j,hj⟩ := (along_live hi).1
  simp [h] at hj

namespace Patch
variable (P : Patch G)

def scale (s : I) := 1 + 4 * (s : ℝ) * (2/P.r)
def translate (s : I) (v : Euclid (B 𝕜)) (x : EFin G) (i : B 𝕜) :=
  P.scale s * v i - 4 * s * P.coord x

theorem translate_smul (s : I) (v : Euclid (B 𝕜)) (g : G) (x : EFin G) :
    P.translate s v (g • x) = P.translate s v x := by
  funext i
  rw [translate,translate,coord,coord,od_smul]

theorem translate_zero (v : Euclid (B 𝕜)) (x : EFin G) : P.translate 0 v x = v := by
  funext i
  simp [translate,scale]

theorem translate_active (v : Euclid (B 𝕜)) (x : EFin G)
    (h : ‖P.translate 1 v x‖ < 1/2) : |P.scale 1 * v (.inr ()) / 4 - P.coord x| ≤ 1/8 := by
  have he := lt_of_le_of_lt (norm_le_pi_norm (P.translate 1 v x) (.inr ())) h
  rw [Real.norm_eq_abs,abs_lt,translate,show ((1 : I) : ℝ) = 1 from rfl] at he
  rw [abs_le]
  constructor <;> linarith

theorem translate_outer (s : I) (v : Euclid (B 𝕜)) (x : EFin G)
    (h : 1 ≤ ‖v‖) : 1 ≤ ‖P.translate s v x‖ := by
  have hc : 0 ≤ P.coord x := div_nonneg (od_nonneg _ _) P.pos.le
  have he : P.coord x ≤ 2/P.r :=
    div_le_div_of_nonneg_right ((od_le _ _ (1 : G)).trans (dist1_le_two _ _)) P.pos.le
  have hs : 1 ≤ P.scale s := le_add_of_nonneg_right
    (mul_nonneg (mul_nonneg (by norm_num) s.2.1) (div_nonneg (by norm_num) P.pos.le))
  have hb : ¬ ‖v‖ < 1 := h.not_gt
  rw [pi_norm_lt_iff zero_lt_one] at hb
  push Not at hb
  obtain ⟨i,hi⟩ := hb
  apply le_trans _ (norm_le_pi_norm _ i)
  rw [Real.norm_eq_abs,le_abs] at hi
  rw [Real.norm_eq_abs,le_abs,translate]
  rcases hi with h|h
  · left
    have hi := mul_le_mul_of_nonneg_left h (show 0 ≤ P.scale s by linarith)
    rw [mul_one] at hi
    have hq := mul_le_mul_of_nonneg_left he (show 0 ≤ 4*(s : ℝ) by linarith [s.2.1])
    unfold scale at *
    linarith
  · right
    have hi := mul_le_mul_of_nonneg_left h (show 0 ≤ P.scale s by linarith)
    linarith [mul_nonneg (show 0 ≤ 4*(s : ℝ) by linarith [s.2.1]) hc]

def shift (s : I) (v : Euclid (B 𝕜)) (y : Y 𝕜 G ι) :=
  along y (P.translate s v) (P.translate_smul s v)

theorem cont_shift {Z : Type*} [TopologicalSpace Z] {s : Z → I} {v : Z → Euclid (B 𝕜)}
    {y : Z → Y 𝕜 G ι} (hs : Continuous s) (hv : Continuous v) (hy : Continuous y) :
    Continuous fun z => P.shift (s z) (v z) (y z) := by
  refine cont_along _ hy ?_
  have hc := P.continuous_coord
  unfold translate scale
  fun_prop

end Patch
end Bost.Strict
