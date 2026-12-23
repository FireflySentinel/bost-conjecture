module

public import Bost.Strict.Patch

@[expose] public section

open scoped unitInterval Topology
noncomputable section
namespace Bost.Strict
variable {𝕜 : Type} [RCLike 𝕜] {G : Type*} [Group G]
    {X : Type*} [TopologicalSpace X] [MulAction G X] {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {V W : Type} [TopologicalSpace V] [TopologicalSpace W]

open EFin

def gate (u : ℝ) := Spec.clip (2 - 4*u)
theorem gate_zero {u : ℝ} (h : 5/8 ≤ u) : gate u = 0 := Subtype.ext (ramp_of_le (by linarith))
theorem gate_one {u : ℝ} (h : u ≤ 3/8) : gate u = 1 := Subtype.ext (ramp_of_ge (by linarith))

namespace Patch
variable (P : Patch G)
def apply (t : ℝ) (x y : EFin G) :=
  EFin.mix (gate (max t (P.coord x - 1/8))) y (P.center x)

theorem idle {x : EFin G} (h : 3/4 ≤ P.coord x) (t : ℝ) (y : EFin G) : P.apply t x y = y := by
  rw [apply,gate_zero (le_max_of_le_right (by linarith)),EFin.mix_zero]

theorem cont_apply : Continuous fun z : ℝ × EFin G × EFin G => P.apply z.1 z.2.1 z.2.2 := by
  apply continuous_iff_continuousAt.mpr
  intro z
  have hc := P.continuous_coord.comp (continuous_fst.comp (continuous_snd (X := ℝ) (Y := EFin G × EFin G)))
  by_cases h : P.coord z.2.1 < 1
  · have hg : Continuous fun z : ℝ × EFin G × EFin G => gate (max z.1 (P.coord z.2.1 - 1/8)) := by
      unfold gate
      exact Spec.continuous_clip.comp (continuous_const.sub (continuous_const.mul
        (continuous_fst.max (hc.sub continuous_const))))
    have hm : Continuous fun z : I × EFin G × EFin G => EFin.mix z.1 z.2.1 z.2.2 :=
      EFin.continuous_mix continuous_fst continuous_snd.fst continuous_snd.snd
    have hc' : ContinuousAt (fun u : ℝ × EFin G × EFin G => P.center u.2.1) z :=
      (P.center_cont h).comp (f := fun u : ℝ × EFin G × EFin G => u.2.1)
        continuous_snd.fst.continuousAt
    have hd : ContinuousAt (fun u : ℝ × EFin G × EFin G =>
        (gate (max u.1 (P.coord u.2.1 - 1/8)),u.2.2,P.center u.2.1)) z :=
      hg.continuousAt.prodMk_nhds (continuous_snd.snd.continuousAt.prodMk_nhds hc')
    exact hm.continuousAt.comp (f := fun u : ℝ × EFin G × EFin G =>
        (gate (max u.1 (P.coord u.2.1 - 1/8)),u.2.2,P.center u.2.1)) hd
  · apply (continuous_snd.snd.continuousAt (x := z)).congr
    filter_upwards [hc.continuousAt.eventually (lt_mem_nhds (by linarith : 3/4 < P.coord z.2.1))]
      with u hu
    exact (P.idle hu.le _ _).symm

theorem smul (g : G) (x y : EFin G) (t : ℝ) : P.apply t (g • x) (g • y) = g • P.apply t x y := by
  have e : P.coord (g • x) = P.coord x := by rw [coord,coord,od_smul]
  by_cases h : P.coord x < 1
  · have hc := P.aligned (e.trans_lt h) h g (by simpa using P.pos)
    rw [apply,apply,e,hc,EFin.smul_mix]
  · rw [P.idle (by linarith : 3/4 ≤ P.coord (g • x)),P.idle (by linarith : 3/4 ≤ P.coord x)]

theorem eq_of_active {t : ℝ} {x : EFin G} (hx : |t-P.coord x| ≤ 1/8) (y : EFin G) :
    P.apply t x y = EFin.mix (gate t) y (P.center x) := by
  rw [abs_le] at hx
  rw [apply,max_eq_left (by linarith)]

theorem match_of_active {t : ℝ} {x y u v : EFin G}
    (hx : |t-P.coord x| ≤ 1/8) (hy : |t-P.coord y| ≤ 1/8)
    (g : G) (hd : dist1 x (g • y) < P.r) (h : u = g • v ∨ P.coord x < 1/4) :
    P.apply t x u = g • P.apply t y v := by
  rw [P.eq_of_active hx,P.eq_of_active hy,EFin.smul_mix]
  rw [abs_le] at hx hy
  by_cases ht : 5/8 ≤ t
  · rw [gate_zero ht,EFin.mix_zero,EFin.mix_zero]
    exact h.resolve_right (by linarith)
  · rw [P.aligned (by linarith : P.coord x < 1) (by linarith : P.coord y < 1) g hd]
    rcases h with h|h
    · rw [h]
    · rw [gate_one (by linarith : t ≤ 3/8),EFin.mix_one,EFin.mix_one]

end Patch
end Bost.Strict
