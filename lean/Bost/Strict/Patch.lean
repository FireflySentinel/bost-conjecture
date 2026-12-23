module

public import Bost.Strict.Distance

@[expose] public section

open scoped unitInterval Topology
noncomputable section
namespace Bost.Strict
variable {𝕜 : Type} [RCLike 𝕜] {G : Type*} [Group G]
    {X : Type*} [TopologicalSpace X] [MulAction G X] {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {V W : Type} [TopologicalSpace V] [TopologicalSpace W]

open EFin

structure Patch (G : Type*) [Group G] where
  c : EFin G
  r : ℝ
  pos : 0 < r
  sep : ∀ g : G, dist1 c (g • c) < 4*r → g • c = c

namespace Patch
variable (P : Patch G)

def coord (x : EFin G) := od x P.c / P.r
theorem continuous_coord : Continuous P.coord := (continuous_od _).div_const _

theorem near {x : EFin G} (h : P.coord x < 1) : ∃ g : G, dist1 x (g • P.c) < P.r :=
  od_lt (by simpa using (div_lt_iff₀ P.pos).mp h)

def choose (x : EFin G) := if h : P.coord x < 1 then (P.near h).choose else (1 : G)
def center (x : EFin G) := P.choose x • P.c

theorem center_near {x : EFin G} (h : P.coord x < 1) : dist1 x (P.center x) < P.r := by
  unfold center choose
  rw [dite_eq_left h]
  exact (P.near h).choose_spec

theorem aligned {x y : EFin G} (hx : P.coord x < 1) (hy : P.coord y < 1)
    (g : G) (h : dist1 x (g • y) < P.r) : P.center x = g • P.center y := by
  have h1 := P.center_near hx
  rw [dist1_comm] at h1
  have h2 := P.center_near hy
  have he : dist1 (P.center x) (g • P.center y) < 4 * P.r := by
    have e := dist1_triangle (P.center x) x (g • P.center y)
    have e' := dist1_triangle x (g • y) (g • P.center y)
    rw [dist1_smul] at e'
    linarith [P.pos]
  unfold center at *
  have he' : dist1 P.c (((P.choose x)⁻¹ * (g * P.choose y)) • P.c) < 4 * P.r := by
    rw [mul_smul,mul_smul,← dist1_smul (P.choose x),smul_inv_smul]
    exact he
  have hh := P.sep _ he'
  rw [mul_smul,mul_smul,inv_smul_eq_iff] at hh
  exact hh.symm

theorem center_cont {x : EFin G} (hx : P.coord x < 1) : ContinuousAt P.center x := by
  apply (continuousAt_const (y := P.center x)).congr
  filter_upwards [P.continuous_coord.continuousAt.eventually (gt_mem_nhds hx),
    (continuous_dist1 continuous_const continuous_id).continuousAt
      (x := x) |>.eventually (gt_mem_nhds (by simpa using P.pos : dist1 x x < P.r))]
      with y hy h
  simpa using P.aligned hx hy 1 (by simpa using h)
end Patch
end Bost.Strict
