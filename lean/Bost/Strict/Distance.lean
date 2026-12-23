module

public import Bost.Spec

@[expose] public section

open scoped unitInterval Topology
noncomputable section
namespace Bost.Strict
variable {𝕜 : Type} [RCLike 𝕜] {G : Type*} [Group G]
    {X : Type*} [TopologicalSpace X] [MulAction G X] {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {V W : Type} [TopologicalSpace V] [TopologicalSpace W]

open EFin

def od (x y : EFin G) := ⨅ g : G, dist1 x (g • y)

theorem od_le (x y : EFin G) (g : G) : od x y ≤ dist1 x (g • y) :=
  ciInf_le (show BddBelow _ from ⟨0,by rintro _ ⟨k,rfl⟩; exact dist1_nonneg _ _⟩) _

theorem od_nonneg (x y : EFin G) : 0 ≤ od x y := le_ciInf fun _ => dist1_nonneg _ _

theorem od_lt {x y : EFin G} {r : ℝ} (h : od x y < r) : ∃ g : G, dist1 x (g • y) < r := by
  by_contra! hn
  exact h.not_ge (le_ciInf hn)

@[simp] theorem od_self (x : EFin G) : od x x = 0 :=
  le_antisymm (by simpa using od_le x x 1) (od_nonneg x x)

theorem od_smul (x y : EFin G) (g : G) : od (g • x) y = od x y := by
  apply le_antisymm
  · apply le_ciInf
    intro k
    simpa only [mul_smul,dist1_smul] using od_le (g • x) y (g*k)
  · apply le_ciInf
    intro k
    simpa only [mul_smul,smul_inv_smul] using
      (od_le x y (g⁻¹*k)).trans_eq (dist1_smul g x ((g⁻¹*k) • y)).symm

theorem od_lip (x y z : EFin G) : od x z ≤ dist1 x y + od y z := by
  rw [← sub_le_iff_le_add']
  apply le_ciInf
  intro k
  rw [sub_le_iff_le_add']
  exact (od_le _ _ _).trans (dist1_triangle _ _ _)

theorem continuous_od (y : EFin G) : Continuous (fun x => od x y) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [(continuous_dist1 continuous_id (continuous_const (y := x))).continuousAt
    (x := x) |>.eventually (gt_mem_nhds (by simpa using hε : dist1 x x < ε))] with z hz
  change dist1 z x < ε at hz
  rw [Real.dist_eq,abs_lt]
  have e := od_lip x z y
  rw [dist1_comm x z] at e
  constructor <;> linarith [od_lip z x y]

omit [Group G] in
theorem dist1_sep {x y : EFin G} (e : x ≠ y) : 0 < dist1 x y := by
  by_contra! h
  exact e (EFin.ext fun g => sub_eq_zero.mp (abs_nonpos_iff.mp ((abs_sub_le_dist1 x y g).trans h)))

theorem isolated (x : EFin G) : ∃ r : ℝ, 0 < r ∧
    ∀ g : G, dist1 x (g • x) < r → g • x = x := by
  classical
  obtain ⟨u,hu⟩ := x.exists_pos
  let F := x.finite_supp.toFinset
  let d := fun v : G => if (u*v⁻¹) • x = x then (1 : ℝ) else dist1 x ((u*v⁻¹) • x)
  have hd : ∀ v, 0 < d v := by
    intro v
    unfold d
    split
    · norm_num
    · exact dist1_sep (Ne.symm (by assumption))
  obtain ⟨v,hv,hm⟩ := F.exists_min_image d ⟨u,by simpa [F,Function.mem_support] using hu.ne'⟩
  refine ⟨min (x.val u) (d v),lt_min hu (hd _),fun g hg => ?_⟩
  obtain ⟨h1,h2⟩ := lt_min_iff.mp hg
  have hv' : g⁻¹*u ∈ F := by
    have he := (abs_le.mp (abs_sub_le_dist1 x (g • x) u)).2
    rw [EFin.smul_apply] at he
    simp only [F,Set.Finite.mem_toFinset,Function.mem_support]
    linarith
  have e := hm _ hv'
  by_contra h
  simp only [d,mul_inv_rev,mul_inv_cancel_left,inv_inv,ite_eq_right h] at e
  exact h2.not_ge e
end Bost.Strict
