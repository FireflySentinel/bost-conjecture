module

public import Bost.Lafforgue.Geometry.Instance
public import Mathlib.Topology.MetricSpace.ProperSpace

@[expose] public noncomputable section

open Set Topology
open scoped Matrix InnerProductSpace Matrix.Norms.Frobenius Bost.Lafforgue.Geometry.Frob

namespace Bost.Lafforgue.SymGroup

open Geometry

variable {ι : Type} [Fintype ι] [DecidableEq ι] (S : SymGroup ι)

private theorem norm_sub_le_distV (x y : S.V) : ‖y-x‖ ≤ S.distV x y := by
  change ‖y-x‖ ≤ pdist (S.valL x) (S.valL y)
  rw [← norm_valL (y-x),map_sub]
  exact norm_sub_le_pdist (valL_symm x) (valL_symm y)

private theorem distV_nonneg (x y : S.V) : 0 ≤ S.distV x y :=
  (norm_nonneg (y-x)).trans (S.norm_sub_le_distV x y)

private theorem sec_smul_line (u : S.V) (s t : ℝ) :
    S.sec (s • u) • (t • u) = (s+t) • u := by
  apply ext_valL
  rw [valL_smul,map_smul,map_smul]
  change act (NormedSpace.exp (S.valL (s • u))) (t • S.valL u) = _
  rw [map_smul]
  exact act_exp_smul (valL_symm u) s t

private theorem exists_strict_midpoint (x y : S.V) (hxy : x ≠ y) :
    ∃ m : S.V, ∃ δ > (0:ℝ), ∀ z : S.V,
      S.distV m z ^ 2 + δ ≤ (S.distV x z ^ 2 + S.distV y z ^ 2)/2 := by
  let a := (S.sec x)⁻¹
  let u := a • y
  let v := (1/2:ℝ) • u
  let g := S.sec ((-1/2:ℝ) • u) * a
  let m := g⁻¹ • (0 : S.V)
  have ha : a • x = (0 : S.V) := by
    have h := inv_smul_smul (S.sec x) (0 : S.V)
    rw [sec_smul_zero] at h
    exact h
  have hx : g • x = -v := by
    change (S.sec ((-1/2:ℝ) • u)*a) • x = _
    rw [mul_smul,ha,sec_smul_zero]
    rw [show (-1/2:ℝ) = -(1/2:ℝ) by norm_num,neg_smul]
  have hy : g • y = v := by
    change (S.sec ((-1/2:ℝ) • u)*a) • y = _
    rw [mul_smul]
    change S.sec ((-1/2:ℝ) • u) • u = v
    have h := S.sec_smul_line u (-1/2) 1
    rw [one_smul,show (-1/2:ℝ)+1 = 1/2 by norm_num] at h
    exact h
  have hv : v ≠ 0 := by
    intro hv
    apply hxy
    apply MulAction.injective g
    change g • x = g • y
    rw [hx,hy,hv,neg_zero]
  refine ⟨m,‖v‖^2,pow_pos (norm_pos_iff.mpr hv) 2,?_⟩
  intro z
  let w := g • z
  have hm : S.distV m z = ‖w‖ := by
    change S.chart.dist m z = ‖w‖
    rw [← S.chart.dist_smul g m z]
    change S.chart.dist (g • (g⁻¹ • (0:S.V))) w = ‖w‖
    rw [smul_inv_smul,S.chart.dist_zero_left]
  have hₓ : ‖w+v‖ ≤ S.distV x z := by
    have h := S.norm_sub_le_distV (g • x) w
    rw [hx,sub_neg_eq_add] at h
    have he : S.distV (g • x) w = S.distV x z := S.chart.dist_smul g x z
    rw [hx] at he
    exact h.trans_eq he
  have hᵧ : ‖w-v‖ ≤ S.distV y z := by
    have h := S.norm_sub_le_distV (g • y) w
    rw [hy] at h
    have he : S.distV (g • y) w = S.distV y z := S.chart.dist_smul g y z
    rw [hy] at he
    exact h.trans_eq he
  have hₓ₂ := (sq_le_sq₀ (norm_nonneg _) (S.distV_nonneg x z)).mpr hₓ
  have hᵧ₂ := (sq_le_sq₀ (norm_nonneg _) (S.distV_nonneg y z)).mpr hᵧ
  rw [norm_add_sq_real] at hₓ₂
  rw [norm_sub_sq_real] at hᵧ₂
  rw [hm]
  linarith

variable (K : Subgroup S.G)

private def orbitDist (x : S.V) (k : K) : ℝ := S.distV x ((k:S.G) • (0:S.V))

private theorem continuous_subgroup_orbit_dist {G Y : Type*} [Group G] [TopologicalSpace G]
    [TopologicalSpace Y] [MulAction G Y] {L : Subgroup G} {d : Y → Y → ℝ}
    (hc : Continuous (fun p : G × Y => p.1 • p.2))
    (hd : Continuous (fun p : Y × Y => d p.1 p.2)) (x y : Y) :
    Continuous (fun k : L => d x ((k:G) • y)) :=
  hd.comp (continuous_const.prodMk (hc.comp (continuous_subtype_val.prodMk continuous_const)))

private theorem continuous_orbitDist (x : S.V) : Continuous (S.orbitDist K x) := by
  have h0 : Continuous (fun p : S.G × S.V => p.1 • p.2) := continuous_smulV
  have hd : Continuous (fun p : S.V × S.V => S.distV p.1 p.2) := continuous_distV
  exact continuous_subgroup_orbit_dist (L:=K) h0 hd x 0

private def orbitRadius (x : S.V) : ℝ := sSup (range (S.orbitDist K x))

private theorem orbitRadius_spec (hK : IsCompact (K : Set S.G)) (x : S.V) :
    (∀ k : K, S.orbitDist K x k ≤ S.orbitRadius K x) ∧
      ∃ k : K, S.orbitDist K x k = S.orbitRadius K x := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hc := S.continuous_orbitDist K x
  have hb := (isCompact_range hc).bddAbove
  obtain ⟨y,⟨k,rfl⟩,hm⟩ := (isCompact_range hc).exists_isMaxOn (range_nonempty _) continuous_id.continuousOn
  refine ⟨fun j => le_csSup hb ⟨j,rfl⟩,⟨k,le_antisymm (le_csSup hb ⟨k,rfl⟩) ?_⟩⟩
  exact csSup_le (range_nonempty _) fun v hv => (isMaxOn_iff.mp hm) v hv

private theorem norm_le_orbitRadius (hK : IsCompact (K : Set S.G)) (x : S.V) :
    ‖x‖ ≤ S.orbitRadius K x := by
  have h := (S.orbitRadius_spec K hK x).1 1
  change S.chart.dist x ((1:S.G) • (0:S.V)) ≤ S.orbitRadius K x at h
  rw [one_smul,S.chart.dist_comm,S.chart.dist_zero_left] at h
  exact h

private theorem orbitRadius_sub_le (hK : IsCompact (K : Set S.G)) (x y : S.V) :
    S.orbitRadius K x-S.orbitRadius K y ≤ S.distV x y := by
  obtain ⟨k,hk⟩ := (S.orbitRadius_spec K hK x).2
  have h := (S.orbitRadius_spec K hK y).1 k
  have ht := S.chart.dist_triangle x y ((k:S.G) • (0:S.V))
  change S.orbitDist K x k ≤ S.distV x y+S.orbitDist K y k at ht
  rw [hk] at ht
  linarith

private theorem continuous_of_abs_sub_le_dist {Y : Type*} [TopologicalSpace Y] {f : Y → ℝ} {d : Y → Y → ℝ}
    (hd : Continuous fun p : Y × Y => d p.1 p.2) (hdiag : ∀ x, d x x = 0)
    (h : ∀ x y, |f x-f y| ≤ d x y) : Continuous f := by
  rw [continuous_iff_continuousAt]
  intro x
  rw [Metric.continuousAt_iff']
  intro ε hε
  have hd' : Continuous (fun y => d y x) := hd.comp (continuous_id.prodMk continuous_const)
  have hx : d x x < ε := (hdiag x).symm ▸ hε
  have hε' : ∀ᶠ y in 𝓝 x, d y x < ε := hd'.continuousAt.eventually (Iio_mem_nhds hx)
  filter_upwards [hε'] with y hy
  rw [Real.dist_eq]
  exact (h y x).trans_lt hy

private theorem continuous_orbitRadius (hK : IsCompact (K : Set S.G)) : Continuous (S.orbitRadius K) := by
  refine continuous_of_abs_sub_le_dist (d:=S.distV) continuous_distV S.chart.dist_self fun x y => ?_
  rw [abs_le]
  have he : S.distV y x = S.distV x y := S.chart.dist_comm y x
  have h₁ := S.orbitRadius_sub_le K hK y x
  rw [he] at h₁
  exact ⟨by linarith,S.orbitRadius_sub_le K hK x y⟩

private theorem orbitRadius_invariant (k : K) (x : S.V) :
    S.orbitRadius K ((k:S.G) • x) = S.orbitRadius K x := by
  unfold orbitRadius
  congr 1
  have h (j : K) : S.orbitDist K ((k:S.G) • x) (k*j) = S.orbitDist K x j := by
    change S.chart.dist ((k:S.G) • x) (((k:S.G)*(j:S.G)) • (0:S.V)) =
      S.chart.dist x ((j:S.G) • (0:S.V))
    rw [mul_smul,S.chart.dist_smul]
  ext t
  constructor
  · rintro ⟨j,rfl⟩
    refine ⟨k⁻¹*j,?_⟩
    rw [← h,mul_inv_cancel_left]
  · rintro ⟨j,rfl⟩
    exact ⟨k*j,h j⟩

private theorem exists_isMin_orbitRadius (hK : IsCompact (K : Set S.G)) :
    ∃ x : S.V, ∀ y : S.V, S.orbitRadius K x ≤ S.orbitRadius K y := by
  let R := S.orbitRadius K 0
  have hR : 0 ≤ R := (norm_nonneg (0:S.V)).trans (S.norm_le_orbitRadius K hK 0)
  let D := Metric.closedBall (0:S.V) R
  have h0 : (0:S.V) ∈ D := Metric.mem_closedBall_self hR
  obtain ⟨x,hx,hm⟩ := (isCompact_closedBall (0:S.V) R).exists_isMinOn ⟨0,h0⟩
    (S.continuous_orbitRadius K hK).continuousOn
  refine ⟨x,fun y => ?_⟩
  by_cases hy : y ∈ D
  · exact isMinOn_iff.mp hm y hy
  · have h : R < ‖y‖ := by
      simpa only [D,Metric.mem_closedBall,dist_zero_right,not_le] using hy
    exact (isMinOn_iff.mp hm 0 h0).trans (h.le.trans (S.norm_le_orbitRadius K hK y))

theorem compactSubgroup_exists_fixedPoint (hK : IsCompact (K : Set S.G)) :
    ∃ x : S.V, ∀ k : K, (k:S.G) • x = x := by
  obtain ⟨x,hx⟩ := S.exists_isMin_orbitRadius K hK
  refine ⟨x,fun k => ?_⟩
  by_contra h
  let y := (k:S.G) • x
  have hy : S.orbitRadius K y = S.orbitRadius K x := S.orbitRadius_invariant K k x
  obtain ⟨m,δ,hδ,hm⟩ := S.exists_strict_midpoint y x h
  obtain ⟨j,hj⟩ := (S.orbitRadius_spec K hK m).2
  let z := (j:S.G) • (0:S.V)
  have hmx : S.orbitRadius K x ≤ S.distV m z := (hx m).trans_eq hj.symm
  have hxz : S.distV x z ≤ S.orbitRadius K x := (S.orbitRadius_spec K hK x).1 j
  have hyz : S.distV y z ≤ S.orbitRadius K x := ((S.orbitRadius_spec K hK y).1 j).trans_eq hy
  have hR := (S.distV_nonneg x z).trans hxz
  have h₁ := (sq_le_sq₀ hR (S.distV_nonneg m z)).mpr hmx
  have h₂ := (sq_le_sq₀ (S.distV_nonneg x z) hR).mpr hxz
  have h₃ := (sq_le_sq₀ (S.distV_nonneg y z) hR).mpr hyz
  have h₄ := hm z
  linarith

end Bost.Lafforgue.SymGroup
