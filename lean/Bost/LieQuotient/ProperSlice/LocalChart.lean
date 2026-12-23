module

public import Bost.LieQuotient.ProperSlice.Coordinates

@[expose] public noncomputable section

open Set Filter Topology

namespace Bost.LieQuotient.Gleason.Chart

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] {d : ℕ} (Φ : Chart G d) (N : GleasonNorm G)

local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "e" => Φ.exponential

structure ExpEstimates where
  r : ℝ
  a : ℝ
  b : ℝ
  c : ℝ
  hr : 0 < r
  ha : 0 < a
  hb : 0 < b
  hc : 0 < c
  small : ∀ v : E, ‖v‖ ≤ r → a*‖v‖ ≤ N.nrm (e v) ∧ N.supN (Φ.parameter v) ≤ b*‖v‖
  product : ∀ v w : E, ‖v‖ ≤ r → ‖w‖ ≤ r →
    N.d (e (v+w)) (e v*e w) ≤ c*‖v‖*‖w‖

theorem nonempty_expEstimates : Nonempty (ExpEstimates Φ N) := by
  obtain ⟨r,hr,a,ha,b,hb,hlin⟩ := Φ.exists_exp_linear_bounds N
  obtain ⟨ε,hε,M,hM,hprod⟩ := OneParam.exists_trotter_bound N
  let R := min r (ε/b)
  have hR : 0 < R := lt_min hr (div_pos hε hb)
  have hsmall (v : E) (hv : ‖v‖ ≤ R) : N.supN (Φ.parameter v) ≤ ε := by
    refine (hlin v (hv.trans (min_le_left _ _))).2.trans ?_
    have h := (le_div_iff₀ hb).mp (hv.trans (min_le_right _ _))
    simpa only [mul_comm] using h
  refine ⟨⟨R,a,b,M*b*b,hR,ha,hb,by positivity,
    fun v hv => hlin v (hv.trans (min_le_left _ _)),fun v w hv hw => ?_⟩⟩
  have ht : (1:ℝ)∈Icc (-1:ℝ) 1 := by norm_num
  have hh := hprod (Φ.parameter v) (Φ.parameter w) (hsmall v hv) (hsmall w hw) 1 ht 1 (by norm_num)
  rw [← Φ.parameter_add] at hh
  norm_num only [Nat.cast_one,div_one,pow_one] at hh
  change N.d (e (v+w)) (e v*e w) ≤ _ at hh
  have h1 := (hlin v (hv.trans (min_le_left _ _))).2
  have h2 := (hlin w (hw.trans (min_le_left _ _))).2
  exact hh.trans ((mul_le_mul (mul_le_mul_of_nonneg_left h1 hM.le) h2 (N.supN_nonneg _) (by positivity)).trans_eq (by ring))

namespace ExpEstimates

variable {Φ N} (D : ExpEstimates Φ N)

def radius : ℝ := min (D.r/2) (D.a/(2*D.c))

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] in
theorem radius_pos : 0 < D.radius := lt_min (half_pos D.hr) (div_pos D.ha (mul_pos two_pos D.hc))

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] in
theorem radius_le : D.radius ≤ D.r/2 := min_le_left _ _

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] in
theorem radius_error : D.c*D.radius ≤ D.a/2 := by
  have h := min_le_right (D.r/2) (D.a/(2*D.c))
  rw [le_div_iff₀ (mul_pos two_pos D.hc)] at h
  change D.radius*(2*D.c) ≤ D.a at h
  linarith

omit [LocallyCompactSpace G] [T2Space G] in
theorem distance_compare (v w : E) (hv : ‖v‖ ≤ D.radius) (hw : ‖w‖ ≤ D.radius) :
    (D.a/2)*‖w-v‖ ≤ N.d (e v) (e w) ∧
      N.d (e v) (e w) ≤ (D.b+D.a/2)*‖w-v‖ := by
  let z := w-v
  have hz : ‖z‖ ≤ D.r := by
    refine (norm_sub_le _ _).trans ?_
    linarith [D.radius_le]
  have hv' : ‖v‖≤D.r := by linarith [D.hr,D.radius_le]
  have he : v+z=w := by dsimp only [z]; abel
  have hp := D.product v z hv' hz
  rw [he] at hp
  have hdist : N.d (e v) (e v*e z)=N.nrm (e z) := by
    calc
      _ = N.d (e v*1) (e v*e z) := by rw [mul_one]
      _ = N.d 1 (e z) := N.d_mul_left _ _ _
      _ = _ := N.d_one_left _
  have htri₁ := N.d_triangle (e v) (e w) (e v*e z)
  have htri₂ := N.d_triangle (e v) (e v*e z) (e w)
  rw [hdist] at htri₁ htri₂
  rw [N.d_comm (e v*e z) (e w)] at htri₂
  have hlo := (D.small z hz).1
  have hup := (N.nrm_le_supN (Φ.parameter z) (by norm_num : (1:ℝ)∈Icc (-1:ℝ) 1)).trans (D.small z hz).2
  change N.nrm (e z) ≤ D.b*‖z‖ at hup
  have hE : D.c*‖v‖*‖z‖ ≤ D.a/2*‖z‖ :=
    mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hv D.hc.le).trans D.radius_error) (norm_nonneg _)
  change (D.a/2)*‖z‖ ≤ _ ∧ _ ≤ _
  constructor <;> linarith

def domain : Set G := Φ.exponential '' Metric.closedBall (0:E) D.radius

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] in
theorem domain_mem_nhds : D.domain ∈ 𝓝 (1:G) := by
  have h := Φ.mem_nhds (⊤ : Subgroup G) isClosed_univ
    (Metric.closedBall (0:E) D.radius) (Metric.closedBall_mem_nhds 0 D.radius_pos)
  have hs : {v : E | ∀ t, Φ.Φ v t ∈ (⊤ : Subgroup G)} = univ := by ext; simp
  rw [hs,inter_univ,Subgroup.coe_top,nhdsWithin_univ] at h
  exact h

open Classical in
def log (g : G) : E :=
  if h : g∈D.domain then Classical.choose h else 0

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] in
theorem log_mem {g : G} (hg : g∈D.domain) : ‖D.log g‖ ≤ D.radius := by
  unfold log
  rw [dite_eq_left hg]
  have h := (Classical.choose_spec hg).1
  rwa [Metric.mem_closedBall,dist_zero_right] at h

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] in
theorem exp_log {g : G} (hg : g∈D.domain) : e (D.log g)=g := by
  unfold log
  rw [dite_eq_left hg]
  exact (Classical.choose_spec hg).2

omit [LocallyCompactSpace G] [T2Space G] in
theorem log_exp {v : E} (hv : ‖v‖ ≤ D.radius) : D.log (e v)=v := by
  have hg : e v∈D.domain := ⟨v,by rwa [Metric.mem_closedBall,dist_zero_right],rfl⟩
  have hd := (D.distance_compare (D.log (e v)) v (D.log_mem hg) hv).1
  rw [D.exp_log hg,N.d_self] at hd
  have hn : ‖v-D.log (e v)‖=0 := by
    apply le_antisymm _ (norm_nonneg _)
    exact nonpos_of_mul_nonpos_right hd (half_pos D.ha)
  exact (sub_eq_zero.mp (norm_eq_zero.mp hn)).symm

omit [LocallyCompactSpace G] [T2Space G] in
theorem log_distance {g h : G} (hg : g∈D.domain) (hh : h∈D.domain) :
    ‖D.log h-D.log g‖ ≤ (2/D.a)*N.d g h := by
  have hd := (D.distance_compare (D.log g) (D.log h) (D.log_mem hg) (D.log_mem hh)).1
  rw [D.exp_log hg,D.exp_log hh] at hd
  rw [div_mul_eq_mul_div,le_div_iff₀ D.ha]
  linarith

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] in
theorem exists_domain_ball : ∃ ε > 0, ∀ g : G, N.nrm g ≤ ε → g∈D.domain := by
  obtain ⟨ε,hε,hb⟩ := N.hasBasis.mem_iff.mp D.domain_mem_nhds
  exact ⟨ε/2,by positivity,fun g hg => hb (show N.nrm g<ε by linarith)⟩

omit [LocallyCompactSpace G] [T2Space G] in
theorem log_norm {g : G} (hg : g∈D.domain) :
    ‖D.log g‖ ≤ (2/D.a)*N.nrm g := by
  have h1 : (1:G)∈D.domain := ⟨0,by rw [Metric.mem_closedBall,dist_self]; exact D.radius_pos.le,Φ.exponential_zero⟩
  have h0 : D.log 1=0 := by
    rw [← Φ.exponential_zero,D.log_exp (by simp [D.radius_pos.le])]
  simpa only [h0,sub_zero,N.d_one_left] using D.log_distance h1 hg

omit [LocallyCompactSpace G] [T2Space G] in
theorem log_product_error {v w : E} (hv : ‖v‖ ≤ D.radius) (hw : ‖w‖≤D.radius)
    (hs : ‖v+w‖≤D.radius) (hp : e v*e w∈D.domain) :
    ‖D.log (e v*e w)-(v+w)‖ ≤ ((2/D.a)*D.c)*‖v‖*‖w‖ := by
  have hsum : e (v+w)∈D.domain := ⟨v+w,by rwa [Metric.mem_closedBall,dist_zero_right],rfl⟩
  have hd := D.log_distance hsum hp
  rw [D.log_exp hs] at hd
  exact hd.trans ((mul_le_mul_of_nonneg_left (D.product v w
    (by linarith [D.radius_le,D.hr]) (by linarith [D.radius_le,D.hr])) (div_nonneg (by norm_num) D.ha.le)).trans_eq (by ring))

end ExpEstimates
end Bost.LieQuotient.Gleason.Chart
