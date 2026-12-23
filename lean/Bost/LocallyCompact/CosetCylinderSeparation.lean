module

public import Bost.LocallyCompact.CosetCylinder
public import Mathlib.Topology.Order.Real

@[expose] public section

noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology

namespace Bost.LocallyCompact

def rationalCylinderBump (q r : ℚ) : ℝ → ℝ :=
  if h : 0 < (r:ℝ) then (⟨(r:ℝ)/2,(r:ℝ),by positivity,by linarith⟩ : ContDiffBump (q:ℝ)) else 0

theorem contDiff_rationalCylinderBump (q r : ℚ) : ContDiff ℝ ∞ (rationalCylinderBump q r) := by
  unfold rationalCylinderBump
  split
  · exact ContDiffBump.contDiff _
  · exact contDiff_const

theorem exists_rationalCylinderBump_support {U : Set ℝ} (hU : IsOpen U) (h : U.Nonempty) :
    ∃ q r : ℚ, tsupport (rationalCylinderBump q r) ⊆ U ∧ 0 < ∫ t, rationalCylinderBump q r t := by
  obtain ⟨z,hz⟩ := h
  obtain ⟨ε,hε,hsub⟩ := Metric.isOpen_iff.mp hU z hz
  obtain ⟨q,hq₁,hq₂⟩ := exists_rat_btwn (show z-ε/2 < z+ε/2 by linarith)
  obtain ⟨r,hr,hε'⟩ := exists_rat_btwn (show (0:ℝ) < ε/2 by positivity)
  let f : ContDiffBump (q:ℝ) := ⟨(r:ℝ)/2,(r:ℝ),by positivity,by linarith⟩
  have he : rationalCylinderBump q r = f := by rw [rationalCylinderBump,dite_eq_left hr]
  refine ⟨q,r,?_ ,?_⟩
  · rw [he,f.tsupport_eq]
    intro t ht
    apply hsub
    apply Metric.mem_ball.mpr
    have ht' : dist t (q:ℝ) ≤ (r:ℝ) := Metric.mem_closedBall.mp ht
    have hq : dist (q:ℝ) z < ε/2 := by rw [Real.dist_eq,abs_lt]; constructor <;> linarith
    exact (dist_triangle t (q:ℝ) z).trans_lt (by linarith)
  · rw [he]
    exact integral_pos_of_integrable_nonneg_nonzero (x := (q:ℝ)) f.continuous
      (f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport)
      (fun _ => f.nonneg) (ne_of_gt (by rw [f.one_of_mem_closedBall (Metric.mem_closedBall_self (by positivity))]; norm_num))

variable {L L' J : Type*} [Fintype L] [Fintype L'] [Fintype J]

omit [Fintype J] in
theorem eventually_stepChart_eq (b : J → ℝ) (jump : L → J → ℝ) (v : L → ℝ) (j : J)
    {z : ℝ} (hz : ∀ i, v i ≠ z) : ∀ᶠ s in 𝓝 z, stepChart b jump v s j = stepChart b jump v z j := by
  classical
  have hi (i : L) : ∀ᶠ s in 𝓝 z, (v i ≤ s) = (v i ≤ z) := by
    rcases lt_or_gt_of_ne (hz i) with h | h
    · filter_upwards [lt_mem_nhds h] with s hs
      simp [h.le,hs.le]
    · filter_upwards [gt_mem_nhds h] with s hs
      simp [h.not_ge,hs.not_ge]
  filter_upwards [Filter.eventually_all.mpr hi] with s hs
  simp only [stepChart,hs]

omit [Fintype J] in
theorem exists_rationalCylinderTest_ne (b b' : J → ℝ) (jumps : L → J → ℝ) (jumps' : L' → J → ℝ)
    (v : L → ℝ) (v' : L' → ℝ) (j : J) {a b₀ z : ℝ} (hz : z ∈ Ioo a b₀)
    (hv : ∀ i, v i ≠ z) (hv' : ∀ i, v' i ≠ z)
    (h : stepChart b jumps v z j ≠ stepChart b' jumps' v' z j) :
    ∃ q r : ℚ, Function.support (rationalCylinderBump q r) ⊆ Ioo a b₀ ∧
      cylinderTest (rationalCylinderBump q r) b jumps v j ≠
        cylinderTest (rationalCylinderBump q r) b' jumps' v' j := by
  have hU : ∀ᶠ t in 𝓝 z, t ∈ Ioo a b₀ ∧ stepChart b jumps v t j = stepChart b jumps v z j ∧
      stepChart b' jumps' v' t j = stepChart b' jumps' v' z j := by
    filter_upwards [isOpen_Ioo.mem_nhds hz,eventually_stepChart_eq b jumps v j hv,
      eventually_stepChart_eq b' jumps' v' j hv'] with t h₁ h₂ h₃
    exact ⟨h₁,h₂,h₃⟩
  obtain ⟨U,hsub,hopen,hzU⟩ := mem_nhds_iff.mp hU
  obtain ⟨q,r,hs,hI⟩ := exists_rationalCylinderBump_support hopen ⟨z,hzU⟩
  replace hs := (subset_tsupport _).trans hs
  let φ := rationalCylinderBump q r
  have he (t : ℝ) : φ t * stepChart b jumps v t j = φ t * stepChart b jumps v z j := by
    by_cases ht : t ∈ Function.support φ
    · rw [(hsub (hs ht)).2.1]
    · simp [Function.notMem_support.mp ht]
  have he' (t : ℝ) : φ t * stepChart b' jumps' v' t j = φ t * stepChart b' jumps' v' z j := by
    by_cases ht : t ∈ Function.support φ
    · rw [(hsub (hs ht)).2.2]
    · simp [Function.notMem_support.mp ht]
  refine ⟨q,r,fun t ht => (hsub (hs ht)).1,?_⟩
  change cylinderTest φ b jumps v j ≠ cylinderTest φ b' jumps' v' j
  unfold cylinderTest
  rw [integral_congr_ae (ae_of_all _ he),integral_congr_ae (ae_of_all _ he'),integral_mul_const,integral_mul_const]
  exact fun e => h (mul_left_cancel₀ hI.ne' e)

omit [Fintype J] in
private theorem exists_stepChart_ne_of_first_cut_lt {n : ℕ}
    (b : J → ℝ) (jumps : Fin n → J → ℝ) {v w : Fin n → ℝ}
    (hv : StrictMono v) (hw : StrictMono w) {a b₀ : ℝ} (hvo : ∀ i, v i ∈ Ioo a b₀)
    (i : Fin n) (hbefore : ∀ k < i, v k = w k) (hfirst : v i < w i) {j : J} (hj : jumps i j ≠ 0) :
    ∃ z ∈ Ioo a b₀, (∀ k, v k ≠ z) ∧ (∀ k, w k ≠ z) ∧ stepChart b jumps v z j ≠ stepChart b jumps w z j := by
  classical
  have hlater (k : Fin n) : ∀ᶠ z in 𝓝 (v i), i < k → z < v k := by
    by_cases hk : i < k
    · exact (gt_mem_nhds (hv hk)).mono fun _ h _ => h
    · exact Filter.Eventually.of_forall fun _ h => (hk h).elim
  have hnear : ∀ᶠ z in 𝓝 (v i), z ∈ Ioo a b₀ ∧ z < w i ∧ ∀ k, i < k → z < v k := by
    filter_upwards [isOpen_Ioo.mem_nhds (hvo i),gt_mem_nhds hfirst,Filter.eventually_all.mpr hlater] with z h₁ h₂ h₃
    exact ⟨h₁,h₂,h₃⟩
  obtain ⟨U,hsub,hU,hiU⟩ := mem_nhds_iff.mp hnear
  obtain ⟨δ,hδ,hB⟩ := Metric.isOpen_iff.mp hU (v i) hiU
  let z := v i+δ/2
  have hzi : v i < z := by dsimp [z]; linarith
  have hz : z ∈ U := hB (by rw [Metric.mem_ball,Real.dist_eq]; dsimp [z]; rw [add_sub_cancel_left,abs_of_pos (by positivity)]; linarith)
  obtain ⟨hzo,hzw,hzv⟩ := hsub hz
  have hnv (k : Fin n) : v k ≠ z := by
    rcases lt_or_ge i k with hk|hk
    · exact (hzv k hk).ne'
    · exact ((hv.monotone hk).trans_lt hzi).ne
  have hnw (k : Fin n) : w k ≠ z := by
    rcases lt_or_ge k i with hk|hk
    · rw [← hbefore k hk]
      exact hnv k
    · exact (hzw.trans_le (hw.monotone hk)).ne'
  refine ⟨z,hzo,hnv,hnw,?_⟩
  let f := fun k : Fin n => if v k ≤ z then jumps k j else 0
  let g := fun k : Fin n => if w k ≤ z then jumps k j else 0
  have he : (∑ k ∈ Finset.univ.erase i, f k) = ∑ k ∈ Finset.univ.erase i, g k := by
    refine Finset.sum_congr rfl fun k hk => ?_
    rcases lt_or_gt_of_ne (Finset.mem_erase.mp hk).1 with hk|hk
    · simp only [f,g,hbefore k hk]
    · simp only [f,g,(hzv k hk).not_ge,(hzw.trans (hw hk)).not_ge,ite_false]
  change b j+(∑ k, f k) ≠ b j+(∑ k, g k)
  rw [← Finset.sum_erase_add (s := Finset.univ) f (Finset.mem_univ i),
    ← Finset.sum_erase_add (s := Finset.univ) g (Finset.mem_univ i),he]
  intro heq
  have hh := add_left_cancel (add_left_cancel heq)
  exact hj (by simpa only [f,g,hzi.le,hzw.not_ge,ite_true,ite_false] using hh)

omit [Fintype J] in
theorem eq_of_rationalCylinderTest_eq {n : ℕ} (b : J → ℝ) (jumps : Fin n → J → ℝ)
    (hjump : ∀ i, ∃ j, jumps i j ≠ 0) {v w : Fin n → ℝ} (hv : StrictMono v) (hw : StrictMono w)
    {a b₀ : ℝ} (hvo : ∀ i, v i ∈ Ioo a b₀) (hwo : ∀ i, w i ∈ Ioo a b₀)
    (h : ∀ q r j, Function.support (rationalCylinderBump q r) ⊆ Ioo a b₀ →
      cylinderTest (rationalCylinderBump q r) b jumps v j = cylinderTest (rationalCylinderBump q r) b jumps w j) :
    v = w := by
  classical
  by_contra hn
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
  have hne : ∃ m : ℕ, ∃ hm : m < n, v ⟨m,hm⟩ ≠ w ⟨m,hm⟩ := ⟨i.val,i.isLt,hi⟩
  obtain ⟨hm,hi₀⟩ := Nat.find_spec hne
  let k : Fin n := ⟨Nat.find hne,hm⟩
  have hbef (j : Fin n) (hj : j < k) : v j = w j := by
    by_contra hj₀
    exact Nat.find_min hne (show j.val < Nat.find hne from hj) ⟨j.isLt,hj₀⟩
  obtain ⟨j,hj⟩ := hjump k
  rcases lt_or_gt_of_ne hi₀ with hlt|hlt
  · obtain ⟨z,hz,hzv,hzw,hneq⟩ := exists_stepChart_ne_of_first_cut_lt b jumps hv hw hvo k hbef hlt hj
    obtain ⟨q,r,hs,hn⟩ := exists_rationalCylinderTest_ne b b jumps jumps v w j hz hzv hzw hneq
    exact hn (h q r j hs)
  · obtain ⟨z,hz,hzw,hzv,hneq⟩ := exists_stepChart_ne_of_first_cut_lt b jumps hw hv hwo k
      (fun j e => (hbef j e).symm) hlt hj
    obtain ⟨q,r,hs,hn⟩ := exists_rationalCylinderTest_ne b b jumps jumps w v j hz hzw hzv hneq
    exact hn ((h q r j hs).symm)

end Bost.LocallyCompact
