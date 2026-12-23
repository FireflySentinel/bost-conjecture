module

public import Bost.Lafforgue.Poincare.EquivariantInterpolationBox

@[expose] public section

open Set Filter Topology MeasureTheory ContinuousLinearMap
open scoped ENNReal

namespace Bost.Lafforgue

set_option backward.isDefEq.respectTransparency false

def interpBox (o : ℝ × ℝ) (δ : ℝ) : Set (ℝ × ℝ) := {x | |x.1-o.1| ≤ δ ∧ |x.2-o.2| ≤ δ}

def interpCorner (o : ℝ × ℝ) (δ : ℝ) (i j : Bool) : ℝ × ℝ :=
  (o.1+(if i then δ else -δ),o.2+(if j then δ else -δ))

theorem interpCorner_mem_box (o : ℝ × ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (i j : Bool) :
    interpCorner o δ i j ∈ interpBox o δ := by
  cases i <;> cases j <;> simp [interpCorner,interpBox,abs_of_nonneg hδ]

theorem interpBox_mem_nhds (o : ℝ × ℝ) {δ : ℝ} (hδ : 0 < δ) : interpBox o δ ∈ 𝓝 o := by
  apply Filter.mem_of_superset (Metric.ball_mem_nhds o hδ)
  intro x hx
  rw [Metric.mem_ball,Prod.dist_eq,Real.dist_eq,Real.dist_eq,max_lt_iff] at hx
  exact ⟨hx.1.le,hx.2.le⟩

theorem exists_interpBox_subset {U : Set (ℝ × ℝ)} (hU : IsOpen U) {o : ℝ × ℝ} (ho : o ∈ U) :
    ∃ δ : ℝ, 0 < δ ∧ interpBox o δ ⊆ U := by
  obtain ⟨δ,hδ,hδU⟩ := Metric.isOpen_iff.1 hU o ho
  refine ⟨δ/2,half_pos hδ,fun x hx => hδU ?_⟩
  rw [Metric.mem_ball,Prod.dist_eq,Real.dist_eq,Real.dist_eq,max_lt_iff]
  exact ⟨hx.1.trans_lt (half_lt_self hδ),hx.2.trans_lt (half_lt_self hδ)⟩

theorem interpBox_convex_comb (o : ℝ × ℝ) {δ : ℝ} (hδ : 0 < δ) {x : ℝ × ℝ} (hx : x ∈ interpBox o δ) :
    ∃ u v : ℝ, 0 ≤ u ∧ u ≤ 1 ∧ 0 ≤ v ∧ v ≤ 1 ∧
      x.1 = (1-u)*(o.1-δ)+u*(o.1+δ) ∧ x.2 = (1-v)*(o.2-δ)+v*(o.2+δ) := by
  obtain ⟨h₀,h₁⟩ := abs_le.1 hx.1
  obtain ⟨h₂,h₃⟩ := abs_le.1 hx.2
  let u := (x.1-o.1+δ)/(2*δ)
  let v := (x.2-o.2+δ)/(2*δ)
  refine ⟨u,v,?_ ,?_ ,?_ ,?_ ,?_ ,?_⟩
  · apply div_nonneg (by linarith) (by positivity)
  · rw [show u = _ from rfl,div_le_iff₀ (by positivity)]; linarith
  · apply div_nonneg (by linarith) (by positivity)
  · rw [show v = _ from rfl,div_le_iff₀ (by positivity)]; linarith
  · dsimp [u]; field_simp; ring
  · dsimp [v]; field_simp; ring

theorem interpBox_radial (o : ℝ × ℝ) {δ θ : ℝ} (hθ : 0 < θ) {x : ℝ × ℝ} (hx : x ∈ interpBox o (θ*δ)) :
    ∃ y ∈ interpBox o δ, (1-θ)*o.1+θ*y.1=x.1 ∧ (1-θ)*o.2+θ*y.2=x.2 := by
  let y := (o.1+(x.1-o.1)/θ,o.2+(x.2-o.2)/θ)
  refine ⟨y,?_ ,?_ ,?_⟩
  · change |o.1+(x.1-o.1)/θ-o.1| ≤ δ ∧ |o.2+(x.2-o.2)/θ-o.2| ≤ δ
    rw [add_sub_cancel_left,add_sub_cancel_left,abs_div,abs_div,abs_of_pos hθ,div_le_iff₀ hθ,div_le_iff₀ hθ]
    change |x.1-o.1| ≤ θ*δ ∧ |x.2-o.2| ≤ θ*δ at hx
    simpa only [mul_comm δ θ] using hx
  · dsimp [y]; field_simp; ring
  · dsimp [y]; field_simp; ring

theorem expProduct_same {a θ : ℝ} (ha : 0 < a) : a^(1-θ)*a^θ=a := by rw [← Real.rpow_add ha,sub_add_cancel,Real.rpow_one]

theorem interpolated_box_bound {f : ℝ × ℝ → ℝ} {o : ℝ × ℝ} {δ K M : ℝ} (hδ : 0 < δ) (hK : 1 ≤ K) (hM : 0 < M)
    (h : ∀ x ∈ interpBox o δ, ∀ y ∈ interpBox o δ, ∀ z ∈ interpBox o δ, ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 → (1-θ)*x.1+θ*y.1=z.1 → (1-θ)*x.2+θ*y.2=z.2 →
      ∀ A B : ℝ, 0 < A → 0 < B → f x ≤ A → f y ≤ B → f z ≤ K*A^(1-θ)*B^θ)
    (hCorners : ∀ i j, f (interpCorner o δ i j) ≤ M) : ∀ x ∈ interpBox o δ, f x ≤ K^2*M := by
  intro x hx
  obtain ⟨u,v,hu,hu1,hv,hv1,hx1,hx2⟩ := interpBox_convex_comb o hδ hx
  let y₀ := (x.1,o.2-δ)
  let y₁ := (x.1,o.2+δ)
  have hy₀ : y₀ ∈ interpBox o δ := ⟨hx.1,by dsimp [y₀]; rw [show o.2-δ-o.2 = -δ by ring,abs_neg,abs_of_nonneg hδ.le]⟩
  have hy₁ : y₁ ∈ interpBox o δ := ⟨hx.1,by dsimp [y₁]; rw [add_sub_cancel_left,abs_of_nonneg hδ.le]⟩
  have h₀ := h (interpCorner o δ false false) (interpCorner_mem_box o hδ.le _ _) (interpCorner o δ true false)
    (interpCorner_mem_box o hδ.le _ _) y₀ hy₀ u hu hu1 (by simpa [interpCorner,y₀,sub_eq_add_neg] using hx1.symm)
    (by simp [interpCorner,y₀]; ring) M M hM hM (hCorners _ _) (hCorners _ _)
  have h₁ := h (interpCorner o δ false true) (interpCorner_mem_box o hδ.le _ _) (interpCorner o δ true true)
    (interpCorner_mem_box o hδ.le _ _) y₁ hy₁ u hu hu1 (by simpa [interpCorner,y₁,sub_eq_add_neg] using hx1.symm)
    (by simp [interpCorner,y₁]; ring) M M hM hM (hCorners _ _) (hCorners _ _)
  rw [mul_assoc,expProduct_same hM] at h₀ h₁
  have h₂ := h y₀ hy₀ y₁ hy₁ x hx v hv hv1 (by dsimp [y₀,y₁]; ring)
    (by simpa [y₀,y₁] using hx2.symm) (K*M) (K*M) (by positivity) (by positivity) h₀ h₁
  rwa [mul_assoc,expProduct_same (by positivity : 0 < K*M),show K*(K*M) = K^2*M by ring] at h₂

theorem exists_interp_small_theta {K M A ε : ℝ} (_hK : 0 < K) (hM : 0 < M) (hA : 0 < A) (h : K*A < ε) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧ K*A^(1-θ)*M^θ < ε := by
  have hc : Continuous (fun θ : ℝ => K*A^(1-θ)*M^θ) :=
    (continuous_const.mul ((Real.continuous_const_rpow hA.ne').comp (continuous_const.sub continuous_id))).mul (Real.continuous_const_rpow hM.ne')
  have he : Tendsto (fun θ : ℝ => K*A^(1-θ)*M^θ) (𝓝 0) (𝓝 (K*A)) := by
    simpa using hc.tendsto (0:ℝ)
  have hnear := he.eventually (Iio_mem_nhds h)
  obtain ⟨δ,hδ,hδb⟩ := Metric.mem_nhds_iff.1 hnear
  let θ := min (δ/2) (1/2)
  have hθ : 0 < θ := lt_min (half_pos hδ) (by norm_num)
  refine ⟨θ,hθ,(min_le_right _ _).trans (by norm_num),hδb ?_⟩
  rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos hθ]
  exact (min_le_left _ _).trans_lt (half_lt_self hδ)

end Bost.Lafforgue
