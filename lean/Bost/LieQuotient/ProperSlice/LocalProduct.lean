module

public import Bost.LieQuotient.ProperSlice.LocalChart

@[expose] public noncomputable section

open Set Filter Topology

namespace Bost.LieQuotient.Gleason

variable {G : Type*} [Group G] [TopologicalSpace G] (N : GleasonNorm G)

theorem GleasonNorm.d_mul_right_small {a a' b : G} (hb : N.nrm b ≤ N.C⁻¹)
    (haa : N.d a a' ≤ N.C⁻¹) : N.d (a*b) (a'*b) ≤ 2*N.d a a' := by
  unfold WeakGleasonNorm.d at haa ⊢
  rw [show (a*b)⁻¹*(a'*b)=b⁻¹*(a⁻¹*a')*(b⁻¹)⁻¹ by group]
  exact N.nrm_conj_le (by rwa [N.nrm_inv]) haa

theorem GleasonNorm.d_mul_commute_small {a b : G} (ha : N.nrm a ≤ N.C⁻¹) (hb : N.nrm b ≤ N.C⁻¹) :
    N.d (a*b) (b*a) ≤ N.C*N.nrm a*N.nrm b := by
  unfold WeakGleasonNorm.d
  rw [show (a*b)⁻¹*(b*a)=b⁻¹*a⁻¹*b*a by group]
  exact (N.comm b a hb ha).trans_eq (by ring)

namespace Chart.ExpEstimates

variable [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] {d : ℕ}
    {Φ : Chart G d} {N} (D : ExpEstimates Φ N)

local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "e" => Φ.exponential

omit [LocallyCompactSpace G] [T2Space G] in
theorem nrm_exp_le {v : E} (hv : ‖v‖≤D.r) : N.nrm (e v) ≤ D.b*‖v‖ :=
  (N.nrm_le_supN (Φ.parameter v) (by norm_num : (1:ℝ)∈Icc (-1:ℝ) 1)).trans (D.small v hv).2

omit [LocallyCompactSpace G] [T2Space G] in
theorem product_displacement_bound {r : ℝ} (hr : 0 < r) (hr₁ : 4*r ≤ D.r)
    (hr₂ : 8*D.b*r+D.c*(2*r)^2+N.C*(2*D.b*r)^2 ≤ N.C⁻¹)
    (x x' y y' : E) (hx : ‖x‖≤r) (hx' : ‖x'‖≤r) (hy : ‖y‖≤r) (hy' : ‖y'‖≤r) :
    N.d (e x'*e y') (e x*e y*e ((x'-x)+(y'-y))) ≤
      (3*D.c+2*N.C*D.b^2)*r*‖x'-x‖ + (3*D.c+2*N.C*D.b^2)*r*‖y'-y‖ := by
  let dx := x'-x
  let dy := y'-y
  have hdx : ‖dx‖≤2*r := by
    dsimp only [dx]
    linarith [norm_sub_le x' x]
  have hdy : ‖dy‖≤2*r := by
    dsimp only [dy]
    linarith [norm_sub_le y' y]
  have hxsum : x+dx=x' := by dsimp only [dx]; abel
  have hysum : y+dy=y' := by dsimp only [dy]; abel
  have hC := N.C_pos
  have hc := D.hc
  have hb := D.hb
  have hdxr : ‖dx‖≤D.r := by linarith
  have hdyr : ‖dy‖≤D.r := by linarith
  have hEpX := D.product x dx (by linarith) hdxr
  rw [hxsum] at hEpX
  have hEpY := D.product y dy (by linarith) hdyr
  rw [hysum] at hEpY
  have hnorm (v : E) (hv : ‖v‖ ≤ 2*r) : N.nrm (e v) ≤ 2*D.b*r :=
    (D.nrm_exp_le (by linarith)).trans (by nlinarith [mul_le_mul_of_nonneg_left hv hb.le])
  have hsmall (v : E) (hv : ‖v‖≤2*r) : N.nrm (e v) ≤ N.C⁻¹ := by
    have h := hnorm v hv
    nlinarith [mul_nonneg hC.le (sq_nonneg (2*D.b*r)),mul_nonneg hc.le (sq_nonneg (2*r))]
  have hdxsmall := hsmall dx hdx
  have hysmall := hsmall y (by linarith)
  have hdysmall := hsmall dy hdy
  have hEpXsmall : N.d (e x') (e x*e dx) ≤ N.C⁻¹ := by
    have h := hEpX.trans (mul_le_mul (mul_le_mul_of_nonneg_left hx hc.le) hdx (norm_nonneg _) (by positivity))
    nlinarith [mul_nonneg hC.le (sq_nonneg (2*D.b*r)),mul_nonneg hb.le hr.le]
  have h1 : N.d (e x'*e y') (e x*e dx*e y') ≤ 2*D.c*‖x‖*‖dx‖ :=
    (N.d_mul_right_small (hsmall y' (by linarith)) hEpXsmall).trans
      ((mul_le_mul_of_nonneg_left hEpX (by norm_num : (0:ℝ)≤2)).trans_eq (by ring))
  have h2 : N.d (e x*e dx*e y') (e x*e dx*(e y*e dy)) ≤ D.c*‖y‖*‖dy‖ := by
    rw [N.d_mul_left]
    exact hEpY
  have h3base := N.d_mul_commute_small hdxsmall hysmall
  have h3small : N.d (e dx*e y) (e y*e dx) ≤ N.C⁻¹ := by
    refine h3base.trans ?_
    have h := mul_le_mul (mul_le_mul_of_nonneg_left (hnorm dx hdx) hC.le)
      (hnorm y (by linarith)) (N.nrm_nonneg _) (by positivity)
    nlinarith [mul_nonneg hc.le (sq_nonneg (2*r)),mul_nonneg hb.le hr.le]
  have h3 : N.d (e x*e dx*(e y*e dy)) (e x*e y*(e dx*e dy)) ≤
      2*N.C*D.b^2*‖dx‖*‖y‖ := by
    rw [show e x*e dx*(e y*e dy)=e x*((e dx*e y)*e dy) by group,
      show e x*e y*(e dx*e dy)=e x*((e y*e dx)*e dy) by group,N.d_mul_left]
    refine (N.d_mul_right_small hdysmall h3small).trans ?_
    have hn₁ := D.nrm_exp_le hdxr
    have hn₂ := D.nrm_exp_le (show ‖y‖≤D.r by linarith)
    calc
      _ ≤ 2*(N.C*N.nrm (e dx)*N.nrm (e y)) := mul_le_mul_of_nonneg_left h3base (by norm_num)
      _ ≤ 2*(N.C*(D.b*‖dx‖)*(D.b*‖y‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left hn₁ hC.le) hn₂
          (N.nrm_nonneg _) (by positivity)) (by norm_num)
      _ = _ := by ring
  have h4 : N.d (e x*e y*(e dx*e dy)) (e x*e y*e (dx+dy)) ≤ D.c*‖dx‖*‖dy‖ := by
    rw [N.d_mul_left,N.d_comm]
    exact D.product dx dy hdxr hdyr
  have h12 := N.d_triangle (e x'*e y') (e x*e dx*e y') (e x*e y*e (dx+dy))
  have h23 := N.d_triangle (e x*e dx*e y') (e x*e dx*(e y*e dy)) (e x*e y*e (dx+dy))
  have h34 := N.d_triangle (e x*e dx*(e y*e dy)) (e x*e y*(e dx*e dy)) (e x*e y*e (dx+dy))
  refine h12.trans ((add_le_add h1 (h23.trans (add_le_add h2 (h34.trans (add_le_add h3 h4))))).trans ?_)
  change _ ≤ (3*D.c+2*N.C*D.b^2)*r*‖dx‖ + (3*D.c+2*N.C*D.b^2)*r*‖dy‖
  calc
    _ ≤ 2*D.c*r*‖dx‖+(D.c*r*‖dy‖+(2*N.C*D.b^2*‖dx‖*r+D.c*(2*r)*‖dy‖)) := by
      gcongr
    _ ≤ _ := by
      have hdx' : 0≤D.c*r*‖dx‖ := by positivity
      have hdy' : 0≤2*N.C*D.b^2*r*‖dy‖ := by positivity
      linarith

 


private theorem eventually_pos_small {f : ℝ → ℝ} (hf : Continuous f) (h0 : f 0=0) {a : ℝ} (ha : 0<a) :
    ∀ᶠ t in 𝓝 (0:ℝ), f t < a := by
  have h := hf.tendsto (0:ℝ)
  rw [h0] at h
  exact h.eventually (gt_mem_nhds ha)

omit [LocallyCompactSpace G] [T2Space G] in
theorem exists_log_mul_error_lipschitz (δ : ℝ) (hδ : 0<δ) :
    ∃ r > 0, r ≤ D.radius ∧
      (∀ x y : E, ‖x‖≤r → ‖y‖≤r → e x*e y∈D.domain) ∧
      ∀ x x' y y' : E, ‖x‖≤r → ‖x'‖≤r → ‖y‖≤r → ‖y'‖≤r →
        ‖(D.log (e x'*e y')-(x'+y'))-(D.log (e x*e y)-(x+y))‖ ≤
          δ*(‖x'-x‖+‖y'-y‖) := by
  obtain ⟨ε,hε,hεd⟩ := D.exists_domain_ball
  let L := 2/D.a
  let M := 3*D.c+2*N.C*D.b^2
  have hL : 0 < L := div_pos two_pos D.ha
  have hM : 0 < M := by
    dsimp only [M]
    exact add_pos_of_pos_of_nonneg (mul_pos (by norm_num) D.hc) (mul_nonneg (mul_nonneg (by norm_num) N.C_pos.le) (sq_nonneg _))
  let B := L*M+2*L^2*D.c*D.b
  have h₁ := eventually_pos_small (f := fun r => 4*r) (by fun_prop) (by norm_num) D.radius_pos
  have h₂ := eventually_pos_small (f := fun r => 8*D.b*r) (by fun_prop) (by simp) hε
  have h₃ := eventually_pos_small (f := fun r => 8*D.b*r+D.c*(2*r)^2+N.C*(2*D.b*r)^2)
    (by fun_prop) (by simp) (inv_pos.mpr N.C_pos)
  have h₄ := eventually_pos_small (f := fun r => (2*L*D.b+4)*r) (by fun_prop) (by simp) D.radius_pos
  have h₅ := eventually_pos_small (f := fun r => B*r) (by fun_prop) (by simp) hδ
  have hp : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  have hall := ((h₁.and (h₂.and (h₃.and (h₄.and h₅))))).filter_mono
    (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)
  obtain ⟨r,hr,hr₁,hr₂,hr₃,hr₄,hr₅⟩ := (hp.and hall).exists
  have hrpos : 0<r := hr
  have hrad : 4*r≤D.radius := hr₁.le
  have hrad' : 4*r≤D.r := by linarith [D.radius_le,D.hr]
  have hprod (x y : E) (hx : ‖x‖≤r) (hy : ‖y‖≤r) : e x*e y∈D.domain := by
    apply hεd
    have h := N.nrm_mul_le (e x) (e y)
    have hx' := D.nrm_exp_le (show ‖x‖≤D.r by linarith)
    have hy' := D.nrm_exp_le (show ‖y‖≤D.r by linarith)
    nlinarith [mul_le_mul_of_nonneg_left hx D.hb.le,mul_le_mul_of_nonneg_left hy D.hb.le]
  refine ⟨r,hrpos,by linarith,hprod,fun x x' y y' hx hx' hy hy' => ?_⟩
  let z := (x'-x)+(y'-y)
  let g := e x*e y
  let h := e x'*e y'
  have hg : g∈D.domain := hprod x y hx hy
  have hh : h∈D.domain := hprod x' y' hx' hy'
  have hzn : ‖z‖≤‖x'-x‖+‖y'-y‖ := norm_add_le _ _
  have hz : ‖z‖≤4*r := by
    linarith [norm_sub_le x' x,norm_sub_le y' y]
  have hgz : g*e z∈D.domain := by
    apply hεd
    have h₁ := N.nrm_mul_le g (e z)
    have h₂ := N.nrm_mul_le (e x) (e y)
    have h₃ := D.nrm_exp_le (show ‖x‖≤D.r by linarith)
    have h₄ := D.nrm_exp_le (show ‖y‖≤D.r by linarith)
    have h₅ := D.nrm_exp_le (hz.trans hrad')
    change N.nrm (e x*e y*(e z)) ≤ ε
    dsimp only [g] at h₁
    nlinarith [mul_le_mul_of_nonneg_left hx D.hb.le,mul_le_mul_of_nonneg_left hy D.hb.le,
      mul_le_mul_of_nonneg_left hz D.hb.le]
  have hgl : ‖D.log g‖≤2*L*D.b*r := by
    have h₁ := D.log_norm hg
    have h₂ := N.nrm_mul_le (e x) (e y)
    have h₃ := D.nrm_exp_le (show ‖x‖≤D.r by linarith)
    have h₄ := D.nrm_exp_le (show ‖y‖≤D.r by linarith)
    have hb : N.nrm g≤2*D.b*r := by
      dsimp only [g]
      nlinarith [mul_le_mul_of_nonneg_left hx D.hb.le,mul_le_mul_of_nonneg_left hy D.hb.le]
    exact h₁.trans ((mul_le_mul_of_nonneg_left hb hL.le).trans_eq (by ring))
  have hsum : ‖D.log g+z‖≤D.radius := by
    refine (norm_add_le _ _).trans ?_
    linarith
  have hstep := D.product_displacement_bound hrpos hrad' hr₃.le x x' y y' hx hx' hy hy'
  have hfirst := D.log_distance hh hgz
  rw [norm_sub_rev] at hfirst
  have hfirst' : ‖D.log h-D.log (g*e z)‖≤L*M*r*(‖x'-x‖+‖y'-y‖) :=
    calc
      _ ≤ L*N.d h (g*e z) := hfirst
      _ ≤ L*((3*D.c+2*N.C*D.b^2)*r*‖x'-x‖+(3*D.c+2*N.C*D.b^2)*r*‖y'-y‖) :=
        mul_le_mul_of_nonneg_left hstep hL.le
      _ = _ := by dsimp [M]; ring
  have hsec := D.log_product_error (D.log_mem hg) (hz.trans hrad) hsum
    (by rw [D.exp_log hg]; exact hgz)
  rw [D.exp_log hg] at hsec
  have hsec' : ‖D.log (g*e z)-(D.log g+z)‖≤2*L^2*D.c*D.b*r*(‖x'-x‖+‖y'-y‖) := by
    refine hsec.trans ?_
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hgl (mul_nonneg hL.le D.hc.le)) hzn
      (norm_nonneg _) (mul_nonneg (mul_nonneg hL.le D.hc.le) (mul_nonneg (mul_nonneg (mul_nonneg two_pos.le hL.le) D.hb.le) hrpos.le))).trans_eq (by ring)
  change ‖(D.log h-(x'+y'))-(D.log g-(x+y))‖≤_
  rw [show (D.log h-(x'+y'))-(D.log g-(x+y)) =
    (D.log h-D.log (g*e z))+(D.log (g*e z)-(D.log g+z)) by dsimp only [z]; abel]
  exact (norm_add_le _ _).trans ((add_le_add hfirst' hsec').trans
    ((show _ = B*r*(‖x'-x‖+‖y'-y‖) by dsimp only [B]; ring).le.trans
      (mul_le_mul_of_nonneg_right hr₅.le (by positivity))))

end Chart.ExpEstimates
end Bost.LieQuotient.Gleason
