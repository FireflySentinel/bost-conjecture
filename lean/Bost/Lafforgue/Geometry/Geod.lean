module

public import Bost.Lafforgue.Geometry.Dist
public import Mathlib.Analysis.Calculus.Deriv.Slope

@[expose] public section

open scoped Matrix Matrix.Norms.Frobenius Bost.Lafforgue.Geometry.Frob
open NormedSpace Set Filter Topology

namespace Bost.Lafforgue.Geometry

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem isUnit_of_orth {P : Matrix ι ι ℝ} (h1 : Pᵀ * P = 1) (h2 : P * Pᵀ = 1) : IsUnit P :=
  ⟨⟨P, Pᵀ, h2, h1⟩, rfl⟩

theorem exp_act_mul_polar (g u : Matrix ι ι ℝ) : exp (act g u) * polar g u = g * exp u := by
  simp only [polar, ← Matrix.mul_assoc]
  rw [exp_mul_exp_neg, Matrix.one_mul]

theorem vec_act {g u x : Matrix ι ι ℝ} (hg : IsUnit g) (hu : uᵀ = u) (hx : xᵀ = x) :
    vec (act g u) (act g x) = polar g u * vec u x * (polar g u)ᵀ := by
  have hP1 := polar_transpose_mul hg hu
  have hP2 := polar_mul_transpose hg hu
  rw [vec, ← act_mul (isUnit_exp _) hg hx, ← polar_mul_exp_neg,
    act_mul (isUnit_of_orth hP1 hP2) (isUnit_exp _) hx, act_orth hP1 hP2 (act_transpose _ _)]
  rfl

theorem geod_act {g u x : Matrix ι ι ℝ} (hg : IsUnit g) (hu : uᵀ = u) (hx : xᵀ = x) (t : ℝ) :
    act g (geod u t x) = geod (act g u) t (act g x) := by
  have hP1 := polar_transpose_mul hg hu
  have hP2 := polar_mul_transpose hg hu
  have hc := smul_symm (vec_transpose u x) t
  rw [geod, geod, ← act_mul hg (isUnit_exp u) hc, ← exp_act_mul_polar,
    act_mul (isUnit_exp _) (isUnit_of_orth hP1 hP2) hc, act_orth hP1 hP2 hc, vec_act hg hu hx,
    Matrix.mul_smul, Matrix.smul_mul]

theorem act_injective {g A B : Matrix ι ι ℝ} (hu : IsUnit g) (hA : Aᵀ = A) (hB : Bᵀ = B)
    (h : act g A = act g B) : A = B := by
  obtain ⟨u, rfl⟩ := hu
  rw [← act_one hA, ← act_one hB, ← u.inv_mul, act_mul u⁻¹.isUnit u.isUnit hA,
    act_mul u⁻¹.isUnit u.isUnit hB, h]

theorem geod_to_zero {c : Matrix ι ι ℝ} (hc : cᵀ = c) (s : ℝ) : geod c s 0 = (1 - s) • c := by
  rw [geod, vec, act_exp_zero (neg_symm hc), smul_neg, ← neg_smul,
    show exp c = exp ((1 : ℝ) • c) by rw [one_smul], act_exp_smul hc, sub_eq_add_neg]

theorem geod_symm {u x : Matrix ι ι ℝ} (hu : uᵀ = u) (hx : xᵀ = x) (t : ℝ) :
    geod u t x = geod x (1 - t) u := by
  have hg := isUnit_exp (-u)
  refine act_injective hg (geod_transpose _ _ _) (geod_transpose _ _ _) ?_
  rw [geod_act hg hu hx, geod_act hg hx hu, act_exp_neg_self hu,
    geod_zero_left (act_transpose _ _), geod_to_zero (act_transpose _ _)]
  congr 1
  ring

theorem pdist_geod {u x : Matrix ι ι ℝ} (hu : uᵀ = u) (s t : ℝ) :
    pdist (geod u s x) (geod u t x) = |s - t| * pdist u x := by
  have hc := vec_transpose u x
  rw [geod, geod, pdist_act (isUnit_exp u) (smul_symm hc s) (smul_symm hc t),
    pdist_eq_norm_vec (smul_symm hc s), vec, ← neg_smul, act_exp_smul hc, norm_smul,
    Real.norm_eq_abs, pdist_eq_norm_vec hu, abs_sub_comm]
  congr 2
  ring

theorem frameL_slope_vec {σ σ' : ℝ → Matrix ι ι ℝ} (hs : ∀ s, (σ s)ᵀ = σ s)
    (hd : ∀ s, HasDerivAt σ (σ' s) s) (x : ℝ) :
    ‖deriv (fun z => vec (σ x) (σ z)) x‖ = ‖frameL (σ x) (σ' x)‖ := by
  have h := frameL_act (isUnit_exp (-σ x)) (hd x) hs
  rw [act_exp_neg_self (hs x), frameL_zero] at h
  change ‖deriv (fun s => act (exp (-σ x)) (σ s)) x‖ = _
  rw [h, frob_norm_conj_orth (polar_transpose_mul (isUnit_exp _) (hs x))]

theorem pdist_le_of_speed {σ σ' : ℝ → Matrix ι ι ℝ} {K : ℝ} (hs : ∀ s, (σ s)ᵀ = σ s)
    (hd : ∀ s, HasDerivAt σ (σ' s) s) (hK : ∀ s ∈ Ico (0 : ℝ) 1, ‖frameL (σ s) (σ' s)‖ ≤ K) :
    pdist (σ 0) (σ 1) ≤ K := by
  have hfv : (fun z => pdist (σ 0) (σ z)) = fun z => ‖vec (σ 0) (σ z)‖ :=
    funext fun z => pdist_eq_norm_vec (hs 0) _
  have hfc : ContinuousOn (fun z => pdist (σ 0) (σ z)) (Icc 0 1) := by
    rw [hfv]
    exact fun z _ => ((differentiableAt_act (isUnit_exp _) (hd z) hs).continuousAt.norm).continuousWithinAt
  have hbound : ∀ x ∈ Ico (0 : ℝ) 1, ∀ r, (fun _ => K) x < r →
      ∃ᶠ z in 𝓝[>] x, slope (fun z => pdist (σ 0) (σ z)) x z < r := by
    intro x hx r hr
    have hF := (differentiableAt_act (isUnit_exp (-σ x)) (hd x) hs).hasDerivAt
    have hT := (hasDerivWithinAt_iff_tendsto_slope' (s := Ioi x) (fun h => lt_irrefl x h)).mp
      hF.hasDerivWithinAt
    have hDK : ‖deriv (fun z => act (exp (-σ x)) (σ z)) x‖ < r :=
      lt_of_le_of_lt ((frameL_slope_vec hs hd x).le.trans (hK x hx)) hr
    have hev := (hT.norm).eventually (gt_mem_nhds hDK)
    refine (hev.and self_mem_nhdsWithin).frequently.mono fun z ⟨hz1, hz2⟩ => ?_
    have hzx : 0 < z - x := sub_pos.mpr hz2
    rw [slope_def_field]
    rw [slope, act_exp_neg_self (hs x), vsub_eq_sub, sub_zero, norm_smul, Real.norm_eq_abs,
      abs_inv, abs_of_pos hzx] at hz1
    have htri := pdist_triangle (hs 0) (hs x) (hs z)
    rw [pdist_eq_norm_vec (hs x) (σ z)] at htri
    rw [div_lt_iff₀ hzx]
    have : (z - x)⁻¹ * ‖vec (σ x) (σ z)‖ < r := hz1
    rw [inv_mul_lt_iff₀ hzx] at this
    linarith
  have key := image_le_of_liminf_slope_right_le_deriv_boundary (a := 0) (b := 1) hfc
    (B := fun z => K * z) (B' := fun _ => K) (by simp only [pdist_self, mul_zero, le_refl])
    (continuousOn_const.mul continuousOn_id)
    (fun z _ => by
      have := ((hasDerivAt_id z).const_mul K).hasDerivWithinAt (s := Ici z)
      simpa using this) hbound (right_mem_Icc.mpr zero_le_one)
  simpa using key

theorem pdist_geod_geod_le {x u v : Matrix ι ι ℝ} (hx : xᵀ = x) (hu : uᵀ = u) (hv : vᵀ = v)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    pdist (geod x t u) (geod x t v) ≤ t * pdist u v := by
  have hg := isUnit_exp (-x)
  rw [← pdist_act hg (geod_transpose _ _ _) (geod_transpose _ _ _), geod_act hg hx hu,
    geod_act hg hx hv, act_exp_neg_self hx, geod_zero_left (act_transpose _ _),
    geod_zero_left (act_transpose _ _), ← pdist_act hg hu hv]
  set u' := act (exp (-x)) u
  set v' := act (exp (-x)) v
  have hu' : u'ᵀ = u' := act_transpose _ _
  have hv' : v'ᵀ = v' := act_transpose _ _
  have h := pdist_le_of_speed (σ := fun s => t • geod u' s v')
    (σ' := fun s => t • deriv (fun s => geod u' s v') s) (K := t * pdist u' v')
    (fun s => smul_symm (geod_transpose _ _ _) t)
    (fun s => (hasDerivAt_geod u' v' s).const_smul t)
    (fun s _ => by
      rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0]
      apply mul_le_mul_of_nonneg_left _ ht0
      rw [← norm_frameL_geod hu' v' s]
      exact frameL_smul_le (geod_transpose _ _ _) ht0 ht1 _)
  simp only [geod_at_zero hu', geod_at_one hu' hv'] at h
  exact h

end Bost.Lafforgue.Geometry
