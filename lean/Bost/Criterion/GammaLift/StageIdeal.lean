module

public import Bost.Criterion.GammaLift.StageCentral

@[expose] public noncomputable section

open Set Filter Topology
open scoped ZeroAtInfty MultiplierAlgebra

namespace Bost.Criterion.GammaLift

open KK Analytic Statement Criterion.Haar Criterion.Haar.Top Criterion.Gamma
  Bost.Amenable.HigsonKasparov

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] (P : ProperSupportedObject.{u,v} G)
  {Y : Type u} [TopologicalSpace Y] [T2Space Y] [MulAction G Y]
  (W : CocompactSubspace G (Y × P.space))

def centerSection (K : C₀(Y × P.space, ℂ)) : C₀(Y, P.obj.alg.carrier) where
  toFun y := P.centerHom (slice y K)
  continuous_toFun := (AddMonoidHomClass.continuous_of_bound P.centerHom 1 fun h =>
    (norm_centerHom_le P h).trans_eq (one_mul _).symm).comp (continuous_slice K)
  zero_at_infty' := squeeze_zero_norm (fun y => norm_centerHom_le P (slice y K))
    (tendsto_slice K)

omit [MulAction G Y] in
theorem norm_centerSection_le (K : C₀(Y × P.space, ℂ)) : ‖centerSection P K‖ ≤ ‖K‖ := by
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  exact (BoundedContinuousFunction.norm_le (norm_nonneg K)).mpr fun y =>
    (norm_centerHom_le P (slice y K)).trans (norm_slice_le y K)

def sectionMul (K : C₀(Y × P.space, ℂ)) (u : C₀(Y, P.obj.alg.carrier)) :
    C₀(Y, P.obj.alg.carrier) := u * centerSection P K

omit [MulAction G Y] in
theorem sectionMul_apply (K : C₀(Y × P.space, ℂ)) (u : C₀(Y, P.obj.alg.carrier)) (y : Y) :
    sectionMul P K u y = u y * P.centerHom (slice y K) := rfl

omit [MulAction G Y] in
theorem norm_sectionMul_le (K : C₀(Y × P.space, ℂ)) (u : C₀(Y, P.obj.alg.carrier)) :
    ‖sectionMul P K u‖ ≤ ‖K‖ * ‖u‖ :=
  (norm_mul_le u (centerSection P K)).trans ((mul_le_mul_of_nonneg_left
    (norm_centerSection_le P K) (norm_nonneg u)).trans_eq (mul_comm _ _))

theorem sectionMul_mem (K : C₀(Y × P.space, ℂ)) (u : C₀(Y, P.obj.alg.carrier))
    (hu : u ∈ supportedAlgebra P W) : sectionMul P K u ∈ supportedAlgebra P W := by
  intro y h hh
  change u y * P.centerHom (slice y K) * P.centerHom h = 0
  rw [mul_assoc, (P.central (slice y K) (P.centerHom h)).eq, ← mul_assoc, hu y h hh, zero_mul]

theorem sectionMul_congr (K K' : C₀(Y × P.space, ℂ)) (h : ∀ x ∈ W, K x = K' x)
    (u : C₀(Y, P.obj.alg.carrier)) (hu : u ∈ supportedAlgebra P W) : sectionMul P K u = sectionMul P K' u := by
  refine ZeroAtInftyContinuousMap.ext fun y => ?_
  have h1 := hu y (slice y K - slice y K') fun t ht => by
    change K (y, t) - K' (y, t) = 0
    rw [h _ ht, sub_self]
  rw [map_sub, mul_sub, sub_eq_zero] at h1
  exact h1

theorem tendsto_mul_centerHom (x : P.obj.alg.carrier) :
    Tendsto (fun h => x * P.centerHom h) (unitFilter P.space) (𝓝 x) := by
  have hb : ∀ᶠ h in unitFilter P.space,
      ‖(ContinuousLinearMap.mul ℂ P.obj.alg.carrier).flip (P.centerHom h)‖ ≤ 1 :=
    (unitFilter_norm P.space).mono fun h hh => ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      fun x => (norm_mul_le x (P.centerHom h)).trans (by
        rw [one_mul]
        exact mul_le_of_le_one_right (norm_nonneg x) ((norm_centerHom_le P h).trans hh))
  refine tendsto_of_dense (unitFilter P.space)
    (fun h => (ContinuousLinearMap.mul ℂ P.obj.alg.carrier).flip (P.centerHom h)) hb
    {b : P.obj.alg.carrier | ∃ (f : C₀(P.space, ℂ)) (c : P.obj.alg.carrier), P.centerHom f * c = b} ?_ x (closure_mono Submodule.subset_span (P.nondegenerate x))
  rintro _ ⟨f, c, rfl⟩
  have he (h : C₀(P.space, ℂ)) : P.centerHom f * c * P.centerHom h =
      P.centerHom (h * f) * c := by
    rw [← (P.central h (P.centerHom f * c)).eq, ← mul_assoc, ← map_mul]
  have hlim : Tendsto (fun h => P.centerHom (h * f) * c) (unitFilter P.space)
      (𝓝 (P.centerHom f * c)) :=
    (((AddMonoidHomClass.continuous_of_bound P.centerHom 1 fun h =>
      (norm_centerHom_le P h).trans_eq (one_mul _).symm).tendsto f).comp
      (unitFilter_tendsto P.space f)).mul_const c
  exact hlim.congr fun h => (he h).symm

theorem exists_right_small (x : P.obj.alg.carrier) {e : ℝ} (he : 0 < e) :
    ∃ K : Set P.space, IsCompact K ∧ ∀ h : C₀(P.space, ℂ), ‖h‖ ≤ 1 → (∀ t ∈ K, h t = 0) →
      ‖x * P.centerHom h‖ ≤ e := by
  have h4 : 0 < e / 4 := by positivity
  obtain ⟨h1, hx⟩ := ((Metric.tendsto_nhds.mp (tendsto_mul_centerHom P x) (e / 4) h4)).exists
  have hd : 0 < e / 4 / (‖x‖ + 1) := by positivity
  obtain ⟨w, hw, hcs⟩ : ∃ w : C₀(P.space, ℂ), ‖h1 - w‖ ≤ e / 4 / (‖x‖ + 1) ∧
      HasCompactSupport w := by
    have h := (ZeroAtInftyContinuousMapClass.zero_at_infty h1).eventually
      (Metric.ball_mem_nhds (0 : ℂ) hd)
    obtain ⟨K, hK, hsub⟩ := mem_cocompact.mp h
    obtain ⟨c, hc1, hcs, hcr⟩ := exists_one_on_compact K hK
    refine ⟨c * h1, ?_, hcs.mul_right⟩
    rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
    refine (BoundedContinuousFunction.norm_le hd.le).mpr fun t => ?_
    change ‖h1 t - c t * h1 t‖ ≤ _
    by_cases ht : t ∈ K
    · rw [hc1 t ht, one_mul, sub_self, norm_zero]
      exact hd.le
    · obtain ⟨r, hr0, hr1, hr⟩ := hcr t
      have h0 : dist (h1 t) 0 < e / 4 / (‖x‖ + 1) := hsub ht
      rw [dist_zero_right] at h0
      have h2 : h1 t - c t * h1 t = ((1 - r : ℝ) : ℂ) * h1 t := by
        rw [hr, Complex.ofReal_sub, Complex.ofReal_one, sub_mul, one_mul]
      rw [h2, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hr1)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith)).trans h0.le
  refine ⟨tsupport w, hcs, fun h hh hv => ?_⟩
  have hwh : w * h = 0 := by
    refine ZeroAtInftyContinuousMap.ext fun t => ?_
    change w t * h t = 0
    by_cases ht : t ∈ tsupport w
    · rw [hv t ht, mul_zero]
    · rw [image_eq_zero_of_notMem_tsupport ht, zero_mul]
  have hxw : ‖x - x * P.centerHom w‖ ≤ e / 2 := by
    have h2 : ‖x * P.centerHom (h1 - w)‖ ≤ e / 4 := by
      refine (norm_mul_le _ _).trans ?_
      refine (mul_le_mul (le_add_of_nonneg_right zero_le_one)
        ((norm_centerHom_le P _).trans hw) (norm_nonneg _) (by positivity)).trans_eq ?_
      rw [mul_div_cancel₀]
      positivity
    have h3 : x - x * P.centerHom w =
        (x - x * P.centerHom h1) + x * P.centerHom (h1 - w) := by
      rw [map_sub, mul_sub]
      abel
    rw [dist_comm, dist_eq_norm] at hx
    rw [h3]
    exact (norm_add_le _ _).trans (by linarith)
  have h5 : x * P.centerHom h = (x - x * P.centerHom w) * P.centerHom h := by
    rw [sub_mul, mul_assoc, ← map_mul, hwh, map_zero, mul_zero, sub_zero]
  rw [h5]
  exact ((norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
    ((norm_centerHom_le P h).trans hh)).trans hxw)).trans (by linarith)

omit [T2Space Y] [MulAction G Y] in
theorem exists_uniform_right_small (u : C₀(Y, P.obj.alg.carrier)) {e : ℝ} (he : 0 < e) :
    ∃ K : Set P.space, IsCompact K ∧ ∀ (y : Y) (h : C₀(P.space, ℂ)), ‖h‖ ≤ 1 →
      (∀ t ∈ K, h t = 0) → ‖u y * P.centerHom h‖ ≤ e := by
  have hu : IsCompact (insert (0 : P.obj.alg.carrier) (range u)) := by
    have h := (ZeroAtInftyContinuousMapClass.zero_at_infty u)
    exact h.isCompact_insert_range_of_cocompact u.continuous
  obtain ⟨F, -, hF, hcover⟩ := Metric.finite_approx_of_totallyBounded hu.totallyBounded
    (e / 2) (half_pos he)
  choose K hK hsmall using fun x : P.obj.alg.carrier => exists_right_small P x (half_pos he)
  refine ⟨⋃ x ∈ F, K x, hF.isCompact_biUnion fun x _ => hK x, fun y h hh hv => ?_⟩
  have hy := hcover (mem_insert_of_mem _ (mem_range_self y))
  obtain ⟨x, hx, hxy⟩ := mem_iUnion₂.mp hy
  have h1 := hsmall x h hh fun t ht => hv t (mem_iUnion₂.mpr ⟨x, hx, ht⟩)
  have h2 : ‖(u y - x) * P.centerHom h‖ ≤ e / 2 := by
    refine (norm_mul_le _ _).trans ?_
    rw [Metric.mem_ball, dist_eq_norm] at hxy
    exact (mul_le_of_le_one_right (norm_nonneg _)
      ((norm_centerHom_le P h).trans hh)).trans hxy.le
  have h3 : u y * P.centerHom h = (u y - x) * P.centerHom h + x * P.centerHom h := by
    rw [sub_mul, sub_add_cancel]
  rw [h3]
  exact (norm_add_le _ _).trans (by linarith)

end Bost.Criterion.GammaLift
