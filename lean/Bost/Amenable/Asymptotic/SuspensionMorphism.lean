module

public import Bost.Amenable.Asymptotic.UniformAsymptotics
public import Bost.Amenable.Asymptotic.Representation
public import Definitions.Statement.Algebra

@[expose] public section

noncomputable section
open Set Filter Topology BoundedContinuousFunction
open scoped ZeroAtInfty

namespace Bost.Asymptotic

open Statement

variable {G A B : Type*} [Group G] [TopologicalSpace G] [NonUnitalCStarAlgebra A]
  [NonUnitalCStarAlgebra B] {α : IsometricAction ℂ G A} {β : IsometricAction ℂ G B}

local notation "T" => Set.Ici (1 : ℝ)

theorem isCompact_insert_zero_range (f : Susp 1 A) : IsCompact (insert 0 (range f)) :=
  f.zero_at_infty'.isCompact_insert_range_of_cocompact f.continuous

theorem suspension_norm_le {f : Susp 1 A} {C : ℝ} (hC : 0 ≤ C) (h : ∀ x, ‖f x‖ ≤ C) : ‖f‖ ≤ C :=
  (BoundedContinuousFunction.norm_le (f := f.toBCF) hC).mpr h

instance suspensionAction_preservesStar [β.PreservesStar] : (suspensionAction β 1).PreservesStar where
  map_star g f := ZeroAtInftyContinuousMap.ext fun x =>
    IsometricAction.PreservesStar.map_star (α := β) g (f x)

instance suspensionAction_stronglyContinuous [α.StronglyContinuous] :
    (suspensionAction α 1).StronglyContinuous where
  continuous_orbit f := by
    refine continuous_iff_continuousAt.mpr fun g₀ => Metric.tendsto_nhds.mpr fun ε hε => ?_
    have h : ∀ᶠ g in 𝓝 g₀, ∀ a ∈ insert 0 (range f), ‖α g a - α g₀ a‖ < ε / 2 := by
      apply (isCompact_insert_zero_range f).eventually_forall_of_forall_eventually
      intro a _
      have h1 := Metric.tendsto_nhds.mp ((IsometricAction.StronglyContinuous.continuous_orbit
        (α := α) a).tendsto g₀) (ε / 8) (by positivity)
      have h2 : ∀ᶠ b in 𝓝 a, ‖b - a‖ < ε / 8 := by
        filter_upwards [Metric.ball_mem_nhds a (show 0 < ε / 8 by positivity)] with b hb
        rwa [Metric.mem_ball, dist_eq_norm] at hb
      rw [nhds_prod_eq]
      filter_upwards [h1.prod_inl (𝓝 a), h2.prod_inr (𝓝 g₀)] with z h1 h2
      rw [dist_eq_norm] at h1
      have h3 : ‖α z.1 z.2 - α z.1 a‖ = ‖z.2 - a‖ := by rw [← map_sub, α.norm_toMonoidHom]
      have h4 : ‖α g₀ a - α g₀ z.2‖ = ‖a - z.2‖ := by rw [← map_sub, α.norm_toMonoidHom]
      have h5 := norm_sub_le_norm_sub_add_norm_sub (α z.1 z.2) (α z.1 a) (α g₀ z.2)
      have h6 := norm_sub_le_norm_sub_add_norm_sub (α z.1 a) (α g₀ a) (α g₀ z.2)
      rw [norm_sub_rev a] at h4
      linarith
    filter_upwards [h] with g hg
    rw [dist_eq_norm]
    refine lt_of_le_of_lt (suspension_norm_le (half_pos hε).le fun x => ?_) (half_lt_self hε)
    exact (hg (f x) (mem_insert_of_mem _ (mem_range_self x))).le

theorem AsymptoticMorphism.exists_bound_of_isCompact (φ : AsymptoticMorphism α β) {K : Set A}
    (hK : IsCompact K) : ∃ M : ℝ, ∀ a ∈ K, ∀ t, ‖φ.map t a‖ ≤ M := by
  choose M hM using fun a => φ.exists_bound_nhds a
  obtain ⟨s, -, hs⟩ := hK.elim_nhds_subcover (fun a => {x | ∀ t, ‖φ.map t x‖ ≤ M a})
    fun a _ => hM a
  refine ⟨∑ a ∈ s, |M a|, fun x hx t => ?_⟩
  obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.mp (hs hx)
  exact (hxa t).trans ((le_abs_self _).trans
    (Finset.single_le_sum (f := fun a => |M a|) (fun _ _ => abs_nonneg _) ha))

theorem AsymptoticMorphism.eventually_forall_dist_time (φ : AsymptoticMorphism α β) {K : Set A}
    (hK : IsCompact K) (t₀ : T) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝 t₀, ∀ a ∈ K, ‖φ.map t a - φ.map t₀ a‖ < ε := by
  apply hK.eventually_forall_of_forall_eventually
  intro a _
  have h : Continuous fun z : T × A => ‖φ.map z.1 z.2 - φ.map t₀ z.2‖ :=
    (φ.continuous_uncurry.sub
      (φ.continuous_uncurry.comp (continuous_const.prodMk continuous_snd))).norm
  refine h.continuousAt.eventually_lt continuousAt_const ?_
  rwa [sub_self, norm_zero]

def pointwiseImage (φ : AsymptoticMorphism α β) (t : T) (f : Susp 1 A) : Susp 1 B where
  toFun x := φ.map t (f x) - φ.map t 0
  continuous_toFun :=
    ((φ.continuous_uncurry.comp (continuous_const.prodMk f.continuous))).sub continuous_const
  zero_at_infty' := by
    have hc : Continuous (φ.map t) :=
      φ.continuous_uncurry.comp (continuous_const.prodMk continuous_id)
    have h := ((hc.tendsto 0).comp f.zero_at_infty').sub_const (φ.map t 0)
    rwa [sub_self] at h

theorem pointwiseImage_apply (φ : AsymptoticMorphism α β) (t : T) (f : Susp 1 A)
    (x : openCube 1) : pointwiseImage φ t f x = φ.map t (f x) - φ.map t 0 := rfl

theorem continuous_pointwiseImage (φ : AsymptoticMorphism α β) (f : Susp 1 A) :
    Continuous fun t => pointwiseImage φ t f := by
  refine continuous_iff_continuousAt.mpr fun t₀ => Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [φ.eventually_forall_dist_time (isCompact_insert_zero_range f) t₀
    (show 0 < ε / 4 by positivity)] with t ht
  rw [dist_eq_norm]
  refine lt_of_le_of_lt (suspension_norm_le (half_pos hε).le fun x => ?_) (half_lt_self hε)
  change ‖(φ.map t (f x) - φ.map t 0) - (φ.map t₀ (f x) - φ.map t₀ 0)‖ ≤ ε / 2
  rw [sub_sub_sub_comm]
  refine (norm_sub_le _ _).trans ?_
  have h1 := ht (f x) (mem_insert_of_mem _ (mem_range_self x))
  have h2 := ht 0 (mem_insert _ _)
  linarith

theorem exists_bound_pointwiseImage (φ : AsymptoticMorphism α β) (f : Susp 1 A) :
    ∃ M : ℝ, ∀ t, ‖pointwiseImage φ t f‖ ≤ M := by
  obtain ⟨M, hM⟩ := φ.exists_bound_of_isCompact (isCompact_insert_zero_range f)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (mem_insert _ _) ⟨(1 : ℝ), self_mem_Ici⟩)
  refine ⟨M + M, fun t => suspension_norm_le (add_nonneg hM0 hM0) fun x => ?_⟩
  exact (norm_sub_le _ _).trans (add_le_add (hM _ (mem_insert_of_mem _ (mem_range_self x)) t)
    (hM 0 (mem_insert _ _) t))

theorem tendsto_zero_of_forall_suspension_le (e : T → Susp 1 B)
    (h : ∀ ε > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, ‖e t x‖ ≤ ε) : Tendsto e atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [h (ε / 2) (half_pos hε)] with t ht
  rw [dist_zero_right]
  exact (suspension_norm_le (half_pos hε).le ht).trans_lt (half_lt_self hε)

theorem AsymptoticMorphism.tendsto_map_zero (φ : AsymptoticMorphism α β) :
    Tendsto (fun t => φ.map t 0) atTop (𝓝 0) := by
  have h := φ.asymptotic_smul 0 0
  simpa only [zero_smul, sub_zero] using h

theorem exists_suspensionMorphism [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    [α.StronglyContinuous] [β.StronglyContinuous] [β.PreservesStar]
    (φ : AsymptoticMorphism α β) :
    ∃ σ : AsymptoticMorphism (suspensionAction α 1) (suspensionAction β 1),
      ∀ (f : Susp 1 A), ∀ ε > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, ‖σ.map t f x - φ.map t (f x)‖ < ε := by
  choose M hM using fun f : Susp 1 A => exists_bound_pointwiseImage φ f
  let F (f : Susp 1 A) : T →ᵇ Susp 1 B := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun t => pointwiseImage φ t f) (continuous_pointwiseImage φ f) (M f) (hM f)
  have h0 (ε : ℝ) (hε : 0 < ε) : ∀ᶠ t in atTop, ‖φ.map t 0‖ < ε := by
    filter_upwards [Metric.tendsto_nhds.mp φ.tendsto_map_zero ε hε] with t ht
    rwa [dist_zero_right] at ht
  have hK (f : Susp 1 A) := isCompact_insert_zero_range f
  have hmem (f : Susp 1 A) (x : openCube 1) : f x ∈ insert 0 (range f) :=
    mem_insert_of_mem _ (mem_range_self x)
  obtain ⟨σ, hσ⟩ := exists_asymptoticMorphism_of_asymptoticHom (suspensionAction α 1)
    (suspensionAction β 1) F
    (fun a b => tendsto_zero_of_forall_suspension_le _ fun ε hε => by
      obtain ⟨Ma, hMa⟩ := φ.exists_bound_of_isCompact (hK a)
      obtain ⟨Mb, hMb⟩ := φ.exists_bound_of_isCompact (hK b)
      have hMa0 : 0 ≤ Ma := (norm_nonneg _).trans (hMa 0 (mem_insert _ _) ⟨(1 : ℝ), self_mem_Ici⟩)
      have hMb0 : 0 ≤ Mb := (norm_nonneg _).trans (hMb 0 (mem_insert _ _) ⟨(1 : ℝ), self_mem_Ici⟩)
      let δ := min (ε / (4 * (Ma + Mb + 1) + 4)) 1
      have hδ : 0 < δ := lt_min (div_pos hε (by positivity)) one_pos
      have hδε : δ * (4 * (Ma + Mb + 1) + 4) ≤ ε :=
        (le_div_iff₀ (by positivity)).mp (min_le_left _ _)
      filter_upwards [φ.eventually_forall_mul ((hK a).prod (hK b)) hδ, h0 δ hδ] with t ht ht0 x
      change ‖(φ.map t (a x * b x) - φ.map t 0) -
        (φ.map t (a x) - φ.map t 0) * (φ.map t (b x) - φ.map t 0)‖ ≤ ε
      have h1 := ht (a x, b x) ⟨hmem a x, hmem b x⟩
      have he : (φ.map t (a x * b x) - φ.map t 0) -
          (φ.map t (a x) - φ.map t 0) * (φ.map t (b x) - φ.map t 0) =
          (φ.map t (a x * b x) - φ.map t (a x) * φ.map t (b x)) - φ.map t 0 +
            (φ.map t (a x) * φ.map t 0 + φ.map t 0 * φ.map t (b x) -
              φ.map t 0 * φ.map t 0) := by
        rw [sub_mul, mul_sub, mul_sub]
        abel
      rw [he]
      have h2 := (norm_mul_le (φ.map t (a x)) (φ.map t 0)).trans
        (mul_le_mul (hMa _ (hmem a x) t) ht0.le (norm_nonneg _) hMa0)
      have h3 := (norm_mul_le (φ.map t 0) (φ.map t (b x))).trans
        (mul_le_mul ht0.le (hMb _ (hmem b x) t) (norm_nonneg _) hδ.le)
      have h4 := (norm_mul_le (φ.map t 0) (φ.map t 0)).trans
        (mul_le_mul ht0.le (min_le_right _ _ |> ht0.le.trans) (norm_nonneg _) hδ.le)
      have h5 := norm_add_le
        ((φ.map t (a x * b x) - φ.map t (a x) * φ.map t (b x)) - φ.map t 0)
        (φ.map t (a x) * φ.map t 0 + φ.map t 0 * φ.map t (b x) - φ.map t 0 * φ.map t 0)
      have h6 := norm_sub_le (φ.map t (a x * b x) - φ.map t (a x) * φ.map t (b x)) (φ.map t 0)
      have h7 := norm_sub_le (φ.map t (a x) * φ.map t 0 + φ.map t 0 * φ.map t (b x))
        (φ.map t 0 * φ.map t 0)
      have h8 := norm_add_le (φ.map t (a x) * φ.map t 0) (φ.map t 0 * φ.map t (b x))
      nlinarith)
    (fun a b => tendsto_zero_of_forall_suspension_le _ fun ε hε => by
      filter_upwards [φ.eventually_forall_add ((hK a).prod (hK b)) (half_pos hε),
        h0 (ε / 2) (half_pos hε)] with t ht ht0 x
      change ‖(φ.map t (a x + b x) - φ.map t 0) - (φ.map t (a x) - φ.map t 0) -
        (φ.map t (b x) - φ.map t 0)‖ ≤ ε
      have h1 := ht (a x, b x) ⟨hmem a x, hmem b x⟩
      have he : (φ.map t (a x + b x) - φ.map t 0) - (φ.map t (a x) - φ.map t 0) -
          (φ.map t (b x) - φ.map t 0) =
          (φ.map t (a x + b x) - φ.map t (a x) - φ.map t (b x)) + φ.map t 0 := by abel
      rw [he]
      have h2 := norm_add_le (φ.map t (a x + b x) - φ.map t (a x) - φ.map t (b x)) (φ.map t 0)
      linarith)
    (fun c a => tendsto_zero_of_forall_suspension_le _ fun ε hε => by
      let δ := ε / (‖c‖ + 2)
      have hδ : 0 < δ := div_pos hε (by positivity)
      filter_upwards [φ.eventually_forall_smul ((isCompact_singleton (x := c)).prod (hK a)) hδ,
        h0 δ hδ] with t ht ht0 x
      change ‖(φ.map t (c • a x) - φ.map t 0) - c • (φ.map t (a x) - φ.map t 0)‖ ≤ ε
      have h1 := ht (c, a x) ⟨rfl, hmem a x⟩
      have he : (φ.map t (c • a x) - φ.map t 0) - c • (φ.map t (a x) - φ.map t 0) =
          (φ.map t (c • a x) - c • φ.map t (a x)) - φ.map t 0 + c • φ.map t 0 := by
        rw [smul_sub]
        abel
      rw [he]
      have h2 := norm_add_le
        ((φ.map t (c • a x) - c • φ.map t (a x)) - φ.map t 0) (c • φ.map t 0)
      have h3 := norm_sub_le (φ.map t (c • a x) - c • φ.map t (a x)) (φ.map t 0)
      rw [norm_smul] at h2
      have h4 := mul_le_mul_of_nonneg_left ht0.le (norm_nonneg c)
      have h5 : δ * (‖c‖ + 2) = ε := div_mul_cancel₀ ε (by positivity)
      nlinarith)
    (fun a => tendsto_zero_of_forall_suspension_le _ fun ε hε => by
      filter_upwards [φ.eventually_forall_star (hK a) (show 0 < ε / 4 by positivity),
        h0 (ε / 4) (by positivity)] with t ht ht0 x
      change ‖(φ.map t (star (a x)) - φ.map t 0) - star (φ.map t (a x) - φ.map t 0)‖ ≤ ε
      have h1 := ht (a x) (hmem a x)
      have he : (φ.map t (star (a x)) - φ.map t 0) - star (φ.map t (a x) - φ.map t 0) =
          (φ.map t (star (a x)) - star (φ.map t (a x))) - φ.map t 0 + star (φ.map t 0) := by
        rw [star_sub]
        abel
      rw [he]
      have h2 := norm_add_le
        ((φ.map t (star (a x)) - star (φ.map t (a x))) - φ.map t 0) (star (φ.map t 0))
      have h3 := norm_sub_le (φ.map t (star (a x)) - star (φ.map t (a x))) (φ.map t 0)
      rw [norm_star] at h2
      linarith)
    (fun g a => tendsto_zero_of_forall_suspension_le _ fun ε hε => by
      filter_upwards [φ.eventually_forall_equivariant ((isCompact_singleton (x := g)).prod (hK a))
        (show 0 < ε / 4 by positivity), h0 (ε / 4) (by positivity)] with t ht ht0 x
      change ‖(φ.map t (α g (a x)) - φ.map t 0) - β g (φ.map t (a x) - φ.map t 0)‖ ≤ ε
      have h1 := ht (g, a x) ⟨rfl, hmem a x⟩
      have he : (φ.map t (α g (a x)) - φ.map t 0) - β g (φ.map t (a x) - φ.map t 0) =
          (φ.map t (α g (a x)) - β g (φ.map t (a x))) - φ.map t 0 + β g (φ.map t 0) := by
        rw [map_sub]
        abel
      rw [he]
      have h2 := norm_add_le
        ((φ.map t (α g (a x)) - β g (φ.map t (a x))) - φ.map t 0) (β g (φ.map t 0))
      have h3 := norm_sub_le (φ.map t (α g (a x)) - β g (φ.map t (a x))) (φ.map t 0)
      rw [β.norm_toMonoidHom] at h2
      linarith)
  refine ⟨σ, fun f ε hε => ?_⟩
  filter_upwards [Metric.tendsto_nhds.mp (hσ f) (ε / 2) (half_pos hε), h0 (ε / 2) (half_pos hε)]
    with t ht ht0 x
  rw [dist_zero_right] at ht
  have h1 : ‖(σ.map t f - F f t) x‖ ≤ ‖σ.map t f - F f t‖ :=
    (σ.map t f - F f t).toBCF.norm_coe_le_norm x
  change ‖σ.map t f x - (φ.map t (f x) - φ.map t 0)‖ ≤ _ at h1
  have h2 := norm_sub_le_norm_sub_add_norm_sub (σ.map t f x) (φ.map t (f x) - φ.map t 0)
    (φ.map t (f x))
  have h3 : ‖φ.map t (f x) - φ.map t 0 - φ.map t (f x)‖ = ‖φ.map t 0‖ := by
    rw [sub_sub_cancel_left, norm_neg]
  linarith

end Bost.Asymptotic
