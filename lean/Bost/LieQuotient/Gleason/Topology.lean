module

public import Bost.LieQuotient.Gleason.Algebra
public import Mathlib.Topology.UniformSpace.Ascoli
public import Mathlib.Topology.UniformSpace.CompactConvergence
public import Mathlib.Topology.MetricSpace.Equicontinuity

@[expose] public section

open Set Filter Topology

namespace Bost.LieQuotient.Gleason

namespace WeakGleasonNorm

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (N : WeakGleasonNorm G)

theorem nhds_basis_d (x : G) :
    (𝓝 x).HasBasis (fun r : ℝ => 0 < r) (fun r => {y | N.d x y < r}) := by
  have h := N.hasBasis.map (x * ·)
  rw [map_mul_left_nhds_one] at h
  simpa only [Set.image_mul_left, Set.preimage_ofPred_eq, d] using h

@[instance_reducible]
noncomputable def toPseudoMetricSpace : PseudoMetricSpace G :=
  PseudoMetricSpace.ofDistTopology N.d N.d_self N.d_comm N.d_triangle fun s => by
    rw [isOpen_iff_mem_nhds]
    exact forall₂_congr fun x _ => (N.nhds_basis_d x).mem_iff

theorem eventually_d_lt_of_tendsto {α : Type*} {l : Filter α} {F : α → C(ℝ, G)} {f : C(ℝ, G)}
    (h : Tendsto F l (𝓝 f)) {K : Set ℝ} (hK : IsCompact K) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ a in l, ∀ s ∈ K, N.d (f s) (F a s) < δ := by
  let _ := N.toPseudoMetricSpace
  exact Metric.tendstoUniformlyOn_iff.1
    (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.1 h K hK) δ hδ

end WeakGleasonNorm

namespace OneParam

section Helpers

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

theorem continuous_eval' : Continuous (fun p : OneParam G × ℝ => p.1 p.2) := by
  have h : Continuous (fun p : C(ℝ, G) × ℝ => p.1 p.2) := continuous_eval
  exact h.comp ((isEmbedding_toContinuousMap.continuous.comp continuous_fst).prodMk continuous_snd)

theorem tendsto_of_forall_d {α : Type*} {l : Filter α} (N : WeakGleasonNorm G)
    {f : α → OneParam G} {Z : OneParam G} {σ : ℝ} (hσ : 0 < σ)
    (h : ∀ δ > 0, ∀ᶠ a in l, ∀ s ∈ Icc (-σ) σ, N.d (Z s) (f a s) < δ) : Tendsto f l (𝓝 Z) := by
  rw [isEmbedding_toContinuousMap.tendsto_nhds_iff, ContinuousMap.tendsto_nhds_compactOpen]
  intro K hK U hU hZU
  obtain ⟨T, hT⟩ := hK.isBounded.subset_closedBall 0
  obtain ⟨n, hn⟩ := exists_nat_gt (|T| / σ)
  have hn0 : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) hn
  have hTn : |T| < σ * n := by rwa [div_lt_iff₀ hσ, mul_comm] at hn
  have hdiv : ∀ (X : OneParam G) (t : ℝ), X t = X (t / n) ^ n := fun X t => by
    rw [← map_natCast_mul, mul_div_cancel₀ t hn0.ne']
  have hK' : IsCompact ((fun t : ℝ => t / n) '' K) := hK.image (continuous_id.div_const _)
  have hK'σ : (fun t : ℝ => t / n) '' K ⊆ Icc (-σ) σ := by
    rintro _ ⟨t, ht, rfl⟩
    have h1 := hT ht
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at h1
    rw [mem_Icc, ← abs_le, abs_div, Nat.abs_cast, div_le_iff₀ hn0]
    linarith [le_abs_self T]
  have hmaps : MapsTo Z ((fun t : ℝ => t / n) '' K) ((fun g : G => g ^ n) ⁻¹' U) := by
    rintro _ ⟨t, ht, rfl⟩
    show Z (t / n) ^ n ∈ U
    rw [← hdiv]
    exact hZU ht
  obtain ⟨W, hW, hWU⟩ := compact_open_separated_mul_right (hK'.image Z.continuous)
    (hU.preimage (continuous_pow n)) (image_subset_iff.2 hmaps)
  obtain ⟨δ, hδ, hδW⟩ := N.hasBasis.mem_iff.1 hW
  filter_upwards [h δ hδ] with a ha
  intro t ht
  have hs : t / n ∈ (fun t : ℝ => t / n) '' K := ⟨t, ht, rfl⟩
  have hw : (Z (t / n))⁻¹ * f a (t / n) ∈ W := hδW (ha _ (hK'σ hs))
  have hmem : f a (t / n) ∈ (fun g : G => g ^ n) ⁻¹' U :=
    hWU (Set.mem_mul.2 ⟨Z (t / n), ⟨t / n, hs, rfl⟩, _, hw, mul_inv_cancel_left _ _⟩)
  show f a t ∈ U
  rw [hdiv]
  exact hmem

theorem eventually_supN_le {α : Type*} {l : Filter α} (N : WeakGleasonNorm G)
    {f : α → OneParam G} {Z : OneParam G} (h : Tendsto f l (𝓝 Z)) {r : ℝ} (hr : N.supN Z < r) :
    ∀ᶠ a in l, N.supN (f a) ≤ r := by
  have h' := isEmbedding_toContinuousMap.tendsto_nhds_iff.1 h
  filter_upwards [N.eventually_d_lt_of_tendsto h' isCompact_Icc (sub_pos.2 hr)] with a ha
  refine N.supN_le fun t ht => ?_
  have h1 : N.nrm ((Z t)⁻¹ * f a t) < r - N.supN Z := ha t ht
  have h2 := N.nrm_le_supN Z ht
  calc N.nrm (f a t) = N.nrm (Z t * ((Z t)⁻¹ * f a t)) := by rw [mul_inv_cancel_left]
    _ ≤ N.nrm (Z t) + N.nrm ((Z t)⁻¹ * f a t) := N.nrm_mul_le _ _
    _ ≤ r := by linarith

end Helpers

variable {G : Type*} [Group G] [TopologicalSpace G]

theorem continuous_neg' : Continuous (fun X : OneParam G => -X) := by
  rw [isEmbedding_toContinuousMap.continuous_iff]
  exact (ContinuousMap.continuous_precomp ⟨fun t : ℝ => -t, continuous_neg⟩).comp
    isEmbedding_toContinuousMap.continuous

theorem continuous_smul' [IsTopologicalGroup G] :
    Continuous (fun p : ℝ × OneParam G => p.1 • p.2) := by
  rw [isEmbedding_toContinuousMap.continuous_iff]
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  exact continuous_eval'.comp ((continuous_snd.comp continuous_fst).prodMk
    ((continuous_fst.comp continuous_fst).mul continuous_snd))

theorem supN_mem_nhds [IsTopologicalGroup G]
    (N : GleasonNorm G) {r : ℝ} (hr : 0 < r) :
    {X : OneParam G | N.supN X ≤ r} ∈ 𝓝 (0 : OneParam G) := by
  filter_upwards [N.eventually_d_lt_of_tendsto
    (isEmbedding_toContinuousMap.continuous.tendsto (0 : OneParam G)) isCompact_Icc hr] with X hX
  refine N.supN_le fun t ht => ?_
  have h1 : N.nrm (1⁻¹ * X t) < r := hX t ht
  rw [inv_one, one_mul] at h1
  exact h1.le

theorem continuous_add' [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    (N : GleasonNorm G) :
    Continuous (fun p : OneParam G × OneParam G => p.1 + p.2) := by
  obtain ⟨ε, hε, K, hK, hT⟩ := exists_trotter_bound N
  have hP : ∀ n : ℕ, Continuous (fun p : OneParam G × OneParam G =>
      (⟨fun t => (p.1 (t / n) * p.2 (t / n)) ^ n,
        ((p.1.continuous.comp (continuous_id.div_const _)).mul
          (p.2.continuous.comp (continuous_id.div_const _))).pow n⟩ : C(ℝ, G))) := by
    intro n
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    exact ((continuous_eval'.comp ((continuous_fst.comp continuous_fst).prodMk
      (continuous_snd.div_const _))).mul (continuous_eval'.comp
      ((continuous_snd.comp continuous_fst).prodMk (continuous_snd.div_const _)))).pow n
  rw [continuous_iff_continuousAt]
  rintro ⟨X₀, Y₀⟩
  have hsm : ∀ Z : OneParam G, ∀ᶠ c in 𝓝 (0 : ℝ), N.supN (c • Z) ≤ ε / 2 := by
    intro Z
    have h : Tendsto (fun c : ℝ => c • Z) (𝓝 0) (𝓝 ((0 : ℝ) • Z)) :=
      (continuous_smul'.comp (continuous_id.prodMk continuous_const) :
        Continuous fun c : ℝ => c • Z).tendsto 0
    rw [zero_smul'] at h
    exact h (supN_mem_nhds N (half_pos hε))
  obtain ⟨c, hc, hcX, hcY⟩ : ∃ c : ℝ, 0 < c ∧ N.supN (c • X₀) ≤ ε / 2 ∧
      N.supN (c • Y₀) ≤ ε / 2 := by
    have hpos : ∀ᶠ c in 𝓝[>] (0 : ℝ), 0 < c := self_mem_nhdsWithin
    exact (hpos.and (((hsm X₀).and (hsm Y₀)).filter_mono nhdsWithin_le_nhds)).exists
  have tX : Tendsto (fun p : OneParam G × OneParam G => c • p.1) (𝓝 (X₀, Y₀)) (𝓝 (c • X₀)) :=
    (continuous_smul'.comp (continuous_const.prodMk continuous_fst)).tendsto (X₀, Y₀)
  have tY : Tendsto (fun p : OneParam G × OneParam G => c • p.2) (𝓝 (X₀, Y₀)) (𝓝 (c • Y₀)) :=
    (continuous_smul'.comp (continuous_const.prodMk continuous_snd)).tendsto (X₀, Y₀)
  have eX := eventually_supN_le N.toWeakGleasonNorm tX (lt_of_le_of_lt hcX (half_lt_self hε))
  have eY := eventually_supN_le N.toWeakGleasonNorm tY (lt_of_le_of_lt hcY (half_lt_self hε))
  refine tendsto_of_forall_d N.toWeakGleasonNorm hc fun δ hδ => ?_
  obtain ⟨n, hn⟩ := exists_nat_gt (3 * K * ε * ε / δ)
  have hn0 : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) hn
  have hn1 : 1 ≤ n := Nat.cast_pos.mp hn0
  have hKn : K * ε * ε / n < δ / 3 := by
    rw [div_lt_iff₀ hδ] at hn
    rw [div_lt_iff₀ hn0]
    linarith
  have eP := N.eventually_d_lt_of_tendsto (((hP n).tendsto (c • X₀, c • Y₀)).comp
    (tX.prodMk_nhds tY)) (isCompact_Icc : IsCompact (Icc (-1 : ℝ) 1))
    (by positivity : (0 : ℝ) < δ / 3)
  filter_upwards [eX, eY, eP] with p hpX hpY hpP
  intro s hs
  show N.d ((X₀ + Y₀) s) ((p.1 + p.2) s) < δ
  have hu : s / c ∈ Icc (-1 : ℝ) 1 := by
    rw [mem_Icc, ← abs_le, abs_div, abs_of_pos hc, div_le_one hc, abs_le]
    exact hs
  have key : ∀ Z W : OneParam G, (Z + W) s = (c • Z + c • W) (s / c) := by
    intro Z W
    rw [← smul_add' N, smul_apply, mul_div_cancel₀ s hc.ne']
  rw [key X₀ Y₀, key p.1 p.2]
  have hbd : ∀ a b : ℝ, 0 ≤ a → a ≤ ε → 0 ≤ b → b ≤ ε → K * a * b / n ≤ K * ε * ε / n := by
    intro a b ha0 ha hb0 hb
    apply div_le_div_of_nonneg_right _ hn0.le
    exact mul_le_mul (mul_le_mul_of_nonneg_left ha hK.le) hb hb0 (by positivity)
  have hε2 : ε / 2 ≤ ε := half_le_self hε.le
  have h1 := hT (c • X₀) (c • Y₀) (hcX.trans hε2) (hcY.trans hε2) (s / c) hu n hn1
  have h2 := hT (c • p.1) (c • p.2) hpX hpY (s / c) hu n hn1
  have h3 : N.d (((c • X₀) (s / c / n) * (c • Y₀) (s / c / n)) ^ n)
      (((c • p.1) (s / c / n) * (c • p.2) (s / c / n)) ^ n) < δ / 3 := hpP (s / c) hu
  have b1 := hbd _ _ (N.supN_nonneg _) (hcX.trans hε2) (N.supN_nonneg _) (hcY.trans hε2)
  have b2 := hbd _ _ (N.supN_nonneg _) hpX (N.supN_nonneg _) hpY
  rw [N.d_comm] at h2
  have t1 := N.d_triangle ((c • X₀ + c • Y₀) (s / c))
    (((c • X₀) (s / c / n) * (c • Y₀) (s / c / n)) ^ n) ((c • p.1 + c • p.2) (s / c))
  have t2 := N.d_triangle (((c • X₀) (s / c / n) * (c • Y₀) (s / c / n)) ^ n)
    (((c • p.1) (s / c / n) * (c • p.2) (s / c / n)) ^ n) ((c • p.1 + c • p.2) (s / c))
  linarith

theorem exists_supN_subset [IsTopologicalGroup G]
    (N : GleasonNorm G) {V : Set (OneParam G)} (hV : V ∈ 𝓝 (0 : OneParam G)) :
    ∃ r > 0, {X : OneParam G | N.supN X ≤ r} ⊆ V := by
  have hb : (⨅ r ∈ Ioi (0 : ℝ), 𝓟 {X : OneParam G | N.supN X ≤ r}).HasBasis
      (fun r => r ∈ Ioi (0 : ℝ)) (fun r => {X : OneParam G | N.supN X ≤ r}) := by
    refine hasBasis_biInf_principal ?_ ⟨1, one_pos⟩
    intro a ha b hb
    refine ⟨min a b, lt_min ha hb, fun X hX => ?_, fun X hX => ?_⟩
    · exact show N.supN X ≤ a from (show N.supN X ≤ min a b from hX).trans (min_le_left _ _)
    · exact show N.supN X ≤ b from (show N.supN X ≤ min a b from hX).trans (min_le_right _ _)
  have ht : Tendsto id (⨅ r ∈ Ioi (0 : ℝ), 𝓟 {X : OneParam G | N.supN X ≤ r}) (𝓝 0) := by
    refine tendsto_of_forall_d N.toWeakGleasonNorm one_pos fun δ hδ => ?_
    refine hb.eventually_iff.2 ⟨δ / 2, half_pos hδ, fun X hX t ht => ?_⟩
    have h1 := N.nrm_le_supN X ht
    have h2 : N.supN X ≤ δ / 2 := hX
    show N.nrm (1⁻¹ * X t) < δ
    rw [inv_one, one_mul]
    linarith
  obtain ⟨r, hr, hrV⟩ := hb.mem_iff.1 (ht hV)
  exact ⟨r, hr, hrV⟩

theorem exists_isCompact_supN [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    (N : GleasonNorm G) :
    ∃ r₀ > 0, ∀ r ≤ r₀, IsCompact {X : OneParam G | N.supN X ≤ r} := by
  obtain ⟨rc, hrc, hcpt⟩ := N.exists_isCompact
  have hC := N.C_pos
  refine ⟨min rc (1 / (2 * N.C ^ 2)), lt_min hrc (by positivity), fun r hr => ?_⟩
  have hr1 : r ≤ rc := hr.trans (min_le_left _ _)
  have hr2 : r ≤ 1 / (2 * N.C ^ 2) := hr.trans (min_le_right _ _)
  have hQ : IsCompact {g : G | N.nrm g ≤ r} :=
    hcpt.of_isClosed_subset (isClosed_le N.continuous_nrm continuous_const)
      fun g hg => le_trans hg hr1
  have hlip : ∀ f : ℝ → G, (∀ s t, f (s + t) = f s * f t) →
      (∀ t ∈ Icc (-1 : ℝ) 1, N.nrm (f t) ≤ r) →
      ∀ x y, |y - x| ≤ 1 → N.d (f x) (f y) ≤ 2 * N.C * r * |y - x| := by
    intro f hf hb x y hxy
    have h1 : f y = f x * f (y - x) := by
      rw [← hf]
      congr 1
      ring
    have h2 := N.nrm_le_of_map_add hf one_pos hr2 (fun t ht => hb t (abs_le.1 ht)) hxy
    rw [div_one] at h2
    show N.nrm ((f x)⁻¹ * f y) ≤ _
    rw [h1, inv_mul_cancel_left]
    exact h2
  have hsmall : ∀ x : ℝ, ∀ δ > 0, ∀ᶠ y in 𝓝 x, |y - x| ≤ 1 ∧ 2 * N.C * r * |y - x| < δ := by
    intro x δ hδ
    have h1 : Tendsto (fun y : ℝ => 2 * N.C * r * |y - x|) (𝓝 x) (𝓝 (2 * N.C * r * |x - x|)) :=
      (continuous_const.mul ((continuous_id.sub continuous_const).abs)).tendsto x
    rw [sub_self, abs_zero, mul_zero] at h1
    filter_upwards [Metric.closedBall_mem_nhds x one_pos, h1.eventually (gt_mem_nhds hδ)]
      with y hy1 hy2
    rw [Metric.mem_closedBall, Real.dist_eq] at hy1
    exact ⟨hy1, hy2⟩
  have hcont : ∀ f : ℝ → G, (∀ s t, f (s + t) = f s * f t) →
      (∀ t ∈ Icc (-1 : ℝ) 1, N.nrm (f t) ≤ r) → Continuous f := by
    intro f hf hb
    rw [continuous_iff_continuousAt]
    intro x
    refine (N.nhds_basis_d (f x)).tendsto_right_iff.2 fun δ hδ => ?_
    filter_upwards [hsmall x δ hδ] with y hy
    exact lt_of_le_of_lt (hlip f hf hb x y hy.1) hy.2
  have himage : (fun X : OneParam G => (X : ℝ → G)) '' {X : OneParam G | N.supN X ≤ r} =
      {f : ℝ → G | (∀ s t, f (s + t) = f s * f t) ∧ ∀ t ∈ Icc (-1 : ℝ) 1, N.nrm (f t) ≤ r} := by
    ext f
    constructor
    · rintro ⟨X, hX, rfl⟩
      exact ⟨X.map_add, fun t ht => (N.nrm_le_supN X ht).trans hX⟩
    · rintro ⟨hf, hb⟩
      exact ⟨⟨⟨f, hcont f hf hb⟩, hf⟩, N.supN_le hb, rfl⟩
  have hpi : (fun X : OneParam G => (X : ℝ → G)) '' {X : OneParam G | N.supN X ≤ r} ⊆
      Set.pi univ fun t => (fun g : G => g ^ (⌈|t|⌉₊ + 1)) '' {g | N.nrm g ≤ r} := by
    rintro _ ⟨X, hX, rfl⟩ t -
    have hn0 : (0 : ℝ) < ((⌈|t|⌉₊ + 1 : ℕ) : ℝ) := by positivity
    refine ⟨X (t / ((⌈|t|⌉₊ + 1 : ℕ) : ℝ)), (N.nrm_le_supN X ?_).trans hX, ?_⟩
    · rw [mem_Icc, ← abs_le, abs_div, Nat.abs_cast, div_le_one hn0]
      have := Nat.le_ceil |t|
      push_cast
      linarith
    · show X (t / ((⌈|t|⌉₊ + 1 : ℕ) : ℝ)) ^ (⌈|t|⌉₊ + 1) = X t
      rw [← map_natCast_mul, mul_div_cancel₀ t hn0.ne']
  have hclosed : IsClosed
      {f : ℝ → G | (∀ s t, f (s + t) = f s * f t) ∧ ∀ t ∈ Icc (-1 : ℝ) 1, N.nrm (f t) ≤ r} := by
    rw [ofPred_and]
    refine IsClosed.inter ?_ ?_
    · simp only [ofPred_forall]
      exact isClosed_iInter fun s => isClosed_iInter fun t =>
        isClosed_eq (continuous_apply _) ((continuous_apply s).mul (continuous_apply t))
    · simp only [ofPred_forall]
      exact isClosed_iInter fun t => isClosed_iInter fun _ =>
        isClosed_le (N.continuous_nrm.comp (continuous_apply t)) continuous_const
  have hAc : IsCompact ((fun X : OneParam G => (X : ℝ → G)) '' {X : OneParam G | N.supN X ≤ r}) := by
    rw [himage] at hpi ⊢
    exact (isCompact_univ_pi fun t => hQ.image (continuous_pow _)).of_isClosed_subset hclosed hpi
  rw [isEmbedding_toContinuousMap.isInducing.isCompact_iff]
  let _ := N.toPseudoMetricSpace
  refine ArzelaAscoli.isCompact_of_equicontinuous _ ?_ ?_
  · rw [image_image]
    exact hAc
  · intro x
    rw [Metric.equicontinuousAt_iff_right]
    intro δ hδ
    filter_upwards [hsmall x δ hδ] with y hy
    rintro ⟨_, X, hX, rfl⟩
    exact lt_of_le_of_lt (hlip X X.map_add (fun t ht => (N.nrm_le_supN X ht).trans hX) x y hy.1)
      hy.2

end OneParam

end Bost.LieQuotient.Gleason
