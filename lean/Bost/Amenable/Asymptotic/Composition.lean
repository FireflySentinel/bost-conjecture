module

public import Bost.Amenable.Asymptotic.Reparametrization
public import Bost.Amenable.Asymptotic.UniformAsymptotics
public import Bost.Amenable.Asymptotic.DenseExtension
public import Bost.Amenable.Asymptotic.Representation

@[expose] public section

noncomputable section
open Set Filter Topology BoundedContinuousFunction Pointwise

namespace Bost.Asymptotic

variable {G A B C : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SigmaCompactSpace G] [NonUnitalCStarAlgebra A]
  [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra C]
  {α : IsometricAction ℂ G A} {β : IsometricAction ℂ G B} {γ : IsometricAction ℂ G C}
  [α.StronglyContinuous] [β.StronglyContinuous] [γ.StronglyContinuous] [γ.PreservesStar]

local notation "T" => Set.Ici (1 : ℝ)

structure CompositionTime (φ : AsymptoticMorphism α β) (ψ : AsymptoticMorphism β γ) (d : ℕ → A)
    (s : T → T) : Prop where
  contraction (x y : StarExpr) (ε : ℝ) (hε : 0 < ε) : ∀ᶠ t in atTop,
    ‖ψ.map (s t) (φ.map t (x.eval d)) - ψ.map (s t) (φ.map t (y.eval d))‖ ≤
      ‖x.eval d - y.eval d‖ + ε
  mul (x y : StarExpr) : Tendsto (fun t => ψ.map (s t) (φ.map t ((x.mul y).eval d)) -
    ψ.map (s t) (φ.map t (x.eval d)) * ψ.map (s t) (φ.map t (y.eval d))) atTop (𝓝 0)
  add (x y : StarExpr) : Tendsto (fun t => ψ.map (s t) (φ.map t ((x.add y).eval d)) -
    ψ.map (s t) (φ.map t (x.eval d)) - ψ.map (s t) (φ.map t (y.eval d))) atTop (𝓝 0)
  smul (p q : ℚ) (x : StarExpr) :
    Tendsto (fun t => ψ.map (s t) (φ.map t ((StarExpr.smul p q x).eval d)) -
      StarExpr.scalar p q • ψ.map (s t) (φ.map t (x.eval d))) atTop (𝓝 0)
  star (x : StarExpr) : Tendsto (fun t => ψ.map (s t) (φ.map t (x.adj.eval d)) -
    star (ψ.map (s t) (φ.map t (x.eval d)))) atTop (𝓝 0)
  equivariant (g : G) (x y : StarExpr) (ε : ℝ) (hε : 0 < ε) : ∀ᶠ t in atTop,
    ‖γ g (ψ.map (s t) (φ.map t (x.eval d))) - ψ.map (s t) (φ.map t (y.eval d))‖ ≤
      ‖α g (x.eval d) - y.eval d‖ + ε
  bounded (x : StarExpr) (hs : Continuous s) : ∃ M : ℝ, ∀ t, ‖ψ.map (s t) (φ.map t (x.eval d))‖ ≤ M

omit [γ.StronglyContinuous] [γ.PreservesStar] [T2Space G] [LocallyCompactSpace G] [IsTopologicalGroup G] in
theorem exists_compositionTime [WeaklyLocallyCompactSpace G] (φ : AsymptoticMorphism α β)
    (ψ : AsymptoticMorphism β γ) (d : ℕ → A) :
    ∃ r : T → ℝ, HasContinuousBound r ∧
      ∀ s : T → T, (∀ t, r t ≤ s t) → CompositionTime φ ψ d s := by
  have : Nonempty StarExpr := ⟨.gen 0⟩
  obtain ⟨e, he⟩ := exists_surjective_nat StarExpr
  let K (n : ℕ) : Set G := insert 1 (CompactExhaustion.choice G n)
  have hK (n : ℕ) : IsCompact (K n) := ((CompactExhaustion.choice G).isCompact n).insert 1
  let J (n : ℕ) : Set T := Subtype.val ⁻¹' Icc (n : ℝ) (n + 1)
  have hJ (n : ℕ) : IsCompact (J n) :=
    (isClosed_Ici.isClosedEmbedding_subtypeVal).isCompact_preimage isCompact_Icc
  have hαc (a : A) : Continuous fun g : G => α g a :=
    IsometricAction.StronglyContinuous.continuous_orbit (α := α) a
  let S (n : ℕ) : Set B := ⋃ i ∈ Finset.range (n + 1),
    (fun z : G × T => φ.map z.2 (α z.1 ((e i).eval d))) '' (K n ×ˢ J n)
  have hS (n : ℕ) : IsCompact (S n) := (Finset.range (n + 1)).isCompact_biUnion fun i _ =>
    ((hK n).prod (hJ n)).image (φ.continuous_uncurry.comp
      (continuous_snd.prodMk ((hαc _).comp continuous_fst)))
  let c (x : StarExpr) : ℂ := match x with
    | .smul p q _ => StarExpr.scalar p q
    | _ => 0
  let Λ (n : ℕ) : Set ℂ := (fun k => c (e k)) '' Iic n
  have hΛ (n : ℕ) : IsCompact (Λ n) := ((finite_Iic n).image _).isCompact
  have hβ : Continuous fun z : G × B => β z.1 z.2 := by
    refine continuous_iff_continuousAt.mpr fun z₀ => tendsto_iff_norm_sub_tendsto_zero.mpr ?_
    have h1 : Tendsto (fun z : G × B => ‖z.2 - z₀.2‖) (𝓝 z₀) (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp (continuous_snd.tendsto z₀)
    have h2 : Tendsto (fun z : G × B => ‖β z.1 z₀.2 - β z₀.1 z₀.2‖) (𝓝 z₀) (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp (((IsometricAction.StronglyContinuous.continuous_orbit
        (α := β) z₀.2).comp continuous_fst).tendsto z₀)
    have h3 := h1.add h2
    rw [add_zero] at h3
    refine squeeze_zero (fun _ => norm_nonneg _) (fun z => ?_) h3
    refine (norm_sub_le_norm_sub_add_norm_sub _ (β z.1 z₀.2) _).trans (add_le_add ?_ le_rfl)
    rw [← map_sub, β.norm_toMonoidHom]
  let Q (n : ℕ) : Set B := S n ∪ (fun z : B × B => z.1 * z.2) '' (S n ×ˢ S n) ∪
    (fun z : B × B => z.1 + z.2) '' (S n ×ˢ S n) ∪ (fun z : ℂ × B => z.1 • z.2) '' (Λ n ×ˢ S n) ∪
    Star.star '' S n ∪ (fun z : G × B => β z.1 z.2) '' (K n ×ˢ S n)
  have hQ (n : ℕ) : IsCompact (Q n) :=
    (((((hS n).union (((hS n).prod (hS n)).image (continuous_fst.mul continuous_snd))).union
      (((hS n).prod (hS n)).image (continuous_fst.add continuous_snd))).union
      (((hΛ n).prod (hS n)).image (continuous_fst.smul continuous_snd))).union
      ((hS n).image continuous_star)).union (((hK n).prod (hS n)).image hβ)
  have hε (n : ℕ) : (0 : ℝ) < 1 / ((n : ℝ) + 1) := Nat.one_div_pos_of_nat
  have hgood (n : ℕ) : ∀ᶠ u in atTop,
      (∀ z ∈ Q n ×ˢ Q n, ‖ψ.map u (z.1 - z.2) - (ψ.map u z.1 - ψ.map u z.2)‖ < 1 / ((n : ℝ) + 1)) ∧
      (∀ z ∈ Q n - Q n, ‖ψ.map u z‖ < ‖z‖ + 1 / ((n : ℝ) + 1)) ∧
      (∀ z ∈ S n ×ˢ S n, ‖ψ.map u (z.1 * z.2) - ψ.map u z.1 * ψ.map u z.2‖ < 1 / ((n : ℝ) + 1)) ∧
      (∀ z ∈ S n ×ˢ S n, ‖ψ.map u (z.1 + z.2) - ψ.map u z.1 - ψ.map u z.2‖ < 1 / ((n : ℝ) + 1)) ∧
      (∀ z ∈ Λ n ×ˢ S n, ‖ψ.map u (z.1 • z.2) - z.1 • ψ.map u z.2‖ < 1 / ((n : ℝ) + 1)) ∧
      (∀ z ∈ S n, ‖ψ.map u (Star.star z) - Star.star (ψ.map u z)‖ < 1 / ((n : ℝ) + 1)) ∧
      (∀ z ∈ K n ×ˢ S n, ‖ψ.map u (β z.1 z.2) - γ z.1 (ψ.map u z.2)‖ < 1 / ((n : ℝ) + 1)) ∧
      (∀ z ∈ S n, ‖ψ.map u z‖ < ‖z‖ + 1 / ((n : ℝ) + 1)) := by
    have h1 := ψ.eventually_forall_sub ((hQ n).prod (hQ n)) (hε n)
    have hsub : IsCompact (Q n - Q n) := by
      rw [← image2_sub, ← image_prod]
      exact ((hQ n).prod (hQ n)).image (continuous_fst.sub continuous_snd)
    have h2 := ψ.eventually_forall_norm_lt hsub (hε n)
    have h3 := ψ.eventually_forall_mul ((hS n).prod (hS n)) (hε n)
    have h4 := ψ.eventually_forall_add ((hS n).prod (hS n)) (hε n)
    have h5 := ψ.eventually_forall_smul ((hΛ n).prod (hS n)) (hε n)
    have h6 := ψ.eventually_forall_star (hS n) (hε n)
    have h7 := ψ.eventually_forall_equivariant ((hK n).prod (hS n)) (hε n)
    have h8 := ψ.eventually_forall_norm_lt (hS n) (hε n)
    filter_upwards [h1, h2, h3, h4, h5, h6, h7, h8] with u h1 h2 h3 h4 h5 h6 h7 h8
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
  have hτ (n : ℕ) := eventually_atTop.mp (hgood n)
  choose τ hτ using hτ
  refine ⟨fun t => (τ ⌊(t : ℝ)⌋₊ : ℝ), hasContinuousBound_floor fun k => (τ k : ℝ),
    fun s hs => ?_⟩
  have hmain : ∀ᶠ t : T in atTop, ∀ N : ℕ, N = ⌊(t : ℝ)⌋₊ →
      (∀ i ≤ N, ∀ g ∈ K N, φ.map t (α g ((e i).eval d)) ∈ S N) := by
    refine Eventually.of_forall fun t N hN i hi g hg => ?_
    refine mem_iUnion₂.mpr ⟨i, Finset.mem_range.mpr (Nat.lt_succ_of_le hi), (g, t), ⟨hg, ?_⟩, rfl⟩
    change (t : ℝ) ∈ Icc (N : ℝ) (N + 1)
    rw [hN]
    exact ⟨Nat.floor_le (zero_le_one.trans t.property), (Nat.lt_floor_add_one _).le⟩
  have hfloor : Tendsto (fun t : T => ⌊(t : ℝ)⌋₊) atTop atTop := by
    refine tendsto_atTop.mpr fun n => ?_
    filter_upwards [eventually_ge_atTop (⟨max 1 n, le_max_left _ _⟩ : T)] with t ht
    exact Nat.le_floor ((le_max_right _ _).trans ht)
  have h1K (n : ℕ) : (1 : G) ∈ K n := mem_insert _ _
  have hα1 (a : A) : α 1 a = a := DFunLike.congr_fun (map_one α.toMonoidHom) a
  have hbase (t : T) (i : ℕ) (hi : i ≤ ⌊(t : ℝ)⌋₊) : φ.map t ((e i).eval d) ∈ S ⌊(t : ℝ)⌋₊ := by
    refine mem_iUnion₂.mpr ⟨i, Finset.mem_range.mpr (Nat.lt_succ_of_le hi), (1, t),
      ⟨h1K _, ⟨Nat.floor_le (zero_le_one.trans t.property), (Nat.lt_floor_add_one _).le⟩⟩, ?_⟩
    change φ.map t (α 1 ((e i).eval d)) = φ.map t ((e i).eval d)
    rw [hα1]
  have hev (i j k : ℕ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ t : T in atTop,
      i ≤ ⌊(t : ℝ)⌋₊ ∧ j ≤ ⌊(t : ℝ)⌋₊ ∧ k ≤ ⌊(t : ℝ)⌋₊ ∧ 1 / ((⌊(t : ℝ)⌋₊ : ℝ) + 1) < ε := by
    have h := Metric.tendsto_nhds.mp
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)) ε hε
    filter_upwards [hfloor.eventually (eventually_ge_atTop (max i (max j k))),
      hfloor.eventually h] with t h1 h2
    rw [dist_zero_right, Real.norm_of_nonneg Nat.one_div_pos_of_nat.le] at h2
    exact ⟨(le_max_left _ _).trans h1, ((le_max_left _ _).trans (le_max_right _ _)).trans h1,
      ((le_max_right _ _).trans (le_max_right _ _)).trans h1, h2⟩
  have hsmall (f : T → C) (h : ∀ ε > (0 : ℝ), ∀ᶠ t in atTop, ‖f t‖ ≤ ε) :
      Tendsto f atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [h (ε / 2) (half_pos hε)] with t ht
    rw [dist_zero_right]
    exact ht.trans_lt (half_lt_self hε)
  have hnorm (f : T → B) (hf : Tendsto f atTop (𝓝 0)) (M : ℝ) {ε : ℝ} (hε : 0 < ε)
      (z : T → B) (hz : ∀ t, ‖z t‖ ≤ ‖f t‖ + M) : ∀ᶠ t in atTop, ‖z t‖ ≤ M + ε := by
    filter_upwards [Metric.tendsto_nhds.mp hf ε hε] with t ht
    rw [dist_zero_right] at ht
    linarith [hz t]
  have hcore (t : T) (u v : B) (hu : u ∈ Q ⌊(t : ℝ)⌋₊) (hv : v ∈ Q ⌊(t : ℝ)⌋₊) :
      ‖ψ.map (s t) u - ψ.map (s t) v‖ ≤ ‖u - v‖ + 2 * (1 / ((⌊(t : ℝ)⌋₊ : ℝ) + 1)) := by
    have h := hτ ⌊(t : ℝ)⌋₊ (s t) (hs t)
    have h1 := h.1 (u, v) ⟨hu, hv⟩
    have h2 := h.2.1 (u - v) (sub_mem_sub hu hv)
    have h3 := norm_le_norm_add_norm_sub (ψ.map (s t) (u - v)) (ψ.map (s t) u - ψ.map (s t) v)
    dsimp only at h1
    linarith
  have hsub_contraction (x y : A) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ t in atTop,
      ‖φ.map t x - φ.map t y‖ ≤ ‖x - y‖ + ε := by
    have h1 := φ.asymptotic_add (x - y) y
    rw [sub_add_cancel] at h1
    filter_upwards [Metric.tendsto_nhds.mp h1 (ε / 2) (half_pos hε),
      φ.eventually_norm_lt (x - y) (half_pos hε)] with t h1 h2
    rw [dist_zero_right] at h1
    have h3 := norm_le_norm_add_norm_sub' (φ.map t x - φ.map t y) (φ.map t (x - y))
    rw [sub_right_comm] at h1
    linarith
  have hS_Q (n : ℕ) : S n ⊆ Q n := fun z hz =>
    Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hz))))
  refine ⟨fun x y ε hε => ?_, fun x y => hsmall _ fun ε hε => ?_,
    fun x y => hsmall _ fun ε hε => ?_, fun p q x => hsmall _ fun ε hε => ?_,
    fun x => hsmall _ fun ε hε => ?_, fun g x y ε hε => ?_, fun x hsc => ?_⟩
  · obtain ⟨i, rfl⟩ := he x
    obtain ⟨j, rfl⟩ := he y
    filter_upwards [hev i j 0 (show 0 < ε / 4 by positivity),
      hsub_contraction ((e i).eval d) ((e j).eval d) (half_pos hε)] with t ht hc
    obtain ⟨hi, hj, -, hsm⟩ := ht
    have h := hcore t _ _ (hS_Q _ (hbase t i hi)) (hS_Q _ (hbase t j hj))
    linarith
  · obtain ⟨i, rfl⟩ := he x
    obtain ⟨j, rfl⟩ := he y
    obtain ⟨k, hk⟩ := he ((e i).mul (e j))
    have hz := φ.asymptotic_mul ((e i).eval d) ((e j).eval d)
    filter_upwards [hev i j k (show 0 < ε / 8 by positivity),
      Metric.tendsto_nhds.mp hz (ε / 4) (by positivity)] with t ht hc
    obtain ⟨hi, hj, hk', hsm⟩ := ht
    rw [dist_zero_right] at hc
    have hmk : φ.map t (((e i).mul (e j)).eval d) ∈ S ⌊(t : ℝ)⌋₊ := hk ▸ hbase t k hk'
    have h1 := hcore t _ (φ.map t ((e i).eval d) * φ.map t ((e j).eval d)) (hS_Q _ hmk)
      (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
        ⟨(_, _), ⟨hbase t i hi, hbase t j hj⟩, rfl⟩)))))
    have h2 := (hτ ⌊(t : ℝ)⌋₊ (s t) (hs t)).2.2.1 (_, _) ⟨hbase t i hi, hbase t j hj⟩
    have h3 := norm_sub_le_norm_sub_add_norm_sub
      (ψ.map (s t) (φ.map t (((e i).mul (e j)).eval d)))
      (ψ.map (s t) (φ.map t ((e i).eval d) * φ.map t ((e j).eval d)))
      (ψ.map (s t) (φ.map t ((e i).eval d)) * ψ.map (s t) (φ.map t ((e j).eval d)))
    change ‖φ.map t (((e i).mul (e j)).eval d) - _‖ < ε / 4 at hc
    dsimp only at h2
    linarith
  · obtain ⟨i, rfl⟩ := he x
    obtain ⟨j, rfl⟩ := he y
    obtain ⟨k, hk⟩ := he ((e i).add (e j))
    have hz := φ.asymptotic_add ((e i).eval d) ((e j).eval d)
    filter_upwards [hev i j k (show 0 < ε / 8 by positivity),
      Metric.tendsto_nhds.mp hz (ε / 4) (by positivity)] with t ht hc
    obtain ⟨hi, hj, hk', hsm⟩ := ht
    rw [dist_zero_right, sub_sub] at hc
    have hmk : φ.map t (((e i).add (e j)).eval d) ∈ S ⌊(t : ℝ)⌋₊ := hk ▸ hbase t k hk'
    have h1 := hcore t _ (φ.map t ((e i).eval d) + φ.map t ((e j).eval d)) (hS_Q _ hmk)
      (Or.inl (Or.inl (Or.inl (Or.inr ⟨(_, _), ⟨hbase t i hi, hbase t j hj⟩, rfl⟩))))
    have h2 := (hτ ⌊(t : ℝ)⌋₊ (s t) (hs t)).2.2.2.1 (_, _) ⟨hbase t i hi, hbase t j hj⟩
    rw [sub_sub]
    have h3 := norm_sub_le_norm_sub_add_norm_sub
      (ψ.map (s t) (φ.map t (((e i).add (e j)).eval d)))
      (ψ.map (s t) (φ.map t ((e i).eval d) + φ.map t ((e j).eval d)))
      (ψ.map (s t) (φ.map t ((e i).eval d)) + ψ.map (s t) (φ.map t ((e j).eval d)))
    change ‖φ.map t (((e i).add (e j)).eval d) - _‖ < ε / 4 at hc
    dsimp only at h2
    rw [sub_sub] at h2
    linarith
  · obtain ⟨i, rfl⟩ := he x
    obtain ⟨k, hk⟩ := he (.smul p q (e i))
    have hz := φ.asymptotic_smul (StarExpr.scalar p q) ((e i).eval d)
    filter_upwards [hev i k k (show 0 < ε / 8 by positivity),
      Metric.tendsto_nhds.mp hz (ε / 4) (by positivity)] with t ht hc
    obtain ⟨hi, hk', -, hsm⟩ := ht
    rw [dist_zero_right] at hc
    have hmk : φ.map t ((StarExpr.smul p q (e i)).eval d) ∈ S ⌊(t : ℝ)⌋₊ := hk ▸ hbase t k hk'
    have hcΛ : StarExpr.scalar p q ∈ Λ ⌊(t : ℝ)⌋₊ := ⟨k, hk', by
      change c (e k) = _
      rw [hk]⟩
    have h1 := hcore t _ (StarExpr.scalar p q • φ.map t ((e i).eval d)) (hS_Q _ hmk)
      (Or.inl (Or.inl (Or.inr ⟨(_, _), ⟨hcΛ, hbase t i hi⟩, rfl⟩)))
    have h2 : ‖ψ.map (s t) (StarExpr.scalar p q • φ.map t ((e i).eval d)) -
        StarExpr.scalar p q • ψ.map (s t) (φ.map t ((e i).eval d))‖ <
          1 / ((⌊(t : ℝ)⌋₊ : ℝ) + 1) :=
      (hτ ⌊(t : ℝ)⌋₊ (s t) (hs t)).2.2.2.2.1 (_, _) ⟨hcΛ, hbase t i hi⟩
    have h3 := norm_sub_le_norm_sub_add_norm_sub
      (ψ.map (s t) (φ.map t ((StarExpr.smul p q (e i)).eval d)))
      (ψ.map (s t) (StarExpr.scalar p q • φ.map t ((e i).eval d)))
      (StarExpr.scalar p q • ψ.map (s t) (φ.map t ((e i).eval d)))
    change ‖φ.map t ((StarExpr.smul p q (e i)).eval d) -
      StarExpr.scalar p q • φ.map t ((e i).eval d)‖ < ε / 4 at hc
    linarith
  · obtain ⟨i, rfl⟩ := he x
    obtain ⟨k, hk⟩ := he (e i).adj
    have hz := φ.asymptotic_star ((e i).eval d)
    filter_upwards [hev i k k (show 0 < ε / 8 by positivity),
      Metric.tendsto_nhds.mp hz (ε / 4) (by positivity)] with t ht hc
    obtain ⟨hi, hk', -, hsm⟩ := ht
    rw [dist_zero_right] at hc
    have hmk : φ.map t ((e i).adj.eval d) ∈ S ⌊(t : ℝ)⌋₊ := hk ▸ hbase t k hk'
    have h1 := hcore t _ (Star.star (φ.map t ((e i).eval d))) (hS_Q _ hmk)
      (Or.inl (Or.inr ⟨_, hbase t i hi, rfl⟩))
    have h2 := (hτ ⌊(t : ℝ)⌋₊ (s t) (hs t)).2.2.2.2.2.1 _ (hbase t i hi)
    have h3 := norm_sub_le_norm_sub_add_norm_sub
      (ψ.map (s t) (φ.map t ((e i).adj.eval d)))
      (ψ.map (s t) (Star.star (φ.map t ((e i).eval d))))
      (Star.star (ψ.map (s t) (φ.map t ((e i).eval d))))
    change ‖φ.map t ((e i).adj.eval d) - _‖ < ε / 4 at hc
    linarith
  · obtain ⟨i, rfl⟩ := he x
    obtain ⟨j, rfl⟩ := he y
    have hz := φ.asymptotic_equivariant g ((e i).eval d)
    have hgK : ∀ᶠ t : T in atTop, g ∈ K ⌊(t : ℝ)⌋₊ := by
      obtain ⟨n, hn⟩ := (CompactExhaustion.choice G).exists_mem g
      filter_upwards [hfloor.eventually (eventually_ge_atTop n)] with t ht
      exact mem_insert_of_mem _ ((CompactExhaustion.choice G).subset ht hn)
    filter_upwards [hev i j 0 (show 0 < ε / 8 by positivity), hgK,
      Metric.tendsto_nhds.mp hz (ε / 4) (by positivity),
      hsub_contraction ((e j).eval d) (α g ((e i).eval d)) (show 0 < ε / 4 by positivity)]
      with t ht hg hc hsc
    obtain ⟨hi, hj, -, hsm⟩ := ht
    rw [dist_zero_right] at hc
    have h1 := hcore t (φ.map t ((e j).eval d)) (β g (φ.map t ((e i).eval d)))
      (hS_Q _ (hbase t j hj)) (Or.inr ⟨(_, _), ⟨hg, hbase t i hi⟩, rfl⟩)
    have h2 := (hτ ⌊(t : ℝ)⌋₊ (s t) (hs t)).2.2.2.2.2.2.1 (_, _) ⟨hg, hbase t i hi⟩
    have h3 := norm_sub_le_norm_sub_add_norm_sub (ψ.map (s t) (φ.map t ((e j).eval d)))
      (ψ.map (s t) (β g (φ.map t ((e i).eval d)))) (γ g (ψ.map (s t) (φ.map t ((e i).eval d))))
    have h4 := norm_sub_le_norm_sub_add_norm_sub (φ.map t ((e j).eval d))
      (φ.map t (α g ((e i).eval d))) (β g (φ.map t ((e i).eval d)))
    rw [norm_sub_rev ((e j).eval d)] at hsc
    rw [norm_sub_rev (γ g _)]
    dsimp only at h2
    linarith
  · obtain ⟨i, rfl⟩ := he x
    obtain ⟨M, hM⟩ := φ.bounded ((e i).eval d)
    have hlarge : ∀ᶠ t : T in atTop, ‖ψ.map (s t) (φ.map t ((e i).eval d))‖ ≤ M + 1 := by
      filter_upwards [hev i i i one_pos] with t ht
      obtain ⟨hi, -, -, hsm⟩ := ht
      have h := (hτ ⌊(t : ℝ)⌋₊ (s t) (hs t)).2.2.2.2.2.2.2 _ (hbase t i hi)
      linarith [hM t]
    obtain ⟨t₀, ht₀⟩ := eventually_atTop.mp hlarge
    let L : Set T := Subtype.val ⁻¹' Icc 1 (t₀ : ℝ)
    have hL : IsCompact L :=
      (isClosed_Ici.isClosedEmbedding_subtypeVal).isCompact_preimage isCompact_Icc
    have hc : Continuous fun t : T => ψ.map (s t) (φ.map t ((e i).eval d)) :=
      ψ.continuous_uncurry.comp (hsc.prodMk (φ.continuous_time _))
    obtain ⟨N, hN⟩ := hL.exists_bound_of_continuousOn hc.continuousOn
    refine ⟨max (M + 1) N, fun t => ?_⟩
    by_cases ht : t₀ ≤ t
    · exact (ht₀ t ht).trans (le_max_left _ _)
    · exact (hN t ⟨t.property, (le_of_not_ge ht : t ≤ t₀)⟩).trans (le_max_right _ _)

theorem exists_composition_bounded (φ : AsymptoticMorphism α β) (ψ : AsymptoticMorphism β γ) (d : ℕ → A)
    (hd : DenseRange d) :
    ∃ r : T → ℝ, HasContinuousBound r ∧ ∀ s : T → T, Continuous s → (∀ t, r t ≤ s t) →
      ∃ χ : AsymptoticMorphism α γ, ∀ x : StarExpr, Tendsto (fun t =>
        χ.map t (x.eval d) - ψ.map (s t) (φ.map t (x.eval d))) atTop (𝓝 0) := by
  obtain ⟨r, hrb, hr⟩ := exists_compositionTime φ ψ d
  refine ⟨r, hrb, fun s hsc hs => ?_⟩
  have h := hr s hs
  choose M hM using fun x => h.bounded x hsc
  let F0 (x : StarExpr) : T →ᵇ C := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun t => ψ.map (s t) (φ.map t (x.eval d)))
    (ψ.continuous_uncurry.comp (hsc.prodMk (φ.continuous_time _))) (M x) (hM x)
  obtain ⟨F, hmul, hadd, hsmul, hstar, hequiv, hF⟩ := exists_asymptotic_extension α γ d hd F0
    h.contraction h.mul h.add h.smul h.star h.equivariant
  obtain ⟨χ, hχ⟩ := exists_asymptoticMorphism_of_asymptoticHom α γ F hmul hadd hsmul hstar hequiv
  refine ⟨χ, fun x => ?_⟩
  have h' := (hχ (x.eval d)).add (hF x)
  rw [add_zero] at h'
  refine h'.congr fun t => ?_
  change _ = χ.map t (x.eval d) - F0 x t
  abel

theorem exists_composition (φ : AsymptoticMorphism α β) (ψ : AsymptoticMorphism β γ) (d : ℕ → A)
    (hd : DenseRange d) :
    ∃ r : T → ℝ, ∀ s : T → T, Continuous s → (∀ t, r t ≤ s t) →
      ∃ χ : AsymptoticMorphism α γ, ∀ x : StarExpr, Tendsto (fun t =>
        χ.map t (x.eval d) - ψ.map (s t) (φ.map t (x.eval d))) atTop (𝓝 0) :=
  let ⟨r, _, h⟩ := exists_composition_bounded φ ψ d hd
  ⟨r, h⟩

end Bost.Asymptotic
