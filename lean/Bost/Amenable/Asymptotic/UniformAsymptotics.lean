module

public import Bost.Amenable.Asymptotic.Equivalence

@[expose] public section

noncomputable section
open Set Filter Topology

namespace Bost.Asymptotic

variable {G A B : Type*} [Group G] [TopologicalSpace G] [NonUnitalCStarAlgebra A]
  [NonUnitalCStarAlgebra B] {α : IsometricAction ℂ G A} {β : IsometricAction ℂ G B}

local notation "T" => Set.Ici (1 : ℝ)

theorem eventually_forall_norm_lt_of_equicontinuous {ι X V : Type*} [TopologicalSpace X]
    [SeminormedAddCommGroup V] {l : Filter ι} {f : ι → X → V} (hf : Equicontinuous f) {K : Set X}
    (hK : IsCompact K) (h : ∀ x ∈ K, Tendsto (fun i => f i x) l (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ x ∈ K, ‖f i x‖ < ε := by
  have h1 : ∀ x ∈ K, ∃ U ∈ 𝓝 x, ∀ᶠ i in l, ∀ y ∈ U, ‖f i y‖ < ε := by
    intro x hx
    refine ⟨_, Metric.equicontinuousAt_iff_right.mp (hf x) (ε / 2) (half_pos hε), ?_⟩
    filter_upwards [Metric.tendsto_nhds.mp (h x hx) (ε / 2) (half_pos hε)] with i hi y hy
    rw [dist_zero_right] at hi
    have h4 := hy i
    rw [dist_eq_norm] at h4
    have h5 := norm_le_norm_add_norm_sub (f i x) (f i y)
    linarith
  choose! U hU hUl using h1
  obtain ⟨F, hF, hcover⟩ := hK.elim_nhds_subcover U hU
  have h2 : ∀ᶠ i in l, ∀ x ∈ F, ∀ y ∈ U x, ‖f i y‖ < ε :=
    (eventually_all_finset F).mpr fun x hx => hUl x (hF x hx)
  filter_upwards [h2] with i hi y hy
  obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.mp (hcover hy)
  exact hi x hx y hyx

theorem AsymptoticMorphism.equicontinuous (φ : AsymptoticMorphism α β) :
    Equicontinuous fun t : T => φ.map t := by
  intro a U hU
  have h := φ.equicontinuous_orbit ((1 : G), a) U hU
  have hc : Tendsto (fun x : A => ((1 : G), x)) (𝓝 a) (𝓝 ((1 : G), a)) :=
    (continuous_const.prodMk continuous_id).tendsto a
  filter_upwards [hc.eventually h] with x hx t
  have h1 (b : B) : β 1 b = b := DFunLike.congr_fun (map_one β.toMonoidHom) b
  have h2 := hx t
  change (β 1 (φ.map t a), β 1 (φ.map t x)) ∈ U at h2
  rwa [h1, h1] at h2

theorem AsymptoticMorphism.continuous_uncurry (φ : AsymptoticMorphism α β) :
    Continuous fun z : T × A => φ.map z.1 z.2 := by
  refine continuous_iff_continuousAt.mpr fun z₀ => Metric.tendsto_nhds.mpr fun ε hε => ?_
  have h1 := Metric.equicontinuousAt_iff_right.mp (φ.equicontinuous z₀.2) (ε / 2) (half_pos hε)
  have h2 := Metric.tendsto_nhds.mp ((φ.continuous_time z₀.2).tendsto z₀.1) (ε / 2) (half_pos hε)
  have h3 : ∀ᶠ z : T × A in 𝓝 z₀, ∀ t : T, dist (φ.map t z₀.2) (φ.map t z.2) < ε / 2 :=
    (continuous_snd.tendsto z₀).eventually h1
  filter_upwards [h3, (continuous_fst.tendsto z₀).eventually h2] with z h3 h2
  refine (dist_triangle _ (φ.map z.1 z₀.2) _).trans_lt ?_
  rw [dist_comm (φ.map z.1 z.2)]
  linarith [h3 z.1]

theorem AsymptoticMorphism.eventually_forall_norm_lt (φ : AsymptoticMorphism α β) {K : Set A}
    (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in atTop, ∀ a ∈ K, ‖φ.map t a‖ < ‖a‖ + ε := by
  let e (t : T) (a : A) : ℝ := max (‖φ.map t a‖ - ‖a‖) 0
  have he : Equicontinuous e := by
    intro a
    refine Metric.equicontinuousAt_iff_right.mpr fun δ hδ => ?_
    have h1 := Metric.equicontinuousAt_iff_right.mp (φ.equicontinuous a) (δ / 2) (half_pos hδ)
    have h2 := Metric.tendsto_nhds.mp (tendsto_id (x := 𝓝 a)) (δ / 2) (half_pos hδ)
    filter_upwards [h1, h2] with x h1 h2 t
    rw [Real.dist_eq]
    refine (abs_max_sub_max_le_abs _ _ _).trans_lt ?_
    have h3 := abs_norm_sub_norm_le (φ.map t a) (φ.map t x)
    have h4 := abs_norm_sub_norm_le x a
    rw [← dist_eq_norm] at h3 h4
    have h5 : |(‖φ.map t a‖ - ‖a‖) - (‖φ.map t x‖ - ‖x‖)| ≤
        |‖φ.map t a‖ - ‖φ.map t x‖| + |‖x‖ - ‖a‖| := by
      refine le_of_eq_of_le (congrArg _ ?_) (abs_add_le _ _)
      ring
    change dist x a < δ / 2 at h2
    linarith [h1 t]
  have h := eventually_forall_norm_lt_of_equicontinuous (l := atTop) he hK (fun a _ => by
    refine Metric.tendsto_nhds.mpr fun δ hδ => ?_
    filter_upwards [φ.eventually_norm_lt a (half_pos hδ)] with t ht
    rw [dist_zero_right, Real.norm_of_nonneg (le_max_right _ _)]
    exact (max_le (by linarith) (half_pos hδ).le).trans_lt (half_lt_self hδ)) hε
  filter_upwards [h] with t ht a ha
  have h := ht a ha
  rw [Real.norm_of_nonneg (le_max_right _ _)] at h
  have h' := le_max_left (‖φ.map t a‖ - ‖a‖) 0
  change ‖φ.map t a‖ - ‖a‖ ≤ e t a at h'
  change e t a < ε at h
  linarith

theorem AsymptoticMorphism.exists_bound_nhds (φ : AsymptoticMorphism α β) (a : A) :
    ∃ M : ℝ, ∀ᶠ x in 𝓝 a, ∀ t, ‖φ.map t x‖ ≤ M := by
  obtain ⟨M, hM⟩ := φ.bounded a
  refine ⟨M + 1, ?_⟩
  filter_upwards [Metric.equicontinuousAt_iff_right.mp (φ.equicontinuous a) 1 one_pos] with x hx t
  have h := norm_le_norm_add_norm_sub (φ.map t a) (φ.map t x)
  have h' := hx t
  rw [dist_eq_norm] at h'
  linarith [hM t]

theorem equicontinuous_mul_of_bound {ι X : Type*} [TopologicalSpace X] {f g : ι → X → B}
    (hf : Equicontinuous f) (hg : Equicontinuous g)
    (hbf : ∀ x, ∃ M : ℝ, ∀ᶠ y in 𝓝 x, ∀ i, ‖f i y‖ ≤ M)
    (hbg : ∀ x, ∃ M : ℝ, ∀ᶠ y in 𝓝 x, ∀ i, ‖g i y‖ ≤ M) :
    Equicontinuous fun i x => f i x * g i x := by
  intro x
  refine Metric.equicontinuousAt_iff_right.mpr fun ε hε => ?_
  obtain ⟨M, hM⟩ := hbf x
  obtain ⟨N, hN⟩ := hbg x
  let δ := ε / (|M| + |N| + 1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  filter_upwards [hM, hN, Metric.equicontinuousAt_iff_right.mp (hf x) δ hδ,
    Metric.equicontinuousAt_iff_right.mp (hg x) δ hδ] with y hy hz hfy hgy i
  have hxM := (hM.self_of_nhds i).trans (le_abs_self M)
  have hyN := (hz i).trans (le_abs_self N)
  have h1 := hfy i
  have h2 := hgy i
  rw [dist_eq_norm] at h1 h2 ⊢
  have he : f i x * g i x - f i y * g i y =
      f i x * (g i x - g i y) + (f i x - f i y) * g i y := by
    rw [mul_sub, sub_mul]
    abel
  rw [he]
  refine lt_of_le_of_lt ((norm_add_le _ _).trans (add_le_add
    ((norm_mul_le _ _).trans (mul_le_mul hxM h2.le (norm_nonneg _) (abs_nonneg _)))
    ((norm_mul_le _ _).trans (mul_le_mul h1.le hyN (norm_nonneg _) hδ.le)))) ?_
  have h : δ * (|M| + |N| + 1) = ε := div_mul_cancel₀ ε (by positivity)
  nlinarith

theorem equicontinuous_comp_continuous {ι X Y V : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [UniformSpace V] {f : ι → Y → V} (hf : Equicontinuous f) {u : X → Y} (hu : Continuous u) :
    Equicontinuous fun i x => f i (u x) := fun x U hU =>
  (hu.tendsto x).eventually (hf (u x) U hU)

theorem equicontinuous_sub {ι X V : Type*} [TopologicalSpace X] [SeminormedAddCommGroup V]
    {f g : ι → X → V} (hf : Equicontinuous f) (hg : Equicontinuous g) :
    Equicontinuous fun i x => f i x - g i x := by
  intro x
  refine Metric.equicontinuousAt_iff_right.mpr fun ε hε => ?_
  filter_upwards [Metric.equicontinuousAt_iff_right.mp (hf x) (ε / 2) (half_pos hε),
    Metric.equicontinuousAt_iff_right.mp (hg x) (ε / 2) (half_pos hε)] with y h1 h2 i
  refine lt_of_le_of_lt (dist_sub_sub_le _ _ _ _) ?_
  linarith [h1 i, h2 i]

theorem AsymptoticMorphism.eventually_forall_mul (φ : AsymptoticMorphism α β) {K : Set (A × A)}
    (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in atTop, ∀ z ∈ K, ‖φ.map t (z.1 * z.2) - φ.map t z.1 * φ.map t z.2‖ < ε := by
  refine eventually_forall_norm_lt_of_equicontinuous (equicontinuous_sub
    (equicontinuous_comp_continuous φ.equicontinuous (continuous_fst.mul continuous_snd))
    (equicontinuous_mul_of_bound (equicontinuous_comp_continuous φ.equicontinuous continuous_fst)
      (equicontinuous_comp_continuous φ.equicontinuous continuous_snd)
      (fun z => ?_) (fun z => ?_))) hK (fun z _ => φ.asymptotic_mul z.1 z.2) hε
  · obtain ⟨M, hM⟩ := φ.exists_bound_nhds z.1
    exact ⟨M, (continuous_fst.tendsto z).eventually hM⟩
  · obtain ⟨M, hM⟩ := φ.exists_bound_nhds z.2
    exact ⟨M, (continuous_snd.tendsto z).eventually hM⟩

theorem AsymptoticMorphism.eventually_forall_add (φ : AsymptoticMorphism α β) {K : Set (A × A)}
    (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in atTop, ∀ z ∈ K, ‖φ.map t (z.1 + z.2) - φ.map t z.1 - φ.map t z.2‖ < ε :=
  eventually_forall_norm_lt_of_equicontinuous (equicontinuous_sub (equicontinuous_sub
    (equicontinuous_comp_continuous φ.equicontinuous (continuous_fst.add continuous_snd))
    (equicontinuous_comp_continuous φ.equicontinuous continuous_fst))
    (equicontinuous_comp_continuous φ.equicontinuous continuous_snd)) hK
    (fun z _ => φ.asymptotic_add z.1 z.2) hε

theorem AsymptoticMorphism.eventually_forall_sub (φ : AsymptoticMorphism α β) {K : Set (A × A)}
    (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in atTop, ∀ z ∈ K, ‖φ.map t (z.1 - z.2) - (φ.map t z.1 - φ.map t z.2)‖ < ε := by
  refine eventually_forall_norm_lt_of_equicontinuous (equicontinuous_sub
    (equicontinuous_comp_continuous φ.equicontinuous (continuous_fst.sub continuous_snd))
    (equicontinuous_sub (equicontinuous_comp_continuous φ.equicontinuous continuous_fst)
      (equicontinuous_comp_continuous φ.equicontinuous continuous_snd))) hK (fun z _ => ?_) hε
  have h := (φ.asymptotic_add (z.1 - z.2) z.2).neg
  rw [neg_zero] at h
  have h' : Tendsto (fun t => φ.map t (z.1 - z.2) - (φ.map t z.1 - φ.map t z.2)) atTop (𝓝 0) := by
    refine h.congr fun t => ?_
    rw [sub_add_cancel]
    abel
  exact h'

theorem AsymptoticMorphism.eventually_forall_smul (φ : AsymptoticMorphism α β)
    {K : Set (ℂ × A)} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in atTop, ∀ z ∈ K, ‖φ.map t (z.1 • z.2) - z.1 • φ.map t z.2‖ < ε := by
  refine eventually_forall_norm_lt_of_equicontinuous (equicontinuous_sub
    (equicontinuous_comp_continuous φ.equicontinuous (continuous_fst.smul continuous_snd)) ?_) hK
    (fun z _ => φ.asymptotic_smul z.1 z.2) hε
  intro z
  refine Metric.equicontinuousAt_iff_right.mpr fun δ hδ => ?_
  obtain ⟨M, hM⟩ := φ.exists_bound_nhds z.2
  have hz := hM.self_of_nhds
  let η := δ / (‖z.1‖ + |M| + 2)
  have hη : 0 < η := div_pos hδ (by positivity)
  have h1 : ∀ᶠ y : ℂ × A in 𝓝 z, dist y.1 z.1 < min η 1 :=
    Metric.tendsto_nhds.mp (continuous_fst.tendsto z) _ (lt_min hη one_pos)
  have h2 := (continuous_snd.tendsto z).eventually
    (Metric.equicontinuousAt_iff_right.mp (φ.equicontinuous z.2) η hη)
  filter_upwards [h1, h2, (continuous_snd.tendsto z).eventually hM] with y h1 h2 h3 t
  have h4 := h2 t
  rw [dist_eq_norm] at h4 h1 ⊢
  have he : z.1 • φ.map t z.2 - y.1 • φ.map t y.2 =
      z.1 • (φ.map t z.2 - φ.map t y.2) + (z.1 - y.1) • φ.map t y.2 := by
    rw [smul_sub, sub_smul]
    abel
  rw [he]
  refine lt_of_le_of_lt (norm_add_le _ _) ?_
  rw [norm_smul, norm_smul, norm_sub_rev z.1]
  have h5 : ‖z.1‖ * ‖φ.map t z.2 - φ.map t y.2‖ ≤ ‖z.1‖ * η :=
    mul_le_mul_of_nonneg_left h4.le (norm_nonneg _)
  have h6 : ‖y.1 - z.1‖ * ‖φ.map t y.2‖ ≤ η * |M| :=
    mul_le_mul (h1.le.trans (min_le_left _ _)) ((h3 t).trans (le_abs_self M)) (norm_nonneg _) hη.le
  have h7 : η * (‖z.1‖ + |M| + 2) = δ := div_mul_cancel₀ δ (by positivity)
  nlinarith

theorem AsymptoticMorphism.eventually_forall_star (φ : AsymptoticMorphism α β) {K : Set A}
    (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in atTop, ∀ a ∈ K, ‖φ.map t (star a) - star (φ.map t a)‖ < ε := by
  refine eventually_forall_norm_lt_of_equicontinuous (equicontinuous_sub
    (equicontinuous_comp_continuous φ.equicontinuous continuous_star) ?_) hK
    (fun a _ => φ.asymptotic_star a) hε
  intro a
  refine Metric.equicontinuousAt_iff_right.mpr fun δ hδ => ?_
  filter_upwards [Metric.equicontinuousAt_iff_right.mp (φ.equicontinuous a) δ hδ] with x hx t
  rw [dist_eq_norm, ← star_sub, norm_star, ← dist_eq_norm]
  exact hx t

theorem AsymptoticMorphism.eventually_forall_equivariant [α.StronglyContinuous]
    (φ : AsymptoticMorphism α β) {K : Set (G × A)} (hK : IsCompact K) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ t in atTop, ∀ z ∈ K, ‖φ.map t (α z.1 z.2) - β z.1 (φ.map t z.2)‖ < ε := by
  have hα : Continuous fun z : G × A => α z.1 z.2 := by
    refine continuous_iff_continuousAt.mpr fun z₀ => tendsto_iff_norm_sub_tendsto_zero.mpr ?_
    have h1 : Tendsto (fun z : G × A => ‖z.2 - z₀.2‖) (𝓝 z₀) (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp (continuous_snd.tendsto z₀)
    have h2 : Tendsto (fun z : G × A => ‖α z.1 z₀.2 - α z₀.1 z₀.2‖) (𝓝 z₀) (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp (((IsometricAction.StronglyContinuous.continuous_orbit
        (α := α) z₀.2).comp continuous_fst).tendsto z₀)
    have h3 := h1.add h2
    rw [add_zero] at h3
    refine squeeze_zero (fun _ => norm_nonneg _) (fun z => ?_) h3
    refine (norm_sub_le_norm_sub_add_norm_sub _ (α z.1 z₀.2) _).trans (add_le_add ?_ le_rfl)
    rw [← map_sub, α.norm_toMonoidHom]
  exact eventually_forall_norm_lt_of_equicontinuous (equicontinuous_sub
    (equicontinuous_comp_continuous φ.equicontinuous hα) φ.equicontinuous_orbit) hK
    (fun z _ => φ.asymptotic_equivariant z.1 z.2) hε

end Bost.Asymptotic
