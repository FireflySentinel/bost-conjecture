module

public import Bost.Criterion.Simplicial.Complex
public import Bost.Analytic.ComponentQuotient
public import Bost.Amenable.HigsonKasparovCutoffFunction
public import Bost.KK.Orbit.ComponentOrbits
public import Definitions.Statement.Assembly
public import Mathlib.Analysis.Convex.PartitionOfUnity

@[expose] public noncomputable section

open Set Filter Topology MeasureTheory MeasureTheory.Measure
open scoped Classical

namespace Bost.Simplicial

universe u v

theorem Ambient.exists_local_support {G : Type v} {V : Type} [Group G] [MulAction G V]
    (K : Ambient G V) (x : K.Space) :
    ∃ N : Finset V, ∀ᶠ y in 𝓝 x, ∀ v, y.val v ≠ 0 → v ∈ N := by
  obtain ⟨s,_,_,hsum⟩ := x.prop.2
  obtain ⟨a,ha⟩ : ∃ a, 0 < x.val a := by
    by_contra h
    have hz : ∑ v ∈ s, x.val v = 0 := Finset.sum_eq_zero fun v _ =>
      le_antisymm (not_lt.mp fun hp => h ⟨v,hp⟩) (x.prop.1 v)
    exact one_ne_zero (hsum.symm.trans hz)
  refine ⟨(K.finite_star a).toFinset.biUnion id,?_⟩
  have h : ∀ᶠ y : K.Space in 𝓝 x, 0 < y.val a :=
    (K.continuous_coordinate a).continuousAt.eventually (lt_mem_nhds ha)
  filter_upwards [h] with y hy v hv
  obtain ⟨t,ht,ho,_⟩ := y.prop.2
  have hat : a ∈ t := by_contra fun h => (ne_of_gt hy) (ho a h)
  have hvt : v ∈ t := by_contra fun h => hv (ho v h)
  exact Finset.mem_biUnion.mpr ⟨t,(K.finite_star a).mem_toFinset.mpr ⟨ht,hat⟩,hvt⟩

theorem exists_invariant_ge {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {Z : Type u} [TopologicalSpace Z] [T2Space Z] [LocallyCompactSpace Z]
    [SecondCountableTopology Z] [MulAction G Z] [ContinuousSMul G Z] [ProperSMul G Z]
    (N : Z → ℕ) (hN : ∀ (g : G) z, N (g • z) = N z)
    (hb : ∀ z, ∃ n, ∀ᶠ y in 𝓝 z, N y ≤ n) :
    ∃ R : C(Z,ℝ), (∀ (g : G) z, R (g • z) = R z) ∧ ∀ z, (N z : ℝ) ≤ R z := by
  let Q := Quotient (MulAction.orbitRel G Z)
  let π : Z → Q := Quotient.mk _
  have hπ : IsOpenQuotientMap π := MulAction.isOpenQuotientMap_quotientMk
  have : LocallyCompactSpace Q := hπ.locallyCompactSpace
  have : SecondCountableTopology Q := ContinuousConstSMul.secondCountableTopology
  have hπg (g : G) (z : Z) : π (g • z) = π z := Quotient.sound ⟨g,rfl⟩
  let M : Q → ℕ := Quotient.lift N fun a b h => by
    obtain ⟨g,rfl⟩ := h
    exact hN g b
  obtain ⟨f,hf⟩ := exists_continuous_forall_mem_convex_of_local_const
    (t := fun q : Q => Ici (M q : ℝ)) (fun q => convex_Ici _) fun q => by
    obtain ⟨z,rfl⟩ := hπ.surjective q
    obtain ⟨n,hn⟩ := hb z
    refine ⟨(n : ℝ),?_⟩
    filter_upwards [hπ.isOpenMap.image_mem_nhds hn] with q hq
    obtain ⟨y,hy,rfl⟩ := hq
    exact Nat.cast_le.mpr hy
  exact ⟨f.comp ⟨π,hπ.continuous⟩,fun g z => congrArg f (hπg g z),fun z => hf (π z)⟩

namespace Rips

section Combinatorics

variable {T : Type}

def clip (r : ℝ) : ℝ := max 0 (min 1 r)

theorem clip_of_nonpos {r : ℝ} (h : r ≤ 0) : clip r = 0 :=
  max_eq_left ((min_le_right _ _).trans h)

theorem clip_of_one_le {r : ℝ} (h : 1 ≤ r) : clip r = 1 := by
  rw [clip,min_eq_left h,max_eq_right zero_le_one]

theorem clip_of_mem {r : ℝ} (h : 0 ≤ r) (k : r ≤ 1) : clip r = r := by
  rw [clip,min_eq_right k,max_eq_right h]

theorem clip_nonneg (r : ℝ) : 0 ≤ clip r := le_max_left _ _

theorem clip_le_one (r : ℝ) : clip r ≤ 1 := max_le zero_le_one (min_le_left _ _)

theorem continuous_clip : Continuous clip :=
  continuous_const.max (continuous_const.min continuous_id)

def excess (K : Finset T) (μ : T → ℝ) (α : ℝ) : ℝ := ∑ t ∈ K, max 0 (μ t - α)

def low (μ : T → ℝ) (σ : Finset T) : ℝ := if h : σ.Nonempty then σ.inf' h μ else 0

def high (K : Finset T) (μ : T → ℝ) (σ : Finset T) : ℝ := (K \ σ).fold max 0 μ

def lower (K : Finset T) (μ : T → ℝ) (σ : Finset T) : ℝ :=
  excess K μ (max (low μ σ) (high K μ σ))

def upper (K : Finset T) (μ : T → ℝ) (σ : Finset T) : ℝ := excess K μ (high K μ σ)

def weight (K : Finset T) (μ : T → ℝ) (σ : Finset T) (n : ℕ) (r : ℝ) : ℝ :=
  max 0 (min (upper K μ σ) (clip (n + 1 - r)) - max (lower K μ σ) (clip (n - r)))

theorem high_nonneg (K : Finset T) (μ : T → ℝ) (σ : Finset T) : 0 ≤ high K μ σ :=
  (Finset.le_fold_max _).mpr (.inl le_rfl)

theorem le_high {K σ : Finset T} {μ : T → ℝ} {t : T} (h : t ∈ K) (k : t ∉ σ) :
    μ t ≤ high K μ σ :=
  (Finset.le_fold_max _).mpr (.inr ⟨t,Finset.mem_sdiff.mpr ⟨h,k⟩,le_rfl⟩)

theorem high_le {K σ : Finset T} {μ : T → ℝ} {c : ℝ} (h : 0 ≤ c)
    (k : ∀ t ∈ K, t ∉ σ → μ t ≤ c) : high K μ σ ≤ c :=
  (Finset.fold_max_le _).mpr
    ⟨h,fun t ht => k t (Finset.mem_sdiff.mp ht).1 (Finset.mem_sdiff.mp ht).2⟩

theorem low_le {μ : T → ℝ} {σ : Finset T} {t : T} (h : t ∈ σ) : low μ σ ≤ μ t := by
  rw [low,dite_eq_left ⟨t,h⟩]
  exact Finset.inf'_le _ h

theorem le_low {μ : T → ℝ} {σ : Finset T} (hσ : σ.Nonempty) {c : ℝ} (h : ∀ t ∈ σ, c ≤ μ t) :
    c ≤ low μ σ := by
  rw [low,dite_eq_left hσ]
  exact Finset.le_inf' _ _ h

theorem excess_antitone (K : Finset T) (μ : T → ℝ) {α β : ℝ} (h : α ≤ β) :
    excess K μ β ≤ excess K μ α :=
  Finset.sum_le_sum fun _ _ => max_le_max le_rfl (sub_le_sub_left h _)

theorem lower_le_upper (K : Finset T) (μ : T → ℝ) (σ : Finset T) : lower K μ σ ≤ upper K μ σ :=
  excess_antitone K μ (le_max_right _ _)

theorem lower_nonneg (K : Finset T) (μ : T → ℝ) (σ : Finset T) : 0 ≤ lower K μ σ :=
  Finset.sum_nonneg fun _ _ => le_max_left _ _

theorem upper_le_sum (K : Finset T) {μ : T → ℝ} (h : ∀ t, 0 ≤ μ t) (σ : Finset T) :
    upper K μ σ ≤ ∑ t ∈ K, μ t :=
  Finset.sum_le_sum fun t _ => max_le (h t) (sub_le_self _ (high_nonneg K μ σ))

theorem lower_eq_upper {K σ : Finset T} {μ : T → ℝ} (h : low μ σ ≤ high K μ σ) :
    lower K μ σ = upper K μ σ := by
  rw [lower,upper,max_eq_right h]

theorem excess_between {K σ : Finset T} {μ : T → ℝ} {α : ℝ} (h : σ ⊆ K)
    (h1 : ∀ t ∈ σ, α ≤ μ t) (h2 : ∀ t ∈ K, t ∉ σ → μ t ≤ α) :
    excess K μ α = ∑ t ∈ σ, μ t - σ.card * α := by
  have k : excess K μ α = ∑ t ∈ σ, max 0 (μ t - α) :=
    (Finset.sum_subset h fun t ht hn => max_eq_left (sub_nonpos.mpr (h2 t ht hn))).symm
  rw [k,Finset.sum_congr rfl fun t ht => max_eq_right (sub_nonneg.mpr (h1 t ht)),
    Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul]

theorem upper_sub_lower {K σ : Finset T} {μ : T → ℝ} (h : σ ⊆ K) :
    upper K μ σ - lower K μ σ = σ.card * max 0 (low μ σ - high K μ σ) := by
  by_cases k : low μ σ ≤ high K μ σ
  · rw [lower_eq_upper k,sub_self,max_eq_left (sub_nonpos.mpr k),mul_zero]
  · have k' := (not_le.mp k).le
    rw [upper,lower,max_eq_left k',max_eq_right (sub_nonneg.mpr k'),
      excess_between h (fun t ht => k'.trans (low_le ht)) (fun t ht hn => le_high ht hn),
      excess_between h (fun t ht => low_le ht) (fun t ht hn => (le_high ht hn).trans k')]
    ring

theorem mass_eq_zero (K : Finset T) {μ : T → ℝ} {σ : Finset T} {t : T} (h : t ∈ σ)
    (k : μ t = 0) : max 0 (low μ σ - high K μ σ) = 0 :=
  max_eq_left (sub_nonpos.mpr (((low_le h).trans_eq k).trans (high_nonneg K μ σ)))

theorem sum_mass (K : Finset T) (μ : T → ℝ) (h0 : ∀ t, 0 ≤ μ t) :
    ∑ σ ∈ K.powerset, (σ.card : ℝ) * max 0 (low μ σ - high K μ σ) = ∑ t ∈ K, μ t := by
  induction hn : (K.filter fun t => 0 < μ t).card using Nat.strong_induction_on
    generalizing μ with
  | h n ih =>
    let S := K.filter fun t => 0 < μ t
    have hz : ∀ t ∈ K, t ∉ S → μ t = 0 := fun t ht h =>
      le_antisymm (not_lt.mp fun k => h (Finset.mem_filter.mpr ⟨ht,k⟩)) (h0 t)
    have hsum : ∑ t ∈ S, μ t = ∑ t ∈ K, μ t :=
      Finset.sum_subset (Finset.filter_subset _ _) hz
    by_cases hS : S.Nonempty
    swap
    · rw [← hsum,Finset.not_nonempty_iff_eq_empty.mp hS,Finset.sum_empty]
      refine Finset.sum_eq_zero fun σ hσ => ?_
      rcases σ.eq_empty_or_nonempty with rfl|⟨t,ht⟩
      · rw [Finset.card_empty,Nat.cast_zero,zero_mul]
      · rw [mass_eq_zero K ht (hz t (Finset.mem_powerset.mp hσ ht) fun h => hS ⟨t,h⟩),mul_zero]
    obtain ⟨a,ha,hm⟩ := S.exists_min_image μ hS
    have haS := Finset.mem_filter.mp ha
    let ν : T → ℝ := fun t => max 0 (μ t - μ a)
    have hν0 : ν a = 0 := by
      change max 0 (μ a - μ a) = 0
      rw [sub_self,max_self]
    have hνS : ∀ t ∈ S, ν t = μ t - μ a := fun t ht =>
      max_eq_right (sub_nonneg.mpr (hm t ht))
    have hνz : ∀ t, μ t = 0 → ν t = 0 := fun t ht => by
      change max 0 (μ t - μ a) = 0
      rw [ht,zero_sub]
      exact max_eq_left (neg_nonpos.mpr (h0 a))
    have hlt : (K.filter fun t => 0 < ν t).card < n := by
      refine hn ▸ Finset.card_lt_card (Finset.ssubset_iff_of_subset (fun t ht => ?_) |>.mpr
        ⟨a,ha,fun h => (Finset.mem_filter.mp h).2.ne' hν0⟩)
      have h := Finset.mem_filter.mp ht
      refine Finset.mem_filter.mpr ⟨h.1,(h0 t).lt_of_ne fun k => h.2.ne' (hνz t k.symm)⟩
    have key : ∀ σ ∈ K.powerset, (σ.card : ℝ) * max 0 (low μ σ - high K μ σ) =
        σ.card * max 0 (low ν σ - high K ν σ) + if σ = S then (S.card : ℝ) * μ a else 0 := by
      intro σ hσ
      have hσK := Finset.mem_powerset.mp hσ
      split_ifs with he
      · subst he
        have h1 : low μ S = μ a := le_antisymm (low_le ha) (le_low hS hm)
        have h2 : high K μ S = 0 := le_antisymm
          (high_le le_rfl fun t ht h => (hz t ht h).le) (high_nonneg _ _ _)
        rw [mass_eq_zero K ha hν0,h1,h2,sub_zero,max_eq_right (h0 a),mul_zero,zero_add]
      rw [add_zero]
      by_cases hsub : σ ⊆ S
      swap
      · obtain ⟨t,ht,htS⟩ := Finset.not_subset.mp hsub
        have h := hz t (hσK ht) htS
        rw [mass_eq_zero K ht h,mass_eq_zero K ht (hνz t h)]
      rcases σ.eq_empty_or_nonempty with rfl|hne
      · rw [Finset.card_empty,Nat.cast_zero,zero_mul,zero_mul]
      obtain ⟨b,hb,hbσ⟩ := Finset.not_subset.mp fun h => he (Finset.Subset.antisymm hsub h)
      have hh : μ a ≤ high K μ σ := (hm b hb).trans (le_high (Finset.mem_filter.mp hb).1 hbσ)
      have h1 : low ν σ = low μ σ - μ a := by
        refine le_antisymm (le_sub_iff_add_le.mpr (le_low hne fun t ht => ?_))
          (le_low hne fun t ht => ?_)
        · have h := low_le (μ := ν) ht
          rw [hνS t (hsub ht)] at h
          exact le_sub_iff_add_le.mp h
        · rw [hνS t (hsub ht)]
          exact sub_le_sub_right (low_le ht) _
      have h2 : high K ν σ = high K μ σ - μ a := by
        refine le_antisymm (high_le (sub_nonneg.mpr hh) fun t ht h =>
          max_le (sub_nonneg.mpr hh) (sub_le_sub_right (le_high ht h) _))
          (sub_le_iff_le_add.mpr (high_le (add_nonneg (high_nonneg _ _ _) (h0 a))
            fun t ht h => ?_))
        exact sub_le_iff_le_add.mp ((le_max_right _ _).trans (le_high (μ := ν) ht h))
      rw [h1,h2,sub_sub_sub_cancel_right]
    rw [Finset.sum_congr rfl key,Finset.sum_add_distrib,
      ih _ hlt ν (fun _ => le_max_left _ _) rfl,Finset.sum_ite_eq',
      ite_eq_left (Finset.mem_powerset.mpr (Finset.filter_subset _ _))]
    have h : ∑ t ∈ K, ν t = ∑ t ∈ S, (μ t - μ a) := by
      rw [← Finset.sum_congr rfl hνS]
      exact (Finset.sum_subset (Finset.filter_subset _ _)
        fun t ht h => hνz t (hz t ht h)).symm
    rw [h,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,sub_add_cancel,hsum]

theorem of_weight_ne_zero {K σ : Finset T} {μ : T → ℝ} {n : ℕ} {r : ℝ}
    (h : weight K μ σ n r ≠ 0) :
    lower K μ σ < upper K μ σ ∧ lower K μ σ < clip (n + 1 - r) ∧
      clip (n - r) < upper K μ σ ∧ clip (n - r) < clip (n + 1 - r) := by
  have k : max (lower K μ σ) (clip (n - r)) < min (upper K μ σ) (clip (n + 1 - r)) := by
    by_contra k
    exact h (max_eq_left (sub_nonpos.mpr (not_lt.mp k)))
  rw [max_lt_iff,lt_min_iff,lt_min_iff] at k
  exact ⟨k.1.1,k.1.2,k.2.1,k.2.2⟩

theorem weight_eq_zero_of_eq {K σ : Finset T} {μ : T → ℝ} (h : lower K μ σ = upper K μ σ)
    (n : ℕ) (r : ℝ) : weight K μ σ n r = 0 := by
  by_contra k
  exact (of_weight_ne_zero k).1.ne h

theorem high_lt_low_of_weight_ne_zero {K σ : Finset T} {μ : T → ℝ} {n : ℕ} {r : ℝ}
    (h : weight K μ σ n r ≠ 0) : high K μ σ < low μ σ :=
  not_le.mp fun k => (of_weight_ne_zero h).1.ne (lower_eq_upper k)

theorem bounds_of_weight_ne_zero {K σ : Finset T} {μ : T → ℝ} {n : ℕ} {r : ℝ}
    (h : weight K μ σ n r ≠ 0) : (n : ℝ) < r + 1 ∧ r < n + 1 := by
  have k := (of_weight_ne_zero h).2.2.2
  constructor
  · by_contra c
    rw [clip_of_one_le (by linarith),clip_of_one_le (by linarith)] at k
    exact lt_irrefl _ k
  · by_contra c
    rw [clip_of_nonpos (by linarith),clip_of_nonpos (by linarith)] at k
    exact lt_irrefl _ k

theorem mem_iff_of_weight_ne_zero {K σ : Finset T} {μ : T → ℝ} (hK : ∀ t ∉ K, μ t = 0)
    {n : ℕ} {r : ℝ} (h : weight K μ σ n r ≠ 0) (t : T) : t ∈ σ ↔ high K μ σ < μ t := by
  have k := high_lt_low_of_weight_ne_zero h
  refine ⟨fun ht => k.trans_le (low_le ht),fun ht => by_contra fun hn => ht.not_ge ?_⟩
  by_cases hK' : t ∈ K
  · exact le_high hK' hn
  · rw [hK t hK']
    exact high_nonneg _ _ _

theorem interval_split {A B q : ℝ} (hA : 0 ≤ A) (hAB : A ≤ B) (hB : B ≤ 1) :
    max 0 (min B q - max A 0) + max 0 (min B 1 - max A q) = B - A := by
  rw [max_eq_left hA,min_eq_left hB]
  rcases le_total q A with h|h
  · rw [min_eq_right (h.trans hAB),max_eq_left h,max_eq_left (sub_nonpos.mpr h),zero_add,
      max_eq_right (sub_nonneg.mpr hAB)]
  rcases le_total q B with k|k
  · rw [min_eq_right k,max_eq_right h,max_eq_right (sub_nonneg.mpr h),
      max_eq_right (sub_nonneg.mpr k)]
    ring
  · rw [min_eq_left k,max_eq_right h,max_eq_left (sub_nonpos.mpr k),add_zero,
      max_eq_right (sub_nonneg.mpr hAB)]

theorem excess_eq_of_subset {K : Finset T} {μ : T →₀ ℝ} (h : μ.support ⊆ K) {α : ℝ}
    (hα : 0 ≤ α) : excess K μ α = excess μ.support μ α := by
  refine (Finset.sum_subset h fun t _ ht => ?_).symm
  rw [Finsupp.notMem_support_iff.mp ht,zero_sub]
  exact max_eq_left (neg_nonpos.mpr hα)

theorem high_eq_of_subset {K : Finset T} {μ : T →₀ ℝ} (h : μ.support ⊆ K) (σ : Finset T) :
    high K μ σ = high μ.support μ σ := by
  refine le_antisymm (high_le (high_nonneg _ _ _) fun t _ hn => ?_)
    (high_le (high_nonneg _ _ _) fun t ht hn => le_high (h ht) hn)
  by_cases ht : t ∈ μ.support
  · exact le_high ht hn
  · rw [Finsupp.notMem_support_iff.mp ht]
    exact high_nonneg _ _ _

theorem weight_eq_of_subset {K : Finset T} {μ : T →₀ ℝ} (h : μ.support ⊆ K) (σ : Finset T)
    (n : ℕ) (r : ℝ) : weight K μ σ n r = weight μ.support μ σ n r := by
  have k : upper K μ σ = upper μ.support μ σ := by
    rw [upper,upper,high_eq_of_subset h,excess_eq_of_subset h (high_nonneg _ _ _)]
  have l : lower K μ σ = lower μ.support μ σ := by
    rw [lower,lower,high_eq_of_subset h,
      excess_eq_of_subset h ((high_nonneg _ _ _).trans (le_max_right _ _))]
  rw [weight,weight,k,l]

theorem weight_image {G : Type*} [Group G] [MulAction G T] (g : G) (K σ : Finset T)
    (μ ν : T → ℝ) (h : ∀ t, ν (g • t) = μ t) (n : ℕ) (r : ℝ) :
    weight (K.image (g • ·)) ν (σ.image (g • ·)) n r = weight K μ σ n r := by
  have he (α : ℝ) : excess (K.image (g • ·)) ν α = excess K μ α := by
    rw [excess,excess,Finset.sum_image fun a _ b _ k => MulAction.injective g k]
    exact Finset.sum_congr rfl fun t _ => by rw [h]
  have hl : low ν (σ.image (g • ·)) = low μ σ := by
    rcases σ.eq_empty_or_nonempty with rfl|hσ
    · simp [low]
    refine le_antisymm (le_low hσ fun t ht => ?_) (le_low (hσ.image _) fun t ht => ?_)
    · exact (low_le (Finset.mem_image_of_mem _ ht)).trans_eq (h t)
    · obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp ht
      exact (low_le ha).trans_eq (h a).symm
  have hh : high (K.image (g • ·)) ν (σ.image (g • ·)) = high K μ σ := by
    rw [high,high,← Finset.image_sdiff _ _ (MulAction.injective g),
      Finset.fold_image fun a _ b _ k => MulAction.injective g k]
    exact Finset.fold_congr fun t _ => h t
  simp only [weight,upper,lower,he,hl,hh]

theorem continuous_weight {Y : Type*} [TopologicalSpace Y] (K σ : Finset T) (n : ℕ)
    {m : Y → T → ℝ} (hm : ∀ t, Continuous fun y => m y t) {r : Y → ℝ} (hr : Continuous r) :
    Continuous fun y => weight K (m y) σ n (r y) := by
  have he {α : Y → ℝ} (hα : Continuous α) : Continuous fun y => excess K (m y) (α y) :=
    continuous_finsetSum _ fun t _ => continuous_const.max ((hm t).sub hα)
  have hl : Continuous fun y => low (m y) σ := by
    by_cases hσ : σ.Nonempty
    · simp only [low,dite_eq_left hσ]
      exact Continuous.finset_inf'_apply hσ fun t _ => hm t
    · simp only [low,dite_eq_right hσ]
      exact continuous_const
  have hh : Continuous fun y => high K (m y) σ := by
    change Continuous fun y => (K \ σ).fold max 0 (m y)
    induction K \ σ using Finset.induction_on with
    | empty =>
      simp only [Finset.fold_empty]
      exact continuous_const
    | insert a s ha ih =>
      simp only [Finset.fold_insert ha]
      exact (hm a).max ih
  have hu : Continuous fun y => upper K (m y) σ := he hh
  have hd : Continuous fun y => lower K (m y) σ := he (hl.max hh)
  exact continuous_const.max
    ((hu.min (continuous_clip.comp (continuous_const.sub hr))).sub
      (hd.max (continuous_clip.comp (continuous_const.sub hr))))

theorem chain_weights {ι : Type*} (s : Finset ι) (S : ι → Finset T) (a : ι → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hne : ∀ i ∈ s, (S i).Nonempty)
    (hc : ∀ i ∈ s, ∀ j ∈ s, S i ⊆ S j ∨ S j ⊆ S i) (U : Finset T) (hU : ∀ i ∈ s, S i ⊆ U)
    (μ : T → ℝ) (hμ : ∀ t, μ t = ∑ i ∈ s, a i * if t ∈ S i then ((S i).card : ℝ)⁻¹ else 0)
    (σ : Finset T) (hσ : σ.Nonempty) :
    (lower U μ σ = upper U μ σ ∧ ∑ i ∈ s.filter (S · = σ), a i = 0) ∨
      (lower U μ σ = ∑ i ∈ s.filter (S · ⊂ σ), a i ∧
        upper U μ σ = ∑ i ∈ s.filter (S · ⊂ σ), a i + ∑ i ∈ s.filter (S · = σ), a i) := by
  have hn (t : T) (i : ι) : 0 ≤ a i * if t ∈ S i then ((S i).card : ℝ)⁻¹ else 0 := by
    refine mul_nonneg (ha i) ?_
    split_ifs
    · exact inv_nonneg.mpr (Nat.cast_nonneg _)
    · exact le_rfl
  have hin {t : T} {i : ι} (h : t ∈ S i) :
      (a i * if t ∈ S i then ((S i).card : ℝ)⁻¹ else 0) = a i * ((S i).card : ℝ)⁻¹ := by
    rw [ite_eq_left h]
  have hout {t : T} {i : ι} (h : t ∉ S i) :
      (a i * if t ∈ S i then ((S i).card : ℝ)⁻¹ else 0) = 0 := by
    rw [ite_eq_right h,mul_zero]
  by_cases h : ∃ i ∈ s, S i = σ ∧ 0 < a i
  swap
  · refine .inl ⟨lower_eq_upper (not_lt.mp fun hlt => h ?_),
      Finset.sum_eq_zero fun i hi => ?_⟩
    swap
    · have k := Finset.mem_filter.mp hi
      exact le_antisymm (not_lt.mp fun p => h ⟨i,k.1,k.2,p⟩) (ha i)
    obtain ⟨t₀,ht₀,he⟩ := σ.exists_mem_eq_inf' hσ μ
    have hl : low μ σ = μ t₀ := by rw [low,dite_eq_left hσ,he]
    have hpos : 0 < μ t₀ := hl ▸ (high_nonneg U μ σ).trans_lt hlt
    have hex : (s.filter fun i => t₀ ∈ S i ∧ 0 < a i).Nonempty := by
      by_contra k
      refine hpos.ne' ((hμ t₀).trans (Finset.sum_eq_zero fun i hi => ?_))
      by_cases ht : t₀ ∈ S i
      · have p : a i = 0 := le_antisymm
          (not_lt.mp fun p => k ⟨i,Finset.mem_filter.mpr ⟨hi,ht,p⟩⟩) (ha i)
        rw [p,zero_mul]
      · exact hout ht
    obtain ⟨j,hj,hmin⟩ := Finset.exists_min_image _ (fun i => (S i).card) hex
    obtain ⟨hjs,hjt,hja⟩ := Finset.mem_filter.mp hj
    have hsub : ∀ i ∈ s, t₀ ∈ S i → 0 < a i → S j ⊆ S i := by
      intro i hi ht hp
      rcases hc j hjs i hi with k|k
      · exact k
      · exact (Finset.eq_of_subset_of_card_le k
          (hmin i (Finset.mem_filter.mpr ⟨hi,ht,hp⟩))).symm.subset
    refine ⟨j,hjs,?_,hja⟩
    refine Finset.Subset.antisymm (fun t ht => ?_) fun t ht => ?_
    · have k : μ t₀ ≤ μ t := by
        rw [hμ t₀,hμ t]
        refine Finset.sum_le_sum fun i hi => ?_
        by_cases hti : t₀ ∈ S i
        swap
        · rw [hout hti]
          exact hn t i
        rcases (ha i).lt_or_eq with p|p
        · rw [hin hti,hin (hsub i hi hti p ht)]
        · rw [← p,zero_mul,zero_mul]
      by_contra hnot
      exact (hlt.trans_le (hl.le.trans k)).not_ge (le_high (hU j hjs ht) hnot)
    · by_contra hnot
      have k : μ t < μ t₀ := by
        rw [hμ t,hμ t₀]
        refine Finset.sum_lt_sum (fun i hi => ?_) ⟨j,hjs,?_⟩
        · by_cases hti : t ∈ S i
          swap
          · rw [hout hti]
            exact hn t₀ i
          rcases (ha i).lt_or_eq with p|p
          · have q : t₀ ∈ S i := by
              rcases hc i hi j hjs with k|k
              · exact absurd (k hti) hnot
              · exact k hjt
            rw [hin hti,hin q]
          · rw [← p,zero_mul,zero_mul]
        · rw [hout hnot,hin hjt]
          exact mul_pos hja (inv_pos.mpr (Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨t₀,hjt⟩)))
      exact (k.trans_le (hl.ge.trans (low_le ht))).false
  refine .inr ?_
  obtain ⟨i₁,hi₁,hS₁,ha₁⟩ := h
  have htri : ∀ i ∈ s, ¬ S i ⊂ σ → σ ⊆ S i := by
    intro i hi k
    rcases hc i hi i₁ hi₁ with p|p
    · rw [hS₁] at p
      by_contra q
      exact k ⟨p,q⟩
    · rwa [hS₁] at p
  let M := ∑ i ∈ s.filter (σ ⊆ S ·), a i * ((S i).card : ℝ)⁻¹
  let N := ∑ i ∈ s.filter (σ ⊂ S ·), a i * ((S i).card : ℝ)⁻¹
  let d := ∑ i ∈ s.filter (S · = σ), a i
  have hMN : M = N + d * (σ.card : ℝ)⁻¹ := by
    change _ = _ + (∑ i ∈ s.filter (S · = σ), a i) * _
    rw [Finset.sum_mul]
    have k : ∑ i ∈ s.filter (S · = σ), a i * (σ.card : ℝ)⁻¹ =
        ∑ i ∈ s.filter (S · = σ), a i * ((S i).card : ℝ)⁻¹ :=
      Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]
    have e : s.filter (σ ⊆ S ·) = s.filter (σ ⊂ S ·) ∪ s.filter (S · = σ) := by
      rw [← Finset.filter_or]
      refine Finset.filter_congr fun i _ => ⟨fun p => ?_,fun p => p.elim (·.1) fun q => q.ge⟩
      rcases eq_or_ne (S i) σ with q|q
      · exact .inr q
      · exact .inl ⟨p,fun r => q (Finset.Subset.antisymm r p)⟩
    rw [k]
    change ∑ i ∈ s.filter (σ ⊆ S ·), _ = _
    rw [e,Finset.sum_union]
    exact Finset.disjoint_filter.mpr fun i _ p q => p.2 q.le
  have hd : 0 ≤ d := Finset.sum_nonneg fun i _ => ha i
  have hNM : N ≤ M := hMN ▸ le_add_of_nonneg_right
    (mul_nonneg hd (inv_nonneg.mpr (Nat.cast_nonneg _)))
  have hN0 : 0 ≤ N := Finset.sum_nonneg fun i _ =>
    mul_nonneg (ha i) (inv_nonneg.mpr (Nat.cast_nonneg _))
  have h1 : ∀ t ∈ σ, M ≤ μ t := by
    intro t ht
    have k : M = ∑ i ∈ s.filter (σ ⊆ S ·), a i * if t ∈ S i then ((S i).card : ℝ)⁻¹ else 0 :=
      Finset.sum_congr rfl fun i hi => (hin ((Finset.mem_filter.mp hi).2 ht)).symm
    rw [k,hμ]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun i _ _ => hn t i
  have h2 : ∀ t ∉ σ, μ t ≤ N := by
    intro t ht
    have k : μ t = ∑ i ∈ s.filter (σ ⊂ S ·), a i * if t ∈ S i then ((S i).card : ℝ)⁻¹ else 0 := by
      rw [hμ]
      refine (Finset.sum_subset (Finset.filter_subset _ _) fun i hi p => hout fun q => ?_).symm
      have r : ¬ S i ⊂ σ := fun r => ht (r.1 q)
      exact p (Finset.mem_filter.mpr ⟨hi,htri i hi r,fun w => ht (w q)⟩)
    rw [k]
    refine Finset.sum_le_sum fun i _ => ?_
    split_ifs
    · exact le_rfl
    · rw [mul_zero]
      exact mul_nonneg (ha i) (inv_nonneg.mpr (Nat.cast_nonneg _))
  have h3 : ∃ t ∈ σ, μ t ≤ M := by
    have hex : ∃ t ∈ σ, ∀ i ∈ s, S i ⊂ σ → t ∉ S i := by
      rcases (s.filter (S · ⊂ σ)).eq_empty_or_nonempty with k|k
      · obtain ⟨t,ht⟩ := hσ
        exact ⟨t,ht,fun i hi p _ => Finset.notMem_empty i (k ▸ Finset.mem_filter.mpr ⟨hi,p⟩)⟩
      obtain ⟨j,hj,hmax⟩ := Finset.exists_max_image _ (fun i => (S i).card) k
      obtain ⟨hjs,hjσ⟩ := Finset.mem_filter.mp hj
      obtain ⟨t,ht,htj⟩ := Finset.exists_of_ssubset hjσ
      refine ⟨t,ht,fun i hi p q => htj ?_⟩
      rcases hc i hi j hjs with r|r
      · exact r q
      · exact (Finset.eq_of_subset_of_card_le r
          (hmax i (Finset.mem_filter.mpr ⟨hi,p⟩))).symm.subset q
    obtain ⟨t,ht,k⟩ := hex
    have e : μ t = M := by
      have p : M = ∑ i ∈ s.filter (σ ⊆ S ·), a i * if t ∈ S i then ((S i).card : ℝ)⁻¹ else 0 :=
        Finset.sum_congr rfl fun i hi => (hin ((Finset.mem_filter.mp hi).2 ht)).symm
      rw [p,hμ]
      refine (Finset.sum_subset (Finset.filter_subset _ _) fun i hi q => hout ?_).symm
      exact k i hi (by_contra fun r => q (Finset.mem_filter.mpr ⟨hi,htri i hi r⟩))
    exact ⟨t,ht,e.le⟩
  have hσU : σ ⊆ U := hS₁ ▸ hU i₁ hi₁
  have hhigh : high U μ σ = N := by
    refine le_antisymm (high_le hN0 fun t _ ht => h2 t ht) ?_
    rcases (s.filter (σ ⊂ S ·)).eq_empty_or_nonempty with k|k
    · change ∑ i ∈ s.filter (σ ⊂ S ·), _ ≤ _
      rw [k,Finset.sum_empty]
      exact high_nonneg _ _ _
    obtain ⟨j,hj,hmin⟩ := Finset.exists_min_image _ (fun i => (S i).card) k
    obtain ⟨hjs,hjσ⟩ := Finset.mem_filter.mp hj
    obtain ⟨t,ht,htσ⟩ := Finset.exists_of_ssubset hjσ
    refine le_trans ?_ (le_high (hU j hjs ht) htσ)
    have p : N = ∑ i ∈ s.filter (σ ⊂ S ·), a i * if t ∈ S i then ((S i).card : ℝ)⁻¹ else 0 := by
      refine Finset.sum_congr rfl fun i hi => (hin ?_).symm
      obtain ⟨his,_⟩ := Finset.mem_filter.mp hi
      rcases hc j hjs i his with r|r
      · exact r ht
      · exact (Finset.eq_of_subset_of_card_le r (hmin i hi)).symm.subset ht
    rw [p,hμ]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun i _ _ => hn t i
  have hlow : low μ σ = M := by
    obtain ⟨t,ht,k⟩ := h3
    exact le_antisymm ((low_le ht).trans k) (le_low hσ h1)
  have hsum : ∑ t ∈ σ, μ t = ∑ i ∈ s.filter (S · ⊂ σ), a i + σ.card * M := by
    have k (i : ι) : (∑ t ∈ σ, a i * if t ∈ S i then ((S i).card : ℝ)⁻¹ else 0) =
        a i * ((σ ∩ S i).card * ((S i).card : ℝ)⁻¹) := by
      rw [← Finset.mul_sum,Finset.sum_ite_mem,Finset.sum_const,nsmul_eq_mul]
    simp only [hμ]
    rw [Finset.sum_comm]
    simp only [k]
    rw [← Finset.sum_filter_add_sum_filter_not s (S · ⊂ σ)]
    congr 1
    · refine Finset.sum_congr rfl fun i hi => ?_
      obtain ⟨his,p⟩ := Finset.mem_filter.mp hi
      rw [Finset.inter_eq_right.mpr p.1,
        mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (hne i his).card_pos.ne'),mul_one]
    · change _ = _ * ∑ i ∈ s.filter (σ ⊆ S ·), a i * ((S i).card : ℝ)⁻¹
      have e : s.filter (fun i => ¬ S i ⊂ σ) = s.filter (σ ⊆ S ·) :=
        Finset.filter_congr fun i hi => ⟨htri i hi,fun p q => q.2 p⟩
      rw [e,Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.inter_eq_left.mpr (Finset.mem_filter.mp hi).2]
      ring
  refine ⟨?_,?_⟩
  · rw [lower,hlow,hhigh,max_eq_left hNM,
      excess_between hσU h1 (fun t _ ht => (h2 t ht).trans hNM),hsum]
    ring
  · have hc0 : (σ.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hσ.card_pos.ne'
    rw [upper,hhigh,excess_between hσU (fun t ht => hNM.trans (h1 t ht))
      (fun t _ ht => h2 t ht),hsum,hMN]
    change _ = _ + d
    rw [mul_add,mul_left_comm,mul_inv_cancel₀ hc0,mul_one]
    ring

end Combinatorics

section Vertices

variable {G : Type v} [Group G] {T : Type} [MulAction G T] [Countable T]

def code : T × T → ℕ := (Countable.exists_injective_nat (T × T)).choose

theorem code_injective : Function.Injective (code (T := T)) :=
  (Countable.exists_injective_nat (T × T)).choose_spec

variable (G) in
def Near (n : ℕ) (a b : T) : Prop :=
  a = b ∨ ∃ (g : G) (p : T × T), code p < n ∧ (g • p = (a,b) ∨ g • p = (b,a))

theorem Near.mono {n m : ℕ} (h : n ≤ m) {a b : T} : Near G n a b → Near G m a b :=
  Or.imp_right fun ⟨g,p,hp,he⟩ => ⟨g,p,hp.trans_le h,he⟩

theorem Near.smul (g : G) {n : ℕ} {a b : T} (h : Near G n a b) : Near G n (g • a) (g • b) := by
  rcases h with h|⟨k,p,hp,he⟩
  · exact .inl (congrArg _ h)
  · refine .inr ⟨g * k,p,hp,he.imp (fun he => ?_) fun he => ?_⟩
    · rw [mul_smul,he]
      rfl
    · rw [mul_smul,he]
      rfl

theorem exists_near (a b : T) : ∃ n, Near G n a b :=
  ⟨code (a,b) + 1,.inr ⟨1,(a,b),Nat.lt_succ_self _,.inl (one_smul _ _)⟩⟩

theorem finite_near (hfin : ∀ a b : T, (MulAction.orbit (MulAction.stabilizer G a) b).Finite)
    (n : ℕ) (a : T) : {b | Near G n a b}.Finite := by
  have h : ∀ c d : T, {b : T | ∃ g : G, g • c = a ∧ g • d = b}.Finite := by
    intro c d
    by_cases h : ∃ g : G, g • c = a
    · obtain ⟨k,hk⟩ := h
      refine ((hfin c d).image (k • ·)).subset ?_
      rintro _ ⟨g,hg,rfl⟩
      have hm : k⁻¹ * g ∈ MulAction.stabilizer G c := by
        rw [MulAction.mem_stabilizer_iff,mul_smul,hg,← hk,inv_smul_smul]
      exact ⟨(k⁻¹ * g) • d,⟨⟨_,hm⟩,rfl⟩,by simp only [smul_smul,mul_inv_cancel_left]⟩
    · exact finite_empty.subset fun _ ⟨g,hg,_⟩ => h ⟨g,hg⟩
  have hp : {p : T × T | code p < n}.Finite := (finite_Iio n).preimage code_injective.injOn
  refine ((finite_singleton a).union
    (hp.biUnion fun p _ => (h p.1 p.2).union (h p.2 p.1))).subset ?_
  rintro b (rfl|⟨g,p,hp,he|he⟩)
  · exact .inl rfl
  · exact .inr (mem_biUnion hp (.inl ⟨g,congrArg Prod.fst he,congrArg Prod.snd he⟩))
  · exact .inr (mem_biUnion hp (.inr ⟨g,congrArg Prod.snd he,congrArg Prod.fst he⟩))

variable (G) in
def Clique (n : ℕ) (σ : Finset T) : Prop := ∀ a ∈ σ, ∀ b ∈ σ, Near G n a b

theorem Clique.mono {n m : ℕ} {σ : Finset T} (h : n ≤ m) (k : Clique G n σ) : Clique G m σ :=
  fun a ha b hb => (k a ha b hb).mono h

theorem Clique.subset {n : ℕ} {σ τ : Finset T} (h : σ ⊆ τ) (k : Clique G n τ) : Clique G n σ :=
  fun a ha b hb => k a (h ha) b (h hb)

theorem Clique.smul (g : G) {n : ℕ} {σ : Finset T} (k : Clique G n σ) :
    Clique G n (σ.image (g • ·)) := by
  intro a' ha' b' hb'
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp ha'
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hb'
  exact (k a ha b hb).smul g

theorem exists_clique (σ : Finset T) : ∃ n, Clique G n σ := by
  choose f hf using fun p : T × T => exists_near (G := G) p.1 p.2
  exact ⟨(σ ×ˢ σ).sup f,fun a ha b hb =>
    (hf (a,b)).mono (Finset.le_sup (Finset.mk_mem_product ha hb))⟩

variable (G T) in
def Vertex : Type := {p : Finset T × ℕ // p.1.Nonempty ∧ Clique G p.2 p.1}

def Vertex.set (w : Vertex G T) : Finset T := w.1.1

def Vertex.level (w : Vertex G T) : ℕ := w.1.2

theorem Vertex.ext {w w' : Vertex G T} (h : w.set = w'.set) (k : w.level = w'.level) : w = w' :=
  Subtype.ext (Prod.ext h k)

instance : Countable (Vertex G T) :=
  inferInstanceAs (Countable {p : Finset T × ℕ // p.1.Nonempty ∧ Clique G p.2 p.1})

instance : SMul G (Vertex G T) :=
  ⟨fun g w => ⟨(w.set.image (g • ·),w.level),w.2.1.image _,w.2.2.smul g⟩⟩

instance : MulAction G (Vertex G T) where
  one_smul w := Vertex.ext (image_one_smul w.set) rfl
  mul_smul g h w := Vertex.ext (image_smul_smul g h w.set).symm rfl

instance : TopologicalSpace (Vertex G T) := ⊥

instance : DiscreteTopology (Vertex G T) := ⟨rfl⟩

instance [TopologicalSpace G] [TopologicalSpace T] [DiscreteTopology T] [ContinuousSMul G T] :
    ContinuousSMul G (Vertex G T) where
  continuous_smul := by
    refine continuous_prod_of_discrete_right.mpr fun w => ?_
    refine continuous_discrete_rng.mpr fun w' => isOpen_iff_mem_nhds.mpr fun g hg => ?_
    have h : ∀ᶠ k in 𝓝 g, ∀ t ∈ w.set, k • t = g • t := by
      rw [eventually_all_finset]
      intro t _
      exact (continuous_id.smul continuous_const).continuousAt.preimage_mem_nhds
        ((isOpen_discrete {g • t}).mem_nhds rfl)
    filter_upwards [h] with k hk
    change k • w = w'
    rw [← (show g • w = w' from hg)]
    exact Vertex.ext (Finset.image_congr fun t ht => hk t ht) rfl

def ambient (hfin : ∀ a b : T, (MulAction.orbit (MulAction.stabilizer G a) b).Finite) :
    Ambient G (Vertex G T) where
  faces := {F | F.Nonempty ∧ ∀ x ∈ F, ∀ y ∈ F, (x.set ⊆ y.set ∨ y.set ⊆ x.set) ∧
    (x.level < y.level → x.set ⊆ y.set) ∧ y.level ≤ x.level + 1 ∧ Clique G x.level y.set}
  nonempty_face _ h := h.1
  down _ h _ ht hn := ⟨hn,fun x hx y hy => h.2 x (ht hx) y (ht hy)⟩
  smul_face g s h := by
    refine ⟨h.1.image _,fun x hx y hy => ?_⟩
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hy
    have k := h.2 a ha b hb
    exact ⟨k.1.imp Finset.image_subset_image Finset.image_subset_image,
      fun l => Finset.image_subset_image (k.2.1 l),k.2.2.1,k.2.2.2.smul g⟩
  fixes s h g he w hw := by
    have hw' : g • w ∈ s := he ▸ Finset.mem_image_of_mem _ hw
    have hc : (g • w).set.card = w.set.card := card_image_smul g w.set
    refine Vertex.ext ?_ rfl
    rcases (h.2 _ hw' w hw).1 with k|k
    · exact Finset.eq_of_subset_of_card_le k hc.ge
    · exact (Finset.eq_of_subset_of_card_le k hc.le).symm
  finite_star w := by
    obtain ⟨a,ha⟩ := w.2.1
    have hB : {b | Near G (w.level + 1) a b}.Finite := finite_near hfin _ _
    have hN : {y : Vertex G T | y.set ⊆ hB.toFinset ∧ y.level ≤ w.level + 1}.Finite := by
      refine Finite.of_finite_image (f := fun y => (y.set,y.level)) ?_
        fun x _ y _ h => Vertex.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
      refine (hB.toFinset.powerset.finite_toSet.prod (finite_Iic (w.level + 1))).subset ?_
      rintro _ ⟨y,hy,rfl⟩
      exact ⟨Finset.mem_powerset.mpr hy.1,hy.2⟩
    refine (hN.toFinset.powerset.finite_toSet).subset fun F hF => ?_
    refine Finset.mem_powerset.mpr fun y hy => hN.mem_toFinset.mpr ?_
    have h := hF.1.2 w hF.2 y hy
    refine ⟨fun b hb => hB.mem_toFinset.mpr ?_,h.2.2.1⟩
    rcases h.1 with k|k
    · exact (y.2.2 a (k ha) b hb).mono h.2.2.1
    · exact (w.2.2 a ha b (k hb)).mono (Nat.le_succ _)

variable (hfin : ∀ a b : T, (MulAction.orbit (MulAction.stabilizer G a) b).Finite)

def point (μ : T →₀ ℝ) (h0 : ∀ t, 0 ≤ μ t) (h1 : ∑ t ∈ μ.support, μ t = 1) (r : ℝ)
    (hr : 0 ≤ r) (hc : Clique G ⌊r⌋₊ μ.support) : (ambient hfin).Space := by
  refine ⟨fun w => weight μ.support μ w.set w.level r,fun _ => le_max_left _ _,?_⟩
  let k := ⌊r⌋₊
  have hk1 : (k : ℝ) ≤ r := Nat.floor_le hr
  have hk2 : r < k + 1 := Nat.lt_floor_add_one r
  have hz : ∀ t ∉ μ.support, μ t = 0 := fun t ht => Finsupp.notMem_support_iff.mp ht
  have hset (w : Vertex G T) (h : weight μ.support μ w.set w.level r ≠ 0) :
      w.set ⊆ μ.support := fun t ht => Finsupp.mem_support_iff.mpr
    ((high_nonneg _ _ _).trans_lt ((mem_iff_of_weight_ne_zero hz h t).mp ht)).ne'
  have hlev (w : Vertex G T) (h : weight μ.support μ w.set w.level r ≠ 0) :
      w.level = k ∨ w.level = k + 1 := by
    have b := bounds_of_weight_ne_zero h
    have l : k < w.level + 1 := by
      have : (k : ℝ) < w.level + 1 := hk1.trans_lt b.2
      exact_mod_cast this
    have u : w.level < k + 2 := by
      have : (w.level : ℝ) < k + 2 := by linarith [b.1]
      exact_mod_cast this
    omega
  have hB : {w : Vertex G T | w.set ⊆ μ.support ∧ (w.level = k ∨ w.level = k + 1)}.Finite := by
    refine Finite.of_finite_image (f := fun y => (y.set,y.level)) ?_
      fun x _ y _ h => Vertex.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
    refine (μ.support.powerset.finite_toSet.prod ({k,k+1} : Finset ℕ).finite_toSet).subset ?_
    rintro _ ⟨y,hy,rfl⟩
    refine ⟨Finset.mem_powerset.mpr hy.1,?_⟩
    simpa only [Finset.coe_insert,Finset.coe_singleton,mem_insert_iff,mem_singleton_iff] using hy.2
  let F := hB.toFinset.filter fun w => weight μ.support μ w.set w.level r ≠ 0
  have hF (w : Vertex G T) : w ∈ F ↔ weight μ.support μ w.set w.level r ≠ 0 :=
    ⟨fun h => (Finset.mem_filter.mp h).2,fun h => Finset.mem_filter.mpr
      ⟨hB.mem_toFinset.mpr ⟨hset w h,hlev w h⟩,h⟩⟩
  have hsum : ∑ w ∈ F, weight μ.support μ w.set w.level r = 1 := by
    have e : ∑ w ∈ hB.toFinset, weight μ.support μ w.set w.level r =
        ∑ p ∈ (μ.support.powerset.filter Finset.Nonempty) ×ˢ ({k,k+1} : Finset ℕ),
          weight μ.support μ p.1 p.2 r := by
      refine Finset.sum_nbij (fun w => (w.set,w.level)) (fun w hw => ?_)
        (fun x _ y _ h => Vertex.ext (congrArg Prod.fst h) (congrArg Prod.snd h))
        (fun p hp => ?_) fun _ _ => rfl
      · have h := hB.mem_toFinset.mp hw
        refine Finset.mk_mem_product (Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mpr h.1,w.2.1⟩) ?_
        simpa only [Finset.mem_insert,Finset.mem_singleton] using h.2
      · obtain ⟨p1,p2⟩ := Finset.mem_product.mp hp
        obtain ⟨p3,p4⟩ := Finset.mem_filter.mp p1
        have p5 : p.2 = k ∨ p.2 = k + 1 := by
          simpa only [Finset.mem_insert,Finset.mem_singleton] using p2
        have p6 : k ≤ p.2 := by omega
        let w : Vertex G T := ⟨p,p4,(hc.subset (Finset.mem_powerset.mp p3)).mono p6⟩
        exact ⟨w,hB.mem_toFinset.mpr ⟨Finset.mem_powerset.mp p3,p5⟩,rfl⟩
    have q0 : (0 : ℝ) ≤ (k : ℝ) + 1 - r := by linarith
    have q1 : (k : ℝ) + 1 - r ≤ 1 := by linarith
    have two (σ : Finset T) (hσ : σ ⊆ μ.support) :
        ∑ n ∈ ({k,k+1} : Finset ℕ), weight μ.support μ σ n r =
          σ.card * max 0 (low μ σ - high μ.support μ σ) := by
      rw [Finset.sum_pair (show k ≠ k + 1 by omega),← upper_sub_lower hσ]
      have a0 : clip ((k : ℝ) - r) = 0 := clip_of_nonpos (by linarith)
      have a1 : clip ((k : ℝ) + 1 - r) = (k : ℝ) + 1 - r := clip_of_mem q0 q1
      have a2 : clip ((k : ℝ) + 1 + 1 - r) = 1 := clip_of_one_le (by linarith)
      simp only [weight,Nat.cast_add,Nat.cast_one,a0,a1,a2]
      exact interval_split (lower_nonneg _ _ _) (lower_le_upper _ _ _)
        ((upper_le_sum _ h0 _).trans h1.le)
    rw [Finset.sum_filter_ne_zero,e,Finset.sum_product,
      Finset.sum_congr rfl fun σ hσ => two σ (Finset.mem_powerset.mp (Finset.mem_filter.mp hσ).1),
      Finset.sum_filter_of_ne fun σ _ h => Finset.nonempty_iff_ne_empty.mpr fun k => h (by
        rw [k,Finset.card_empty,Nat.cast_zero,zero_mul]),sum_mass _ _ h0,h1]
  have hne : F.Nonempty := by
    refine Finset.nonempty_iff_ne_empty.mpr fun h => ?_
    rw [h,Finset.sum_empty] at hsum
    exact zero_ne_one hsum
  refine ⟨F,⟨hne,fun x hx y hy => ?_⟩,fun w hw => by_contra fun h => hw ((hF w).mpr h),hsum⟩
  have hx' := (hF x).mp hx
  have hy' := (hF y).mp hy
  have mx := mem_iff_of_weight_ne_zero hz hx'
  have my := mem_iff_of_weight_ne_zero hz hy'
  refine ⟨?_,fun l => ?_,?_,?_⟩
  · rcases le_total (high μ.support μ x.set) (high μ.support μ y.set) with h|h
    · exact .inr fun t ht => (mx t).mpr (h.trans_lt ((my t).mp ht))
    · exact .inl fun t ht => (my t).mpr (h.trans_lt ((mx t).mp ht))
  · by_contra hn
    obtain ⟨t,htx,hty⟩ := Finset.not_subset.mp hn
    have hsub : y.set ⊆ x.set := by
      intro a ha
      refine (mx a).mpr (lt_of_le_of_lt ?_ ((my a).mp ha))
      exact le_of_not_gt fun h => hty ((my t).mpr (h.trans ((mx t).mp htx)))
    obtain ⟨b,hb,hbx⟩ : ∃ b ∈ y.set, True := y.2.1.imp fun b hb => ⟨hb,trivial⟩
    have h1' : high μ.support μ x.set ≤ high μ.support μ y.set := by
      have p : μ t ≤ high μ.support μ y.set := le_high (hset x hx' htx) hty
      exact ((mx t).mp htx).le.trans p
    have h2' : low μ x.set ≤ high μ.support μ y.set :=
      (low_le htx).trans (le_high (hset x hx' htx) hty)
    have c : upper μ.support μ y.set ≤ lower μ.support μ x.set :=
      excess_antitone _ _ (max_le h2' h1')
    have d : clip (x.level + 1 - r) ≤ clip (y.level - r) := by
      refine max_le_max le_rfl (min_le_min le_rfl (sub_le_sub_right ?_ _))
      exact_mod_cast l
    exact ((of_weight_ne_zero hy').2.2.1.trans_le c |>.trans
      (of_weight_ne_zero hx').2.1 |>.trans_le d).false
  · have p := hlev x hx'
    have q := hlev y hy'
    omega
  · refine (hc.subset (hset y hy')).mono ?_
    have p := hlev x hx'
    omega

theorem point_smul {μ ν : T →₀ ℝ} {r s : ℝ} (g : G) (h : ∀ t, ν t = μ (g⁻¹ • t)) (hrs : s = r)
    (h0 : ∀ t, 0 ≤ μ t) (h1 : ∑ t ∈ μ.support, μ t = 1) (hr : 0 ≤ r)
    (hc : Clique G ⌊r⌋₊ μ.support)
    (k0 : ∀ t, 0 ≤ ν t) (k1 : ∑ t ∈ ν.support, ν t = 1) (ks : 0 ≤ s)
    (kc : Clique G ⌊s⌋₊ ν.support) :
    point hfin ν k0 k1 s ks kc = g • point hfin μ h0 h1 r hr hc := by
  subst hrs
  have h' (t : T) : ν (g • t) = μ t := by rw [h,inv_smul_smul]
  have hs : ν.support = μ.support.image (g • ·) := by
    ext t
    rw [Finsupp.mem_support_iff,Finset.mem_image]
    constructor
    · intro ht
      exact ⟨g⁻¹ • t,Finsupp.mem_support_iff.mpr (h t ▸ ht),smul_inv_smul g t⟩
    · rintro ⟨a,ha,rfl⟩
      rw [h']
      exact Finsupp.mem_support_iff.mp ha
  refine Subtype.ext (funext fun w => ?_)
  change weight ν.support ν w.set w.level s =
    weight μ.support μ (w.set.image (g⁻¹ • ·)) w.level s
  have e : w.set = (w.set.image (g⁻¹ • ·)).image (g • ·) := by
    rw [image_smul_smul,mul_inv_cancel,image_one_smul]
  conv_lhs => rw [hs,e]
  exact weight_image g _ _ _ _ h' _ _

def path {Y : Type*} [TopologicalSpace Y] (m : Y → T →₀ ℝ) (h0 : ∀ y t, 0 ≤ m y t)
    (h1 : ∀ y, ∑ t ∈ (m y).support, m y t = 1) (r : Y → ℝ) (hr0 : ∀ y, 0 ≤ r y)
    (hr : Continuous r) (hm : ∀ t, Continuous fun y => m y t)
    (hs : ∀ y, ∃ K : Finset T, ∀ᶠ z in 𝓝 y, (m z).support ⊆ K)
    (hc : ∀ y, Clique G ⌊r y⌋₊ (m y).support) : C(Y,(ambient hfin).Space) where
  toFun y := point hfin (m y) (h0 y) (h1 y) (r y) (hr0 y) (hc y)
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun w => continuous_iff_continuousAt.mpr
      fun y => ?_) _
    obtain ⟨K,hK⟩ := hs y
    refine (continuous_weight K w.set w.level hm hr).continuousAt.congr ?_
    filter_upwards [hK] with z hz
    exact weight_eq_of_subset hz _ _ _

def bary (σ : Finset T) : T →₀ ℝ := ∑ t ∈ σ, Finsupp.single t (σ.card : ℝ)⁻¹

omit [Countable T] in
theorem bary_apply (σ : Finset T) (t : T) :
    bary σ t = if t ∈ σ then (σ.card : ℝ)⁻¹ else 0 := by
  simp only [bary,Finsupp.finsetSum_apply,Finsupp.single_apply,Finset.sum_ite_eq']

def proj (x : (ambient hfin).Space) : T →₀ ℝ := ∑ᶠ w : Vertex G T, x.val w • bary w.set

def height (x : (ambient hfin).Space) : ℝ := ∑ᶠ w : Vertex G T, x.val w * w.level

theorem proj_apply (x : (ambient hfin).Space) (N : Finset (Vertex G T))
    (h : ∀ w, x.val w ≠ 0 → w ∈ N) (t : T) :
    proj hfin x t = ∑ w ∈ N, x.val w * if t ∈ w.set then (w.set.card : ℝ)⁻¹ else 0 := by
  have e : proj hfin x = ∑ w ∈ N, x.val w • bary w.set :=
    finsum_eq_sum_of_support_subset _ fun w hw => h w fun k => hw (by
      change x.val w • bary w.set = 0
      rw [k,zero_smul])
  simp only [e,Finsupp.finsetSum_apply,Finsupp.smul_apply,smul_eq_mul,bary_apply]

theorem height_eq (x : (ambient hfin).Space) (N : Finset (Vertex G T))
    (h : ∀ w, x.val w ≠ 0 → w ∈ N) : height hfin x = ∑ w ∈ N, x.val w * w.level :=
  finsum_eq_sum_of_support_subset _ fun w hw => h w fun k => hw (by
    change x.val w * (w.level : ℝ) = 0
    rw [k,zero_mul])

theorem exists_vertexSupport (x : (ambient hfin).Space) :
    ∃ N : Finset (Vertex G T), ∀ w, x.val w ≠ 0 → w ∈ N := by
  obtain ⟨s,_,ho,_⟩ := x.prop.2
  exact ⟨s,fun w hw => by_contra fun h => hw (ho w h)⟩

theorem proj_nonneg (x : (ambient hfin).Space) (t : T) : 0 ≤ proj hfin x t := by
  obtain ⟨N,hN⟩ := exists_vertexSupport hfin x
  rw [proj_apply hfin x N hN]
  refine Finset.sum_nonneg fun w _ => mul_nonneg (x.prop.1 w) ?_
  split_ifs
  · exact inv_nonneg.mpr (Nat.cast_nonneg _)
  · exact le_rfl

theorem support_proj (x : (ambient hfin).Space) (N : Finset (Vertex G T))
    (h : ∀ w, x.val w ≠ 0 → w ∈ N) : (proj hfin x).support ⊆ N.biUnion Vertex.set := by
  intro t ht
  by_contra k
  refine Finsupp.mem_support_iff.mp ht ((proj_apply hfin x N h t).trans
    (Finset.sum_eq_zero fun w hw => ?_))
  rw [ite_eq_right fun l => k (Finset.mem_biUnion.mpr ⟨w,hw,l⟩),mul_zero]

theorem sum_proj (x : (ambient hfin).Space) :
    ∑ t ∈ (proj hfin x).support, proj hfin x t = 1 := by
  obtain ⟨s,_,ho,hsum⟩ := x.prop.2
  have hN : ∀ w, x.val w ≠ 0 → w ∈ s := fun w hw => by_contra fun h => hw (ho w h)
  rw [Finset.sum_subset (support_proj hfin x s hN) fun t _ ht => Finsupp.notMem_support_iff.mp ht]
  simp only [proj_apply hfin x s hN]
  rw [Finset.sum_comm,← hsum]
  refine Finset.sum_congr rfl fun w hw => ?_
  rw [← Finset.mul_sum,Finset.sum_ite_mem,Finset.sum_const,nsmul_eq_mul,
    Finset.inter_eq_right.mpr (Finset.subset_biUnion_of_mem Vertex.set hw),
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr w.2.1.card_pos.ne'),mul_one]

theorem proj_smul (g : G) (x : (ambient hfin).Space) (t : T) :
    proj hfin (g • x) t = proj hfin x (g⁻¹ • t) := by
  obtain ⟨N,hN⟩ := exists_vertexSupport hfin x
  have hg : ∀ w, (g • x).val w ≠ 0 → w ∈ N.image (g • ·) := fun w hw =>
    Finset.mem_image.mpr ⟨g⁻¹ • w,hN _ hw,smul_inv_smul g w⟩
  rw [proj_apply hfin x N hN,proj_apply hfin (g • x) _ hg,
    Finset.sum_image fun a _ b _ h => MulAction.injective g h]
  refine Finset.sum_congr rfl fun w _ => ?_
  have e : (g • x).val (g • w) = x.val w := by
    rw [Ambient.smul_val,inv_smul_smul]
  have m : t ∈ (g • w).set ↔ g⁻¹ • t ∈ w.set := by
    change t ∈ w.set.image (g • ·) ↔ _
    rw [Finset.mem_image]
    refine ⟨?_,fun h => ⟨_,h,smul_inv_smul g t⟩⟩
    rintro ⟨a,ha,rfl⟩
    rwa [inv_smul_smul]
  have c : (g • w).set.card = w.set.card := card_image_smul g w.set
  rw [e,c]
  simp only [m]

theorem height_smul (g : G) (x : (ambient hfin).Space) :
    height hfin (g • x) = height hfin x := by
  obtain ⟨N,hN⟩ := exists_vertexSupport hfin x
  have hg : ∀ w, (g • x).val w ≠ 0 → w ∈ N.image (g • ·) := fun w hw =>
    Finset.mem_image.mpr ⟨g⁻¹ • w,hN _ hw,smul_inv_smul g w⟩
  rw [height_eq hfin x N hN,height_eq hfin (g • x) _ hg,
    Finset.sum_image fun a _ b _ h => MulAction.injective g h]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Ambient.smul_val,inv_smul_smul]
  rfl

theorem height_nonneg (x : (ambient hfin).Space) : 0 ≤ height hfin x :=
  finsum_nonneg fun w => mul_nonneg (x.prop.1 w) (Nat.cast_nonneg _)

theorem continuous_proj (t : T) : Continuous fun x : (ambient hfin).Space => proj hfin x t := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  obtain ⟨N,hN⟩ := (ambient hfin).exists_local_support x
  have h : Continuous fun y : (ambient hfin).Space =>
      ∑ w ∈ N, y.val w * if t ∈ w.set then (w.set.card : ℝ)⁻¹ else 0 :=
    continuous_finsetSum _ fun w _ =>
      ((ambient hfin).continuous_coordinate w).mul continuous_const
  refine h.continuousAt.congr ?_
  filter_upwards [hN] with y hy
  exact (proj_apply hfin y N hy t).symm

theorem continuous_height : Continuous (height hfin) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  obtain ⟨N,hN⟩ := (ambient hfin).exists_local_support x
  have h : Continuous fun y : (ambient hfin).Space => ∑ w ∈ N, y.val w * w.level :=
    continuous_finsetSum _ fun w _ =>
      ((ambient hfin).continuous_coordinate w).mul continuous_const
  refine h.continuousAt.congr ?_
  filter_upwards [hN] with y hy
  exact (height_eq hfin y N hy).symm

theorem exists_local_support_proj (x : (ambient hfin).Space) :
    ∃ K : Finset T, ∀ᶠ y in 𝓝 x, (proj hfin y).support ⊆ K := by
  obtain ⟨N,hN⟩ := (ambient hfin).exists_local_support x
  exact ⟨N.biUnion Vertex.set,hN.mono fun y hy => support_proj hfin y N hy⟩

theorem clique_proj (x : (ambient hfin).Space) :
    Clique G ⌊height hfin x⌋₊ (proj hfin x).support := by
  obtain ⟨s,hs,ho,hsum⟩ := x.prop.2
  have hN : ∀ w, x.val w ≠ 0 → w ∈ s := fun w hw => by_contra fun h => hw (ho w h)
  obtain ⟨w₀,hw₀,hmin⟩ := s.exists_min_image Vertex.level hs.1
  have hk : w₀.level ≤ ⌊height hfin x⌋₊ := by
    refine Nat.le_floor ?_
    rw [height_eq hfin x s hN]
    calc (w₀.level : ℝ) = ∑ w ∈ s, x.val w * w₀.level := by rw [← Finset.sum_mul,hsum,one_mul]
      _ ≤ ∑ w ∈ s, x.val w * w.level := Finset.sum_le_sum fun w hw =>
          mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hmin w hw)) (x.prop.1 w)
  intro a ha b hb
  obtain ⟨u,hu,hau⟩ := Finset.mem_biUnion.mp (support_proj hfin x s hN ha)
  obtain ⟨w,hw,hbw⟩ := Finset.mem_biUnion.mp (support_proj hfin x s hN hb)
  rcases (hs.2 u hu w hw).1 with h|h
  · exact ((hs.2 w₀ hw₀ w hw).2.2.2 a (h hau) b hbw).mono hk
  · exact ((hs.2 w₀ hw₀ u hu).2.2.2 a hau b (h hbw)).mono hk

theorem point_eq (x : (ambient hfin).Space) {μ : T →₀ ℝ} (hμ : μ = proj hfin x)
    {r : ℝ} (hrx : r = height hfin x) (h0 : ∀ t, 0 ≤ μ t) (h1 : ∑ t ∈ μ.support, μ t = 1)
    (hr : 0 ≤ r) (hc : Clique G ⌊r⌋₊ μ.support) : point hfin μ h0 h1 r hr hc = x := by
  subst hμ hrx
  refine Subtype.ext (funext fun v => ?_)
  change weight (proj hfin x).support (proj hfin x) v.set v.level (height hfin x) = x.val v
  obtain ⟨s,hs,ho,hsum⟩ := x.prop.2
  have hN : ∀ w, x.val w ≠ 0 → w ∈ s := fun w hw => by_contra fun h => hw (ho w h)
  obtain ⟨w₀,hw₀,hmin⟩ := s.exists_min_image Vertex.level hs.1
  let k := w₀.level
  have hlev : ∀ w ∈ s, w.level = k ∨ w.level = k + 1 := fun w hw => by
    have a := hmin w hw
    have b := (hs.2 w₀ hw₀ w hw).2.2.1
    omega
  let U := s.biUnion Vertex.set
  rw [← weight_eq_of_subset (support_proj hfin x s hN)]
  have hsplit (P : Vertex G T → Prop) [DecidablePred P] : ∑ w ∈ s.filter P, x.val w =
      ∑ w ∈ s.filter (fun w => P w ∧ w.level = k), x.val w +
        ∑ w ∈ s.filter (fun w => P w ∧ w.level = k + 1), x.val w := by
    rw [← Finset.sum_filter_add_sum_filter_not (s.filter P) (fun w => w.level = k),
      Finset.filter_filter,Finset.filter_filter]
    congr 2
    refine Finset.filter_congr fun w hw => and_congr_right fun _ => ?_
    have := hlev w hw
    omega
  let q := ∑ w ∈ s.filter (fun w => w.level = k + 1), x.val w
  let L := ∑ w ∈ s.filter (fun w => w.level = k), x.val w
  have hLq : L + q = 1 := by
    rw [← hsum,← Finset.sum_filter_add_sum_filter_not s (fun w => w.level = k)]
    change _ + ∑ w ∈ s.filter (fun w => w.level = k + 1), x.val w = _
    congr 2
    refine Finset.filter_congr fun w hw => ?_
    have := hlev w hw
    omega
  have hnn (p : Vertex G T → Prop) [DecidablePred p] : 0 ≤ ∑ w ∈ s.filter p, x.val w :=
    Finset.sum_nonneg fun w _ => x.prop.1 w
  have hq0 : 0 ≤ q := hnn _
  have hL0 : 0 ≤ L := hnn _
  have hht : height hfin x = k + q := by
    have e : ∑ w ∈ s, x.val w * w.level =
        ∑ w ∈ s, (x.val w * k + if w.level = k + 1 then x.val w else 0) := by
      refine Finset.sum_congr rfl fun w hw => ?_
      rcases hlev w hw with h|h
      · rw [ite_eq_right (by omega),add_zero,h]
      · rw [ite_eq_left h,h,Nat.cast_add,Nat.cast_one,mul_add,mul_one]
    rw [height_eq hfin x s hN,e,Finset.sum_add_distrib,← Finset.sum_mul,hsum,one_mul,
      ← Finset.sum_filter]
  have hxv : x.val v =
      ∑ w ∈ s.filter (fun w => w.set = v.set ∧ w.level = v.level), x.val w := by
    have e : s.filter (fun w => w.set = v.set ∧ w.level = v.level) = s.filter (· = v) :=
      Finset.filter_congr fun w _ =>
        ⟨fun h => Vertex.ext h.1 h.2,fun h => h ▸ ⟨rfl,rfl⟩⟩
    rw [e,Finset.sum_filter,Finset.sum_ite_eq']
    split_ifs with h
    · rfl
    · exact ho v h
  let d := ∑ w ∈ s.filter (fun w => w.set = v.set), x.val w
  have hch := chain_weights s Vertex.set x.val x.prop.1 (fun w _ => w.2.1)
    (fun i hi j hj => (hs.2 i hi j hj).1) U
    (fun w hw => Finset.subset_biUnion_of_mem Vertex.set hw) (proj hfin x)
    (proj_apply hfin x s hN) v.set v.2.1
  by_cases hd : d = 0
  · have e : lower U (proj hfin x) v.set = upper U (proj hfin x) v.set := by
      rcases hch with h|h
      · exact h.1
      · rw [h.1,h.2]
        change _ = _ + d
        rw [hd,add_zero]
    have z : x.val v = 0 := by
      rw [hxv]
      refine le_antisymm (le_trans ?_ hd.le) (hnn _)
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun w hw => ?_) fun w _ _ => x.prop.1 w
      have h := Finset.mem_filter.mp hw
      exact Finset.mem_filter.mpr ⟨h.1,h.2.1⟩
    rw [weight_eq_zero_of_eq e,z]
  have hdpos : 0 < d := (hnn _).lt_of_ne' hd
  obtain ⟨hA,hB⟩ : lower U (proj hfin x) v.set = ∑ w ∈ s.filter (fun w => w.set ⊂ v.set), x.val w ∧
      upper U (proj hfin x) v.set =
        ∑ w ∈ s.filter (fun w => w.set ⊂ v.set), x.val w + d :=
    hch.resolve_left fun h => hd h.2
  let α := ∑ w ∈ s.filter (fun w => w.set = v.set ∧ w.level = k), x.val w
  let β := ∑ w ∈ s.filter (fun w => w.set = v.set ∧ w.level = k + 1), x.val w
  let Pk := ∑ w ∈ s.filter (fun w => w.set ⊂ v.set ∧ w.level = k), x.val w
  let Pk' := ∑ w ∈ s.filter (fun w => w.set ⊂ v.set ∧ w.level = k + 1), x.val w
  have hdαβ : d = α + β := hsplit _
  have hP : ∑ w ∈ s.filter (fun w => w.set ⊂ v.set), x.val w = Pk + Pk' := hsplit _
  have hPk : 0 ≤ Pk := hnn _
  have hPk' : 0 ≤ Pk' := hnn _
  have hα0 : 0 ≤ α := hnn _
  have hβ0 : 0 ≤ β := hnn _
  have hex {p : Vertex G T → Prop} [DecidablePred p] (h : 0 < ∑ w ∈ s.filter p, x.val w) :
      ∃ w ∈ s, p w ∧ 0 < x.val w := by
    obtain ⟨w,hw,hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero h.ne'
    exact ⟨w,(Finset.mem_filter.mp hw).1,(Finset.mem_filter.mp hw).2,(x.prop.1 w).lt_of_ne' hp⟩
  have hdis : Disjoint (s.filter (fun w => w.set ⊂ v.set ∧ w.level = k))
      (s.filter (fun w => w.set = v.set ∧ w.level = k)) :=
    Finset.disjoint_filter.mpr fun w _ a b => a.1.ne b.1
  have hL1 : Pk + α ≤ L := by
    change ∑ w ∈ s.filter _, x.val w + ∑ w ∈ s.filter _, x.val w ≤ _
    rw [← Finset.sum_union hdis]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun w hw => ?_) fun w _ _ => x.prop.1 w
    rcases Finset.mem_union.mp hw with h|h
    · have h' := Finset.mem_filter.mp h
      exact Finset.mem_filter.mpr ⟨h'.1,h'.2.2⟩
    · have h' := Finset.mem_filter.mp h
      exact Finset.mem_filter.mpr ⟨h'.1,h'.2.2⟩
  have hL2 : 0 < β → L = Pk + α := by
    intro hb
    obtain ⟨u,hu,⟨hus,hul⟩,_⟩ := hex hb
    refine le_antisymm ?_ hL1
    change _ ≤ ∑ w ∈ s.filter _, x.val w + ∑ w ∈ s.filter _, x.val w
    rw [← Finset.sum_union hdis]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun w hw => ?_) fun w _ _ => x.prop.1 w
    obtain ⟨hws,hwl⟩ := Finset.mem_filter.mp hw
    have sub : w.set ⊆ v.set := hus ▸ (hs.2 w hws u hu).2.1 (by omega)
    rcases eq_or_ne w.set v.set with e|e
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hws,e,hwl⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
        ⟨hws,⟨sub,fun r => e (Finset.Subset.antisymm sub r)⟩,hwl⟩)
  have hα1 : 0 < α → Pk' = 0 := by
    intro ha
    obtain ⟨u,hu,⟨hus,hul⟩,_⟩ := hex ha
    refine Finset.sum_eq_zero fun w hw => ?_
    obtain ⟨hws,hwv,hwl⟩ := Finset.mem_filter.mp hw
    have sub : v.set ⊆ w.set := hus ▸ (hs.2 u hu w hws).2.1 (by omega)
    exact absurd sub hwv.2
  have hle : Pk + Pk' + d ≤ 1 := by
    rw [← hP,← hB]
    exact (upper_le_sum U (proj_nonneg hfin x) _).trans
      ((Finset.sum_subset (support_proj hfin x s hN)
        fun t _ ht => Finsupp.notMem_support_iff.mp ht).symm.trans (sum_proj hfin x)).le
  have hq1 : q ≤ 1 := by linarith
  rw [hxv,weight,hA,hB,hP,hht]
  have hPP : 0 ≤ Pk + Pk' := add_nonneg hPk hPk'
  rcases lt_trichotomy v.level k with h|h|h
  · have h' : (v.level : ℝ) + 1 ≤ k := by exact_mod_cast h
    have c : clip ((v.level : ℝ) + 1 - (k + q)) = 0 := clip_of_nonpos (by linarith)
    have z : ∑ w ∈ s.filter (fun w => w.set = v.set ∧ w.level = v.level), x.val w = 0 := by
      refine Finset.sum_eq_zero fun w hw => ?_
      obtain ⟨hws,_,hwl⟩ := Finset.mem_filter.mp hw
      have := hlev w hws
      omega
    rw [z,c]
    exact max_eq_left (sub_nonpos.mpr ((min_le_right _ _).trans
      ((le_max_of_le_left hPP))))
  · have c0 : clip ((v.level : ℝ) - (k + q)) = 0 := by
      rw [h]
      exact clip_of_nonpos (by linarith)
    have c1 : clip ((v.level : ℝ) + 1 - (k + q)) = L := by
      rw [h,show (k : ℝ) + 1 - (k + q) = L by linarith]
      exact clip_of_mem hL0 (by linarith)
    have z : ∑ w ∈ s.filter (fun w => w.set = v.set ∧ w.level = v.level), x.val w = α := by
      rw [h]
    rw [z,c0,c1,max_eq_left hPP]
    rcases hα0.lt_or_eq with ha|ha
    · have p := hα1 ha
      have m : min (Pk + Pk' + d) L = Pk + α := by
        rcases hβ0.lt_or_eq with hb|hb
        · rw [hL2 hb]
          exact min_eq_right (by linarith)
        · rw [show Pk + Pk' + d = Pk + α by linarith]
          exact min_eq_left hL1
      rw [m,p,add_zero,add_sub_cancel_left,max_eq_right hα0]
    · have hb : 0 < β := by linarith
      rw [← ha]
      refine max_eq_left (sub_nonpos.mpr ((min_le_right _ _).trans ?_))
      rw [hL2 hb]
      linarith
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt h) with h'|h'
    · have hv : v.level = k + 1 := h'.symm
      have c0 : clip ((v.level : ℝ) - (k + q)) = L := by
        rw [hv,Nat.cast_add,Nat.cast_one,show (k : ℝ) + 1 - (k + q) = L by linarith]
        exact clip_of_mem hL0 (by linarith)
      have c1 : clip ((v.level : ℝ) + 1 - (k + q)) = 1 := by
        rw [hv,Nat.cast_add,Nat.cast_one]
        exact clip_of_one_le (by linarith)
      have z : ∑ w ∈ s.filter (fun w => w.set = v.set ∧ w.level = v.level), x.val w = β := by
        rw [hv]
      rw [z,c0,c1,min_eq_left hle]
      rcases hβ0.lt_or_eq with hb|hb
      · have l := hL2 hb
        rcases hα0.lt_or_eq with ha|ha
        · have p := hα1 ha
          rw [max_eq_right (show Pk + Pk' ≤ L by linarith),
            show Pk + Pk' + d - L = β by linarith,max_eq_right hβ0]
        · rw [max_eq_left (show L ≤ Pk + Pk' by linarith),add_sub_cancel_left,
            show d = β by linarith,max_eq_right hβ0]
      · have ha : 0 < α := by linarith
        have p := hα1 ha
        rw [← hb]
        refine max_eq_left (sub_nonpos.mpr (le_trans ?_ (le_max_right _ _)))
        linarith
    · have h'' : (k : ℝ) + 2 ≤ v.level := by exact_mod_cast h'
      have c : clip ((v.level : ℝ) - (k + q)) = 1 := clip_of_one_le (by linarith)
      have z : ∑ w ∈ s.filter (fun w => w.set = v.set ∧ w.level = v.level), x.val w = 0 := by
        refine Finset.sum_eq_zero fun w hw => ?_
        obtain ⟨hws,_,hwl⟩ := Finset.mem_filter.mp hw
        have := hlev w hws
        omega
      rw [z,c]
      exact max_eq_left (sub_nonpos.mpr (((min_le_left _ _).trans hle).trans (le_max_right _ _)))

end Vertices

section Model

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G]
  {T : Type} [MulAction G T] [TopologicalSpace T] [DiscreteTopology T] [ContinuousSMul G T]

theorem exists_orbitMeasure (a : T) {Z : Type u} [TopologicalSpace Z] [T2Space Z]
    [LocallyCompactSpace Z] [SecondCountableTopology Z] [MulAction G Z] [ContinuousSMul G Z]
    [ProperSMul G Z] :
    ∃ m : Z → T →₀ ℝ, (∀ z t, 0 ≤ m z t) ∧ (∀ z, ∑ t ∈ (m z).support, m z t = 1) ∧
      (∀ t, Continuous fun z => m z t) ∧ (∀ z, ∃ K : Finset T, ∀ᶠ y in 𝓝 z, (m y).support ⊆ K) ∧
      ∀ (g : G) z t, m (g • z) t = m z (g⁻¹ • t) := by
  borelize G
  obtain ⟨c,h0,hp,h1⟩ := Amenable.HigsonKasparov.ProperExtension.exists_properCutoff
    (G := G) (X := Z) haar
  let A (t : T) : Set G := {g | g • a = t}
  have horb : Continuous fun g : G => g • a := continuous_id.smul continuous_const
  have hAc (t : T) : IsClosed (A t) := (isClosed_discrete {t}).preimage horb
  have hAm (t : T) : MeasurableSet (A t) := (hAc t).measurableSet
  have hcont (z : Z) : Continuous fun g : G => c (g⁻¹ • z) :=
    c.continuous.comp (continuous_inv.smul continuous_const)
  let f (z : Z) (t : T) : ℝ := ∫ g in A t, c (g⁻¹ • z) ∂(haar : Measure G)
  have hloc (z : Z) : ∃ V ∈ 𝓝 z, ∃ D : Set G, IsCompact D ∧
      ∀ x ∈ V, ∀ g : G, c (g⁻¹ • x) ≠ 0 → g ∈ D := by
    obtain ⟨V,hV,hzV⟩ := exists_compact_mem_nhds z
    obtain ⟨L,hL,h⟩ := hp V hV
    exact ⟨V,hzV,_,Amenable.HigsonKasparov.ProperExtension.isCompact_inverse_transporter hV hL,
      fun x hx g hg => ⟨x,hx,h g⁻¹ x hx hg⟩⟩
  have hsupp (z : Z) : ∃ K : Finset T, ∀ᶠ x in 𝓝 z, ∀ g : G, c (g⁻¹ • x) ≠ 0 → g • a ∈ K := by
    obtain ⟨V,hV,D,hD,h⟩ := hloc z
    have k : ((fun g : G => g • a) '' D).Finite := (hD.image horb).finite_of_discrete
    refine ⟨k.toFinset,?_⟩
    filter_upwards [hV] with x hx g hg
    exact k.mem_toFinset.mpr ⟨g,h x hx g hg,rfl⟩
  choose K hK using hsupp
  have hzero (x : Z) (s : Finset T) (hs : ∀ g : G, c (g⁻¹ • x) ≠ 0 → g • a ∈ s) (t : T)
      (ht : f x t ≠ 0) : t ∈ s := by
    by_contra h
    refine ht (setIntegral_eq_zero_of_forall_eq_zero fun g hg => by_contra fun k => h ?_)
    have e : g • a = t := hg
    exact e ▸ hs g k
  let m (z : Z) : T →₀ ℝ := Finsupp.onFinset (K z) (f z)
    fun t ht => hzero z (K z) (hK z).self_of_nhds t ht
  have hint (x : Z) : Integrable (fun g : G => c (g⁻¹ • x)) (haar : Measure G) := by
    obtain ⟨V,hV,D,hD,h⟩ := hloc x
    refine (hcont x).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hD fun g hg => by_contra fun k => hg ?_)
    exact h x (mem_of_mem_nhds hV) g k
  refine ⟨m,fun z t => integral_nonneg fun g => h0 _,fun z => ?_,fun t => ?_,fun z => ?_,
    fun g z t => ?_⟩
  · rw [Finset.sum_subset Finsupp.support_onFinset_subset
      fun t _ ht => Finsupp.notMem_support_iff.mp ht]
    change ∑ t ∈ K z, ∫ g in A t, c (g⁻¹ • z) ∂(haar : Measure G) = 1
    rw [← integral_biUnion_finset (K z) (fun t _ => hAm t)
      (fun t _ t' _ h => disjoint_left.mpr fun g (p : g • a = t) (q : g • a = t') =>
        h (p.symm.trans q)) (fun t _ => (hint z).integrableOn),
      setIntegral_eq_integral_of_forall_compl_eq_zero,h1]
    intro g hg
    by_contra k
    exact hg (mem_iUnion₂.mpr ⟨g • a,(hK z).self_of_nhds g k,rfl⟩)
  · refine continuous_iff_continuousAt.mpr fun z => ?_
    obtain ⟨V,hV,D,hD,h⟩ := hloc z
    have he : Continuous fun x => ∫ g in A t ∩ D, c (g⁻¹ • x) ∂(haar : Measure G) :=
      continuous_parametric_integral_of_continuous
        (f := fun (x : Z) (g : G) => c (g⁻¹ • x))
        (c.continuous.comp ((continuous_inv.comp continuous_snd).smul continuous_fst))
        (hD.inter_left (hAc t))
    refine he.continuousAt.congr ?_
    filter_upwards [hV] with x hx
    refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (hAm t) inter_subset_left
      fun g hg => by_contra fun k => hg.2 ⟨hg.1,h x hx g k⟩).symm
  · refine ⟨K z,?_⟩
    filter_upwards [hK z] with x hx t ht
    exact hzero x (K z) hx t (Finsupp.mem_support_iff.mp ht)
  · change ∫ h in A t, c (h⁻¹ • g • z) ∂(haar : Measure G) =
      ∫ h in A (g⁻¹ • t), c (h⁻¹ • z) ∂(haar : Measure G)
    rw [← integral_indicator (hAm _),← integral_indicator (hAm _),
      ← integral_mul_left_eq_self _ g]
    refine integral_congr_ae (ae_of_all _ fun h => ?_)
    have e : g * h ∈ A t ↔ h ∈ A (g⁻¹ • t) := by
      change (g * h) • a = t ↔ h • a = g⁻¹ • t
      rw [mul_smul,eq_inv_smul_iff]
    have w : (g * h)⁻¹ • g • z = h⁻¹ • z := by
      rw [mul_inv_rev,mul_smul,inv_smul_smul]
    simp only [indicator_apply,e,w]

variable [Countable T]
  (hfin : ∀ a b : T, (MulAction.orbit (MulAction.stabilizer G a) b).Finite)

theorem isEGModel (a : T) :
    Statement.IsEGModel.{u} G (ULift.{u} (ambient hfin).Space) := by
  intro Z _ _ _ _ _ _ _
  refine ⟨?_,fun f f' hf hf' => ?_⟩
  · obtain ⟨m,h0,h1,hm,hs,he⟩ := exists_orbitMeasure (G := G) (Z := Z) a
    have hn (z : Z) : ∃ n, Clique G n (m z).support := exists_clique _
    have hsup (g : G) (z : Z) : (m (g • z)).support = (m z).support.image (g • ·) := by
      ext t
      rw [Finsupp.mem_support_iff,he,Finset.mem_image]
      constructor
      · intro ht
        exact ⟨g⁻¹ • t,Finsupp.mem_support_iff.mpr ht,smul_inv_smul g t⟩
      · rintro ⟨b,hb,rfl⟩
        rw [inv_smul_smul]
        exact Finsupp.mem_support_iff.mp hb
    have hle (g : G) (z : Z) : Nat.find (hn (g • z)) ≤ Nat.find (hn z) :=
      Nat.find_min' _ ((hsup g z).symm ▸ (Nat.find_spec (hn z)).smul g)
    have hinv (g : G) (z : Z) : Nat.find (hn (g • z)) = Nat.find (hn z) := by
      refine le_antisymm (hle g z) ?_
      have h := hle g⁻¹ (g • z)
      rwa [inv_smul_smul] at h
    obtain ⟨R,hR,hRN⟩ := exists_invariant_ge (G := G) (fun z => Nat.find (hn z)) hinv fun z => by
      obtain ⟨K,hK⟩ := hs z
      obtain ⟨n,hk⟩ := exists_clique (G := G) K
      exact ⟨n,hK.mono fun y hy => Nat.find_min' _ (hk.subset hy)⟩
    have hR0 (z : Z) : 0 ≤ R z := (Nat.cast_nonneg _).trans (hRN z)
    have hc (z : Z) : Clique G ⌊R z⌋₊ (m z).support :=
      (Nat.find_spec (hn z)).mono (Nat.le_floor (hRN z))
    let p := path hfin m h0 h1 R hR0 R.continuous hm hs hc
    refine ⟨⟨fun z => ULift.up (p z),continuous_uliftUp.comp p.continuous⟩,fun g z => ?_⟩
    exact congrArg ULift.up (point_smul hfin g (he g z) (hR g z) (h0 z) (h1 z) (hR0 z) (hc z)
      (h0 _) (h1 _) (hR0 _) (hc _))
  let x (z : Z) := (f z).down
  let y (z : Z) := (f' z).down
  have xg (g : G) (z : Z) : x (g • z) = g • x z := congrArg ULift.down (hf g z)
  have yg (g : G) (z : Z) : y (g • z) = g • y z := congrArg ULift.down (hf' g z)
  have xc : Continuous x := continuous_uliftDown.comp f.continuous
  have yc : Continuous y := continuous_uliftDown.comp f'.continuous
  let μ (z : Z) := proj hfin (x z)
  let ν (z : Z) := proj hfin (y z)
  let r (z : Z) := height hfin (x z)
  let s (z : Z) := height hfin (y z)
  have hn (z : Z) : ∃ n, Clique G n ((μ z).support ∪ (ν z).support) := exists_clique _
  have hsup (w : Z → (ambient hfin).Space) (wg : ∀ (g : G) z, w (g • z) = g • w z)
      (g : G) (z : Z) : (proj hfin (w (g • z))).support ⊆
      (proj hfin (w z)).support.image (g • ·) := by
    intro t ht
    rw [Finsupp.mem_support_iff,wg,proj_smul] at ht
    exact Finset.mem_image.mpr ⟨g⁻¹ • t,Finsupp.mem_support_iff.mpr ht,smul_inv_smul g t⟩
  have hle (g : G) (z : Z) : Nat.find (hn (g • z)) ≤ Nat.find (hn z) := by
    refine Nat.find_min' _ (((Nat.find_spec (hn z)).smul g).subset ?_)
    rw [Finset.image_union]
    exact Finset.union_subset_union (hsup x xg g z) (hsup y yg g z)
  have hinv (g : G) (z : Z) : Nat.find (hn (g • z)) = Nat.find (hn z) := by
    refine le_antisymm (hle g z) ?_
    have h := hle g⁻¹ (g • z)
    rwa [inv_smul_smul] at h
  have hb (z : Z) : ∃ n, ∀ᶠ w in 𝓝 z, Nat.find (hn w) ≤ n := by
    obtain ⟨K,hK⟩ := exists_local_support_proj hfin (x z)
    obtain ⟨L,hL⟩ := exists_local_support_proj hfin (y z)
    obtain ⟨n,hk⟩ := exists_clique (G := G) (K ∪ L)
    refine ⟨n,?_⟩
    filter_upwards [xc.continuousAt.eventually hK,yc.continuousAt.eventually hL] with w p q
    exact Nat.find_min' _ (hk.subset (Finset.union_subset_union p q))
  obtain ⟨R₀,hR,hRN⟩ := exists_invariant_ge (G := G) (fun z => Nat.find (hn z)) hinv hb
  have rc : Continuous r := (continuous_height hfin).comp xc
  have sc : Continuous s := (continuous_height hfin).comp yc
  let R (z : Z) := max (R₀ z) (max (r z) (s z))
  have Rc : Continuous R := R₀.continuous.max (rc.max sc)
  have rR (z : Z) : r z ≤ R z := (le_max_left _ _).trans (le_max_right _ _)
  have sR (z : Z) : s z ≤ R z := (le_max_right _ _).trans (le_max_right _ _)
  have r0 (z : Z) : 0 ≤ r z := height_nonneg hfin _
  have s0 (z : Z) : 0 ≤ s z := height_nonneg hfin _
  have rg (g : G) (z : Z) : r (g • z) = r z := by
    change height hfin (x (g • z)) = _
    rw [xg,height_smul]
  have sg (g : G) (z : Z) : s (g • z) = s z := by
    change height hfin (y (g • z)) = _
    rw [yg,height_smul]
  have Rg (g : G) (z : Z) : R (g • z) = R z := by
    change max (R₀ (g • z)) (max (r (g • z)) (s (g • z))) = _
    rw [hR,rg,sg]
  let θ (p : unitInterval × Z) : ℝ := clip (3 * p.1 - 1)
  let m (p : unitInterval × Z) : T →₀ ℝ := (1 - θ p) • μ p.2 + θ p • ν p.2
  let τ (p : unitInterval × Z) : ℝ :=
    r p.2 + clip (3 * p.1) * (R p.2 - r p.2) + clip (3 * p.1 - 2) * (s p.2 - R p.2)
  have uc : Continuous fun p : unitInterval × Z => (p.1 : ℝ) :=
    continuous_subtype_val.comp continuous_fst
  have θc : Continuous θ := continuous_clip.comp ((continuous_const.mul uc).sub continuous_const)
  have mapp (p : unitInterval × Z) (t : T) :
      m p t = (1 - θ p) * μ p.2 t + θ p * ν p.2 t := rfl
  have msup (p : unitInterval × Z) : (m p).support ⊆ (μ p.2).support ∪ (ν p.2).support :=
    Finsupp.support_add.trans (Finset.union_subset_union Finsupp.support_smul Finsupp.support_smul)
  have m0 (p : unitInterval × Z) (t : T) : 0 ≤ m p t := by
    rw [mapp]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr (clip_le_one _)) (proj_nonneg hfin _ _))
      (mul_nonneg (clip_nonneg _) (proj_nonneg hfin _ _))
  have m1 (p : unitInterval × Z) : ∑ t ∈ (m p).support, m p t = 1 := by
    have e (w : (ambient hfin).Space) (U : Finset T) (h : (proj hfin w).support ⊆ U) :
        ∑ t ∈ U, proj hfin w t = 1 :=
      (Finset.sum_subset h fun t _ ht => Finsupp.notMem_support_iff.mp ht).symm.trans
        (sum_proj hfin w)
    rw [Finset.sum_subset (msup p) fun t _ ht => Finsupp.notMem_support_iff.mp ht]
    simp only [mapp,Finset.sum_add_distrib,← Finset.mul_sum]
    rw [e (x p.2) _ Finset.subset_union_left,e (y p.2) _ Finset.subset_union_right]
    ring
  have key (p : unitInterval × Z) : 0 ≤ τ p ∧ Clique G ⌊τ p⌋₊ (m p).support := by
    have R0 : 0 ≤ R p.2 := (r0 _).trans (rR _)
    rcases le_total (p.1 : ℝ) (1/3) with h|h
    · have a : θ p = 0 := clip_of_nonpos (by linarith)
      have b : clip (3 * (p.1 : ℝ) - 2) = 0 := clip_of_nonpos (by linarith)
      have c : r p.2 ≤ τ p := by
        change _ ≤ r p.2 + _ * _ + _ * _
        rw [b,zero_mul,add_zero]
        exact le_add_of_nonneg_right (mul_nonneg (clip_nonneg _) (sub_nonneg.mpr (rR _)))
      have d : m p = μ p.2 := by
        change (1 - θ p) • μ p.2 + θ p • ν p.2 = _
        rw [a,sub_zero,one_smul,zero_smul,add_zero]
      exact ⟨(r0 _).trans c,d ▸ (clique_proj hfin (x p.2)).mono (Nat.floor_mono c)⟩
    rcases le_total (p.1 : ℝ) (2/3) with k|k
    · have a : clip (3 * (p.1 : ℝ)) = 1 := clip_of_one_le (by linarith)
      have b : clip (3 * (p.1 : ℝ) - 2) = 0 := clip_of_nonpos (by linarith)
      have c : τ p = R p.2 := by
        change r p.2 + _ * _ + _ * _ = _
        rw [a,b,one_mul,zero_mul,add_zero,add_sub_cancel]
      refine ⟨c ▸ R0,((Nat.find_spec (hn p.2)).subset (msup p)).mono ?_⟩
      rw [c]
      exact Nat.le_floor ((hRN _).trans (le_max_left _ _))
    · have a : θ p = 1 := clip_of_one_le (by linarith)
      have b : clip (3 * (p.1 : ℝ)) = 1 := clip_of_one_le (by linarith)
      have c : s p.2 ≤ τ p := by
        change _ ≤ r p.2 + _ * _ + _ * _
        rw [b,one_mul,add_sub_cancel]
        have l := clip_le_one (3 * (p.1 : ℝ) - 2)
        nlinarith [sR p.2]
      have d : m p = ν p.2 := by
        change (1 - θ p) • μ p.2 + θ p • ν p.2 = _
        rw [a,sub_self,zero_smul,one_smul,zero_add]
      exact ⟨(s0 _).trans c,d ▸ (clique_proj hfin (y p.2)).mono (Nat.floor_mono c)⟩
  have mc (t : T) : Continuous fun p => m p t := by
    have a : Continuous fun p : unitInterval × Z => μ p.2 t :=
      (continuous_proj hfin t).comp (xc.comp continuous_snd)
    have b : Continuous fun p : unitInterval × Z => ν p.2 t :=
      (continuous_proj hfin t).comp (yc.comp continuous_snd)
    exact ((continuous_const.sub θc).mul a).add (θc.mul b)
  have ms (p : unitInterval × Z) : ∃ K : Finset T, ∀ᶠ q in 𝓝 p, (m q).support ⊆ K := by
    obtain ⟨K,hK⟩ := exists_local_support_proj hfin (x p.2)
    obtain ⟨L,hL⟩ := exists_local_support_proj hfin (y p.2)
    refine ⟨K ∪ L,?_⟩
    have a : ∀ᶠ q : unitInterval × Z in 𝓝 p, (μ q.2).support ⊆ K :=
      (xc.comp continuous_snd).continuousAt.eventually hK
    have b : ∀ᶠ q : unitInterval × Z in 𝓝 p, (ν q.2).support ⊆ L :=
      (yc.comp continuous_snd).continuousAt.eventually hL
    filter_upwards [a,b] with q c d
    exact (msup q).trans (Finset.union_subset_union c d)
  have τc : Continuous τ := by
    have a : Continuous fun p : unitInterval × Z => r p.2 := rc.comp continuous_snd
    have b : Continuous fun p : unitInterval × Z => s p.2 := sc.comp continuous_snd
    have c : Continuous fun p : unitInterval × Z => R p.2 := Rc.comp continuous_snd
    exact (a.add ((continuous_clip.comp (continuous_const.mul uc)).mul (c.sub a))).add
      ((continuous_clip.comp ((continuous_const.mul uc).sub continuous_const)).mul (b.sub c))
  let H := path hfin m m0 m1 τ (fun p => (key p).1) τc mc ms (fun p => (key p).2)
  refine ⟨{ toContinuousMap := ⟨fun p => ULift.up (H p),continuous_uliftUp.comp H.continuous⟩
            map_zero_left := fun z => ?_
            map_one_left := fun z => ?_ },fun t g z => ?_⟩
  · refine congrArg ULift.up (point_eq hfin (x z) ?_ ?_ (m0 _) (m1 _) (key _).1 (key _).2)
    · have a : θ (0,z) = 0 := clip_of_nonpos (by norm_num)
      change (1 - θ (0,z)) • μ z + θ (0,z) • ν z = μ z
      rw [a,sub_zero,one_smul,zero_smul,add_zero]
    · change r z + clip (3 * ((0 : unitInterval) : ℝ)) * (R z - r z) +
        clip (3 * ((0 : unitInterval) : ℝ) - 2) * (s z - R z) = r z
      rw [clip_of_nonpos (by norm_num),clip_of_nonpos (by norm_num),zero_mul,zero_mul,add_zero,
        add_zero]
  · refine congrArg ULift.up (point_eq hfin (y z) ?_ ?_ (m0 _) (m1 _) (key _).1 (key _).2)
    · have a : θ (1,z) = 1 := clip_of_one_le (by norm_num)
      change (1 - θ (1,z)) • μ z + θ (1,z) • ν z = ν z
      rw [a,sub_self,zero_smul,one_smul,zero_add]
    · change r z + clip (3 * ((1 : unitInterval) : ℝ)) * (R z - r z) +
        clip (3 * ((1 : unitInterval) : ℝ) - 2) * (s z - R z) = s z
      rw [clip_of_one_le (by norm_num),clip_of_one_le (by norm_num),one_mul,one_mul]
      ring
  · have a (w : T) : m (t,g • z) w = m (t,z) (g⁻¹ • w) := by
      rw [mapp,mapp]
      change (1 - θ (t,z)) * proj hfin (x (g • z)) w + θ (t,z) * proj hfin (y (g • z)) w = _
      rw [xg,yg,proj_smul,proj_smul]
    have b : τ (t,g • z) = τ (t,z) := by
      change r (g • z) + _ * (R (g • z) - r (g • z)) + _ * (s (g • z) - R (g • z)) = _
      rw [rg,sg,Rg]
    exact congrArg ULift.up (point_smul hfin g a b (m0 _) (m1 _) (key _).1 (key _).2
      (m0 _) (m1 _) (key _).1 (key _).2)

end Model

end Rips

section Universal

open Analytic

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

theorem compactSpace_componentQuotient_of_isOpen (S : Subgroup G) (hS : IsOpen (S : Set G))
    (h : IsCompact (componentProjection G '' (S : Set G))) :
    CompactSpace (S ⧸ Subgroup.connectedComponentOfOne S) := by
  let U : OpenSubgroup (ComponentQuotient G) :=
    ⟨S.map (componentProjection G),QuotientGroup.isOpenMap_coe (N := identityComponent G) _ hS⟩
  have hle : identityComponent G ≤ S := fun g hg =>
    isPreconnected_connectedComponent.subset_isClopen
      ⟨(OpenSubgroup.isClosed ⟨S,hS⟩),hS⟩ ⟨1,mem_connectedComponent,S.one_mem⟩ hg
  have e : (liftOpenSubgroup G U).toSubgroup = S := by
    change (S.map (componentProjection G)).comap (componentProjection G) = S
    rw [Subgroup.comap_map_eq_self]
    rwa [QuotientGroup.ker_mk']
  have k : CompactSpace ((liftOpenSubgroup G U).toSubgroup ⧸
      Subgroup.connectedComponentOfOne (liftOpenSubgroup G U).toSubgroup) :=
    compactSpace_componentQuotient_lift G U h
  exact e ▸ k

theorem exists_isEGModel [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] :
    ∃ (V : Type) (_ : MulAction G V) (_ : TopologicalSpace V) (_ : DiscreteTopology V)
      (_ : Countable V) (_ : ContinuousSMul G V) (E : Ambient G V),
      Statement.IsEGModel.{u} G (ULift.{u} E.Space) ∧ ∀ v : V,
        IsOpen (MulAction.stabilizer G v : Set G) ∧
          CompactSpace (MulAction.stabilizer G v ⧸
            Subgroup.connectedComponentOfOne (MulAction.stabilizer G v)) := by
  obtain ⟨U,hU⟩ := exists_compactOpenSubgroup (ComponentQuotient G)
  let H : Subgroup G := (liftOpenSubgroup G U).toSubgroup
  have hH : IsOpen (H : Set G) := (liftOpenSubgroup G U).isOpen
  have : DiscreteTopology (G ⧸ H) := QuotientGroup.discreteTopology hH
  have : Countable (G ⧸ H) := countable_of_Lindelof_of_discrete
  have : Small.{0} (G ⧸ H) := by
    obtain ⟨f,hf⟩ := Countable.exists_injective_nat (G ⧸ H)
    exact small_of_injective hf
  let e := equivShrink.{0} (G ⧸ H)
  let T := Shrink.{0} (G ⧸ H)
  let : MulAction G T := e.symm.mulAction G
  let : TopologicalSpace T := ⊥
  have : DiscreteTopology T := ⟨rfl⟩
  have : Countable T := Countable.of_equiv _ e
  have : ContinuousSMul G T := ⟨continuous_prod_of_discrete_right.mpr fun t =>
    (continuous_of_discreteTopology (f := e)).comp
      (continuous_id.smul (continuous_const (y := e.symm t)))⟩
  have hopen {X : Type} [MulAction G X] [TopologicalSpace X] [DiscreteTopology X]
      [ContinuousSMul G X] (x : X) : IsOpen (MulAction.stabilizer G x : Set G) :=
    (isOpen_discrete {x}).preimage (continuous_id.smul continuous_const)
  have hstab (t : T) : IsCompact (componentProjection G '' (MulAction.stabilizer G t : Set G)) := by
    obtain ⟨g,hg⟩ := QuotientGroup.mk_surjective (e.symm t)
    let q := componentProjection G
    have hc : IsCompact ((fun y => q g * y * (q g)⁻¹) '' (U : Set (ComponentQuotient G))) :=
      hU.image ((continuous_const.mul continuous_id).mul continuous_const)
    have hcl : IsClosed (q '' (MulAction.stabilizer G t : Set G)) :=
      OpenSubgroup.isClosed ⟨(MulAction.stabilizer G t).map q,
        QuotientGroup.isOpenMap_coe (N := identityComponent G) _ (hopen t)⟩
    refine hc.of_isClosed_subset hcl ?_
    rintro _ ⟨k,hk,rfl⟩
    have k1 : e (k • e.symm t) = t := hk
    have k2 : k • e.symm t = e.symm t := e.injective (k1.trans (e.apply_symm_apply t).symm)
    rw [← hg] at k2
    have k3 : g⁻¹ * k * g ∈ H := by
      have := QuotientGroup.eq.mp k2.symm
      simpa only [mul_assoc,smul_eq_mul] using this
    refine ⟨q (g⁻¹ * k * g),k3,?_⟩
    change q g * q (g⁻¹ * k * g) * (q g)⁻¹ = q k
    rw [← map_inv,← map_mul,← map_mul]
    exact congrArg q (by group)
  have hfin (a b : T) : (MulAction.orbit (MulAction.stabilizer G a) b).Finite := by
    have := compactSpace_componentQuotient_of_isOpen _ (hopen a) (hstab a)
    exact KK.Orbit.finite_orbit_almostConnected (H := MulAction.stabilizer G a) b
  refine ⟨Rips.Vertex G T,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    Rips.ambient hfin,Rips.isEGModel hfin (e (QuotientGroup.mk 1)),fun v => ⟨hopen v,?_⟩⟩
  refine compactSpace_componentQuotient_of_isOpen _ (hopen v) ?_
  obtain ⟨t₁,ht₁⟩ := v.2.1
  have hc : IsCompact (⋃ t ∈ v.set,
      componentProjection G '' {g : G | g • t₁ = t}) := by
    refine v.set.isCompact_biUnion fun t _ => ?_
    by_cases h : ∃ g : G, g • t₁ = t
    · obtain ⟨g,hg⟩ := h
      have e' : {k : G | k • t₁ = t} = (g * ·) '' (MulAction.stabilizer G t₁ : Set G) := by
        ext k
        constructor
        · intro hk
          have hk' : k • t₁ = t := hk
          refine ⟨g⁻¹ * k,?_,mul_inv_cancel_left g k⟩
          change (g⁻¹ * k) • t₁ = t₁
          rw [mul_smul,hk',← hg,inv_smul_smul]
        · rintro ⟨l,hl,rfl⟩
          change (g * l) • t₁ = t
          rw [mul_smul,show l • t₁ = t₁ from hl,hg]
      rw [e',image_image]
      have k := (hstab t₁).image (continuous_const_mul (componentProjection G g))
      rw [image_image] at k
      simpa only [map_mul,id_eq] using k
    · have z : {g : G | g • t₁ = t} = ∅ := eq_empty_of_forall_notMem fun g hg => h ⟨g,hg⟩
      rw [z,image_empty]
      exact isCompact_empty
  have hcl : IsClosed (componentProjection G '' (MulAction.stabilizer G v : Set G)) :=
    OpenSubgroup.isClosed ⟨(MulAction.stabilizer G v).map (componentProjection G),
      QuotientGroup.isOpenMap_coe (N := identityComponent G) _ (hopen v)⟩
  refine hc.of_isClosed_subset hcl (image_subset_iff.mpr fun g hg => ?_)
  have hg' : v.set.image (g • ·) = v.set := congrArg Rips.Vertex.set (show g • v = v from hg)
  exact mem_iUnion₂.mpr ⟨g • t₁,hg' ▸ Finset.mem_image_of_mem _ ht₁,g,rfl,rfl⟩

end Universal

end Bost.Simplicial
