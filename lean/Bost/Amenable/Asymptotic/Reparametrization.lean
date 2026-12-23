module

public import Bost.Amenable.Asymptotic.QuasicentralUnit
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Topology.Algebra.Monoid

@[expose] public section

noncomputable section
open Set Filter Topology

namespace Bost.Asymptotic

local notation "T" => Set.Ici (1 : ℝ)

theorem isCompact_time_window (k : ℕ) : IsCompact {t : T | (t : ℝ) ≤ k} := by
  have h : {t : T | (t : ℝ) ≤ k} = Subtype.val ⁻¹' Icc (1 : ℝ) k := by
    ext t
    exact ⟨fun h => ⟨t.property, h⟩, fun h => h.2⟩
  rw [h]
  exact (isClosed_Ici.isClosedEmbedding_subtypeVal).isCompact_preimage isCompact_Icc

def HasContinuousBound (r : T → ℝ) : Prop := ∃ s : T → T, Continuous s ∧ ∀ t, r t ≤ s t

theorem HasContinuousBound.max {r r' : T → ℝ} (h : HasContinuousBound r)
    (h' : HasContinuousBound r') : HasContinuousBound fun t => Max.max (r t) (r' t) := by
  obtain ⟨s, hs, hr⟩ := h
  obtain ⟨s', hs', hr'⟩ := h'
  exact ⟨fun t => Max.max (s t) (s' t), hs.max hs', fun t => max_le_max (hr t) (hr' t)⟩

theorem hasContinuousBound_val : HasContinuousBound fun t : T => (t : ℝ) :=
  ⟨id, continuous_id, fun _ => le_rfl⟩

theorem hasContinuousBound_zero : HasContinuousBound fun _ : T => (0 : ℝ) :=
  ⟨id, continuous_id, fun t => zero_le_one.trans t.property⟩

theorem hasContinuousBound_floor (f : ℕ → ℝ) :
    HasContinuousBound fun t : T => f ⌊(t : ℝ)⌋₊ := by
  let g (n : ℕ) (t : T) : ℝ := |f n| * Max.max 0 (min 1 ((t : ℝ) - n + 1))
  have hg (n : ℕ) : Continuous (g n) :=
    continuous_const.mul (continuous_const.max (continuous_const.min
      ((continuous_subtype_val.sub continuous_const).add continuous_const)))
  have hg0 (n : ℕ) (t : T) : 0 ≤ g n t := mul_nonneg (abs_nonneg _) (le_max_left _ _)
  have hfin : LocallyFinite fun n => Function.support (g n) := by
    intro t₀
    refine ⟨{t : T | (t : ℝ) < t₀ + 1}, (isOpen_lt continuous_subtype_val
      continuous_const).mem_nhds (lt_add_one (t₀ : ℝ)), ?_⟩
    refine (finite_Iic (⌊(t₀ : ℝ)⌋₊ + 2)).subset ?_
    rintro n ⟨t, ht, htn⟩
    have h1 : 0 < (t : ℝ) - n + 1 := by
      by_contra h
      apply ht
      change |f n| * Max.max 0 (min 1 ((t : ℝ) - n + 1)) = 0
      rw [max_eq_left ((min_le_right _ _).trans (not_lt.mp h)), mul_zero]
    have h2 := Nat.lt_floor_add_one (t₀ : ℝ)
    have h3 : (n : ℝ) < (⌊(t₀ : ℝ)⌋₊ + 3 : ℕ) := by
      have h4 : (t : ℝ) < t₀ + 1 := htn
      push_cast
      linarith
    exact Nat.le_of_lt_succ (Nat.cast_lt.mp h3)
  have hsum : Continuous fun t => ∑ᶠ n, g n t := continuous_finsum hg hfin
  refine ⟨fun t => ⟨1 + ∑ᶠ n, g n t, le_add_of_nonneg_right (finsum_nonneg fun n => hg0 n t)⟩,
    (continuous_const.add hsum).subtype_mk _, fun t => ?_⟩
  change f ⌊(t : ℝ)⌋₊ ≤ 1 + ∑ᶠ n, g n t
  have h1 : g ⌊(t : ℝ)⌋₊ t = |f ⌊(t : ℝ)⌋₊| := by
    have h := Nat.floor_le (zero_le_one.trans t.property : (0 : ℝ) ≤ t)
    change _ * Max.max 0 (min 1 ((t : ℝ) - ⌊(t : ℝ)⌋₊ + 1)) = _
    rw [min_eq_left (by linarith), max_eq_right zero_le_one, mul_one]
  have h2 : g ⌊(t : ℝ)⌋₊ t ≤ ∑ᶠ n, g n t :=
    single_le_finsum _ (hfin.point_finite t) fun n => hg0 n t
  linarith [le_abs_self (f ⌊(t : ℝ)⌋₊)]

theorem exists_reparametrization (h : ℕ → T → T → ℝ)
    (H : ∀ (n k : ℕ), ∀ ε > (0 : ℝ), ∀ᶠ t' in atTop, ∀ t : T, (t : ℝ) ≤ k → h n t' t ≤ ε) :
    ∃ r₀ : T → ℝ, HasContinuousBound r₀ ∧ ∀ r : T → T, (∀ t, r₀ t ≤ r t) → ∀ n, ∀ ε > (0 : ℝ),
      ∀ᶠ t in atTop, h n (r t) t ≤ ε := by
  have hR (k : ℕ) : ∃ R : T, ∀ t' : T, (R : ℝ) ≤ t' → ∀ n ∈ Finset.range (k + 1),
      ∀ t : T, (t : ℝ) ≤ (k + 1 : ℕ) → h n t' t ≤ 1 / (k + 1) := by
    have h1 : ∀ᶠ t' in atTop, ∀ n ∈ Finset.range (k + 1), ∀ t : T, (t : ℝ) ≤ (k + 1 : ℕ) →
        h n t' t ≤ 1 / (k + 1) :=
      (Finset.range (k + 1)).eventually_all.mpr fun n _ =>
        H n (k + 1) _ (by positivity)
    obtain ⟨R, hR⟩ := eventually_atTop.mp h1
    exact ⟨R, fun t' ht' => hR t' ht'⟩
  choose R hR using hR
  refine ⟨fun t => R ⌊(t : ℝ)⌋₊, hasContinuousBound_floor fun k => R k, fun r hr n ε hε => ?_⟩
  obtain ⟨k₀, hk₀⟩ := exists_nat_one_div_lt hε
  let k₁ := max n k₀
  have hb : ∀ᶠ t : T in atTop, (k₁ : ℝ) + 1 ≤ t := by
    refine eventually_atTop.mpr ⟨⟨(k₁ : ℝ) + 1, ?_⟩, fun t ht => ht⟩
    exact le_add_of_nonneg_left (Nat.cast_nonneg _)
  filter_upwards [hb] with t ht
  have hk : k₁ ≤ ⌊(t : ℝ)⌋₊ := Nat.le_floor (by linarith)
  refine (hR ⌊(t : ℝ)⌋₊ (r t) (hr t) n (Finset.mem_range.mpr
    (Nat.lt_succ_of_le ((le_max_left n k₀).trans hk))) t ?_).trans ((le_of_lt ?_))
  · push_cast
    exact (Nat.lt_floor_add_one _).le
  · refine lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) ?_) hk₀
    exact add_le_add (Nat.cast_le.mpr ((le_max_right n k₀).trans hk)) le_rfl

variable {G J D : Type*} [Group G] [TopologicalSpace G] [NonUnitalCStarAlgebra J]
  [NonUnitalNormedRing D] [NormedSpace ℂ D] [StarRing D] {α : IsometricAction ℂ G J}
  {ι : J →⋆ₙₐ[ℂ] D} {S : Set D}

def QuasicentralUnit.reparam (u : QuasicentralUnit α ι S) (r : T → T) (hr : Continuous r)
    (h : Tendsto r atTop atTop) : QuasicentralUnit α ι S where
  unit t := u.unit (r t)
  continuous_unit := u.continuous_unit.comp hr
  positive t := u.positive (r t)
  norm_le_one t := u.norm_le_one (r t)
  approximate x := (u.approximate x).comp h
  central x hx := (u.central x hx).comp h
  invariant K hK := fun V hV => h.eventually (u.invariant K hK V hV)

end Bost.Asymptotic
