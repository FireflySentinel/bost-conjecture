module

public import Bost.LieQuotient.Gleason.Norm
public import Mathlib.Topology.CompactOpen
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

open Set Filter Topology

namespace Bost.LieQuotient.Gleason

structure OneParam (G : Type*) [Group G] [TopologicalSpace G] where
  toContinuousMap : C(ℝ, G)
  map_add' : ∀ s t, toContinuousMap (s + t) = toContinuousMap s * toContinuousMap t

namespace OneParam

variable {G : Type*} [Group G] [TopologicalSpace G]

instance : FunLike (OneParam G) ℝ G where
  coe X := X.toContinuousMap
  coe_injective X Y h := by
    obtain ⟨X, hX⟩ := X
    obtain ⟨Y, hY⟩ := Y
    congr
    exact DFunLike.coe_injective h

@[ext] theorem ext {X Y : OneParam G} (h : ∀ t, X t = Y t) : X = Y := DFunLike.ext _ _ h

theorem toContinuousMap_injective :
    Function.Injective (toContinuousMap : OneParam G → C(ℝ, G)) := by
  intro X Y h
  ext t
  exact DFunLike.congr_fun h t

theorem map_add (X : OneParam G) (s t : ℝ) : X (s + t) = X s * X t := X.map_add' s t

theorem continuous (X : OneParam G) : Continuous X := X.toContinuousMap.continuous

theorem map_zero (X : OneParam G) : X 0 = 1 := by
  have h := X.map_add 0 0
  rw [add_zero] at h
  exact mul_eq_left.mp h.symm

theorem map_neg (X : OneParam G) (t : ℝ) : X (-t) = (X t)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← X.map_add, neg_add_cancel, X.map_zero]

theorem map_natCast_mul (X : OneParam G) (n : ℕ) (t : ℝ) : X (n * t) = X t ^ n := by
  induction n with
  | zero => simp [X.map_zero]
  | succ n ih => rw [Nat.cast_succ, add_mul, one_mul, X.map_add, ih, pow_succ]

theorem eq_of_eventuallyEq {X Y : OneParam G} (h : ∀ᶠ t in 𝓝 (0 : ℝ), X t = Y t) : X = Y := by
  obtain ⟨δ, hδ, hXY⟩ := Metric.eventually_nhds_iff.mp h
  ext t
  obtain ⟨n, hn⟩ := exists_nat_gt (|t| / δ)
  have hn0 : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) hn
  have ht : t = n * (t / n) := by field_simp
  have hsmall : dist (t / n) 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_div, Nat.abs_cast, div_lt_iff₀ hn0]
    rwa [div_lt_iff₀ hδ, mul_comm] at hn
  rw [ht, X.map_natCast_mul, Y.map_natCast_mul, hXY hsmall]

instance : TopologicalSpace (OneParam G) := TopologicalSpace.induced toContinuousMap inferInstance

theorem isEmbedding_toContinuousMap :
    Topology.IsEmbedding (toContinuousMap : OneParam G → C(ℝ, G)) :=
  ⟨⟨rfl⟩, toContinuousMap_injective⟩

instance [T2Space G] : T2Space (OneParam G) := isEmbedding_toContinuousMap.t2Space

instance : Zero (OneParam G) := ⟨⟨ContinuousMap.const ℝ 1, by intro s t; simp⟩⟩

instance : Neg (OneParam G) :=
  ⟨fun X => ⟨X.toContinuousMap.comp ⟨fun t => -t, continuous_neg⟩, by
    intro s t
    simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, neg_add]
    exact X.map_add' _ _⟩⟩

instance : SMul ℝ (OneParam G) :=
  ⟨fun c X => ⟨X.toContinuousMap.comp ⟨fun t => c * t, continuous_const.mul continuous_id⟩, by
    intro s t
    simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, mul_add]
    exact X.map_add' _ _⟩⟩

@[simp] theorem zero_apply (t : ℝ) : (0 : OneParam G) t = 1 := rfl

@[simp] theorem neg_apply (X : OneParam G) (t : ℝ) : (-X) t = X (-t) := rfl

@[simp] theorem smul_apply (c : ℝ) (X : OneParam G) (t : ℝ) : (c • X) t = X (c * t) := rfl

open Classical in
noncomputable instance : Add (OneParam G) where
  add X Y := if h : ∃ Z : OneParam G, ∀ᶠ t in 𝓝 (0 : ℝ),
      Tendsto (fun n : ℕ => (X (t / n) * Y (t / n)) ^ n) atTop (𝓝 (Z t)) then h.choose else X

theorem add_spec {X Y : OneParam G} (h : ∃ Z : OneParam G, ∀ᶠ t in 𝓝 (0 : ℝ),
    Tendsto (fun n : ℕ => (X (t / n) * Y (t / n)) ^ n) atTop (𝓝 (Z t))) :
    ∀ᶠ t in 𝓝 (0 : ℝ),
      Tendsto (fun n : ℕ => (X (t / n) * Y (t / n)) ^ n) atTop (𝓝 ((X + Y) t)) := by
  have hXY : X + Y = h.choose := by
    classical
    exact dite_eq_left h
  rw [hXY]
  exact h.choose_spec

theorem add_eq_of_tendsto [T2Space G] {X Y Z : OneParam G} (h : ∀ᶠ t in 𝓝 (0 : ℝ),
    Tendsto (fun n : ℕ => (X (t / n) * Y (t / n)) ^ n) atTop (𝓝 (Z t))) : X + Y = Z := by
  apply eq_of_eventuallyEq
  filter_upwards [h, add_spec ⟨Z, h⟩] with t h1 h2
  exact tendsto_nhds_unique h2 h1

end OneParam

namespace WeakGleasonNorm

variable {G : Type*} [Group G] [TopologicalSpace G] (N : WeakGleasonNorm G)

noncomputable def supN (X : OneParam G) : ℝ := sSup ((fun t => N.nrm (X t)) '' Icc (-1) 1)

theorem supN_le {X : OneParam G} {r : ℝ} (h : ∀ t ∈ Icc (-1 : ℝ) 1, N.nrm (X t) ≤ r) :
    N.supN X ≤ r := by
  apply csSup_le
  · exact ⟨_, ⟨0, by norm_num, rfl⟩⟩
  · rintro _ ⟨t, ht, rfl⟩
    exact h t ht

end WeakGleasonNorm

end Bost.LieQuotient.Gleason
