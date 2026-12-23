module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.MetricSpace.Cauchy
public import Mathlib.Topology.MetricSpace.IsometricSMul
public import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section
open Set Filter Topology

namespace Bost.Analytic

def HasNonpositiveMidpoints (X : Type*) [MetricSpace X] : Prop :=
  ∀ x y : X, ∃ m : X, ∀ z : X,
    dist m z ^ 2 + dist x y ^ 2 / 4 ≤ (dist x z ^ 2 + dist y z ^ 2) / 2

variable {X : Type*} [MetricSpace X]

def squaredCircumradius (S : Set X) (x : X) : ℝ := sSup ((fun y => dist x y ^ 2) '' S)

private theorem bddAbove_squaredDistance (S : Set X) (hS : Bornology.IsBounded S) (x : X) :
    BddAbove ((fun y => dist x y ^ 2) '' S) := by
  obtain ⟨C, hC⟩ := hS.subset_closedBall x
  refine ⟨(max C 0) ^ 2, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  have hd : dist x y ≤ C := by
    rw [dist_comm x y]
    exact Metric.mem_closedBall.mp (hC hy)
  exact pow_le_pow_left₀ dist_nonneg (hd.trans (le_max_left _ _)) _

private theorem sq_dist_le_squaredCircumradius (S : Set X) (hS : Bornology.IsBounded S)
    (x : X) {y : X} (hy : y ∈ S) : dist x y ^ 2 ≤ squaredCircumradius S x :=
  le_csSup (bddAbove_squaredDistance S hS x) ⟨y, hy, rfl⟩

private theorem squaredCircumradius_le {S : Set X} (hS : S.Nonempty) {x : X} {C : ℝ}
    (h : ∀ y ∈ S, dist x y ^ 2 ≤ C) : squaredCircumradius S x ≤ C :=
  csSup_le (hS.image _) (by rintro _ ⟨y, hy, rfl⟩; exact h y hy)

private theorem midpoint_squaredCircumradius {S : Set X} (hS : Bornology.IsBounded S)
    (hne : S.Nonempty) (hM : HasNonpositiveMidpoints X) (x y : X) :
    ∃ m : X, squaredCircumradius S m + dist x y ^ 2 / 4 ≤
      (squaredCircumradius S x + squaredCircumradius S y) / 2 := by
  obtain ⟨m, hm⟩ := hM x y
  refine ⟨m, ?_⟩
  have h := squaredCircumradius_le (x := m)
    (C := (squaredCircumradius S x + squaredCircumradius S y) / 2 - dist x y ^ 2 / 4) hne
    (fun z hz => by
      linarith [hm z, sq_dist_le_squaredCircumradius S hS x hz, sq_dist_le_squaredCircumradius S hS y hz])
  linarith

theorem existsUnique_circumcenter [CompleteSpace X] (hM : HasNonpositiveMidpoints X)
    {S : Set X} (hS : Bornology.IsBounded S) (hne : S.Nonempty) :
    ∃! x : X, ∀ y : X, squaredCircumradius S x ≤ squaredCircumradius S y := by
  classical
  let : Nonempty X := hne.to_subtype.map Subtype.val
  let r := squaredCircumradius S
  let R := sInf (range r)
  have hRbdd : BddBelow (range r) := by
    obtain ⟨z, hz⟩ := hne
    refine ⟨0, ?_⟩
    rintro _ ⟨y, rfl⟩
    exact (sq_nonneg _).trans (sq_dist_le_squaredCircumradius S hS y hz)
  have hR (x : X) : R ≤ r x := csInf_le hRbdd ⟨x, rfl⟩
  let b (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hb : Tendsto b atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have he (n : ℕ) : ∃ x : X, r x < R + b n := by
    have hp : R < R + b n := lt_add_of_pos_right R (by dsimp [b]; positivity)
    obtain ⟨_, ⟨x, rfl⟩, hx⟩ := exists_lt_of_csInf_lt (Set.range_nonempty r) hp
    exact ⟨x, hx⟩
  choose u hu using he
  have hU : CauchySeq u := Metric.cauchySeq_iff.mpr fun ε hε => by
    have hε₄ : 0 < ε ^ 2 / 4 := by positivity
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hb.eventually (gt_mem_nhds hε₄))
    refine ⟨N, fun m hm n hn => ?_⟩
    obtain ⟨p, hp⟩ := midpoint_squaredCircumradius hS hne hM (u m) (u n)
    have hd : dist (u m) (u n) ^ 2 < ε ^ 2 := by
      change r p + _ ≤ (r (u m) + r (u n)) / 2 at hp
      linarith [hR p, hu m, hu n, hN m hm, hN n hn]
    exact lt_of_not_ge fun h => (not_lt_of_ge (pow_le_pow_left₀ hε.le h 2)) hd
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hU
  have hxR : r x ≤ R := squaredCircumradius_le hne fun z hz => by
    have hd : Tendsto (fun n => dist (u n) z ^ 2) atTop (𝓝 (dist x z ^ 2)) :=
      (hx.dist tendsto_const_nhds).pow 2
    have hB : Tendsto (fun n => R + b n) atTop (𝓝 R) := by
      simpa only [add_zero] using tendsto_const_nhds.add hb
    exact le_of_tendsto_of_tendsto' hd hB fun n =>
      (sq_dist_le_squaredCircumradius S hS (u n) hz).trans (hu n).le
  refine ⟨x, fun y => hxR.trans (hR y), fun y hy => ?_⟩
  obtain ⟨p, hp⟩ := midpoint_squaredCircumradius hS hne hM y x
  have hd : dist y x ^ 2 ≤ 0 := by
    change r p + _ ≤ (r y + r x) / 2 at hp
    have hyR : r y ≤ R := (hy x).trans hxR
    linarith [hR p]
  apply dist_eq_zero.mp
  nlinarith [sq_nonneg (dist y x)]

section Action

variable {G : Type*} [Group G] [MulAction G X] [IsIsometricSMul G X]
  [CompleteSpace X]

theorem exists_fixedPoint_of_boundedOrbit (hM : HasNonpositiveMidpoints X) (K : Subgroup G) (o : X)
    (hK : Bornology.IsBounded (range (fun k : K => (k : G) • o))) :
    ∃ x : X, ∀ k ∈ K, k • x = x := by
  let S := range (fun k : K => (k : G) • o)
  let r := squaredCircumradius S
  have hne : S.Nonempty := range_nonempty _
  obtain ⟨x, hx, huniq⟩ := existsUnique_circumcenter hM hK hne
  have hr (k : G) (hk : k ∈ K) (a : X) : r (k • a) ≤ r a := by
    apply squaredCircumradius_le hne
    rintro _ ⟨l, rfl⟩
    let z : K := ⟨k⁻¹ * l, K.mul_mem (K.inv_mem hk) l.property⟩
    have hzl : k • ((z : G) • o) = (l : G) • o := by
      rw [← mul_smul]
      change (k * (k⁻¹ * l)) • o = (l : G) • o
      rw [mul_inv_cancel_left]
    change dist (k • a) ((l : G) • o) ^ 2 ≤ r a
    rw [← hzl, (isometry_smul X k).dist_eq]
    exact sq_dist_le_squaredCircumradius S hK a ⟨z, rfl⟩
  exact ⟨x, fun k hk => huniq (k • x) fun y => (hr k hk x).trans (hx y)⟩

variable [TopologicalSpace G]

theorem exists_fixedPoint_of_compactSubgroup_of_continuousOrbit (hM : HasNonpositiveMidpoints X)
    (K : Subgroup G) (hK : IsCompact (K : Set G)) (o : X)
    (ho : Continuous (fun g : G => g • o)) :
    ∃ x : X, ∀ k ∈ K, k • x = x := by
  have h : range (fun k : K => (k : G) • o) = (fun g : G => g • o) '' (K : Set G) := by
    ext x
    exact ⟨fun ⟨k, he⟩ => ⟨k, k.property, he⟩, fun ⟨k, hk, he⟩ => ⟨⟨k, hk⟩, he⟩⟩
  apply exists_fixedPoint_of_boundedOrbit hM K o
  rw [h]
  exact (hK.image ho).isBounded

theorem exists_fixedPoint_of_compactSubgroup [ContinuousSMul G X] (hM : HasNonpositiveMidpoints X)
    (K : Subgroup G) (hK : IsCompact (K : Set G)) (o : X) :
    ∃ x : X, ∀ k ∈ K, k • x = x :=
  exists_fixedPoint_of_compactSubgroup_of_continuousOrbit hM K hK o (continuous_id.smul continuous_const)

end Action

end Bost.Analytic
