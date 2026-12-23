module

public import Bost.LieQuotient.Gleason.Trotter

@[expose] public section

open Set Filter Topology

namespace Bost.LieQuotient.Gleason

namespace OneParam

variable {G : Type*} [Group G] [TopologicalSpace G]

theorem tendsto_add [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    (N : GleasonNorm G) (X Y : OneParam G) : ∀ᶠ t in 𝓝 (0 : ℝ),
    Tendsto (fun n : ℕ => (X (t / n) * Y (t / n)) ^ n) atTop (𝓝 ((X + Y) t)) :=
  add_spec (exists_tendsto_trotter N X Y)

theorem natCast_mul_div {n : ℕ} (hn : 1 ≤ n) (t : ℝ) : (n : ℝ) * (t / n) = t := by
  have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp

theorem tendsto_div_nat (X : OneParam G) (t : ℝ) :
    Tendsto (fun n : ℕ => X (t / n)) atTop (𝓝 1) := by
  have h := (X.continuous.tendsto 0).comp (tendsto_const_div_atTop_nhds_zero_nat t)
  rwa [X.map_zero] at h

theorem zero_add' [T2Space G] (X : OneParam G) : 0 + X = X := by
  apply add_eq_of_tendsto
  refine Eventually.of_forall fun t => tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [zero_apply, one_mul, ← X.map_natCast_mul, natCast_mul_div hn]

theorem add_zero' [T2Space G] (X : OneParam G) : X + 0 = X := by
  apply add_eq_of_tendsto
  refine Eventually.of_forall fun t => tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [zero_apply, mul_one, ← X.map_natCast_mul, natCast_mul_div hn]

theorem neg_add_cancel' [T2Space G] (X : OneParam G) : -X + X = 0 := by
  apply add_eq_of_tendsto
  refine Eventually.of_forall fun t => tendsto_const_nhds.congr' (Eventually.of_forall fun n => ?_)
  simp only [zero_apply, neg_apply]
  rw [← X.map_add, neg_add_cancel, X.map_zero, one_pow]

omit [TopologicalSpace G] in
theorem pow_mul_comm_eq (x y : G) (n : ℕ) : (y * x) ^ n = x⁻¹ * (x * y) ^ n * x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, pow_succ]
    simp only [mul_assoc]

theorem add_comm' [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    (N : GleasonNorm G) (X Y : OneParam G) : X + Y = Y + X := by
  symm
  apply add_eq_of_tendsto
  filter_upwards [tendsto_add N X Y] with t ht
  have hx := X.tendsto_div_nat t
  have h := (hx.inv.mul ht).mul hx
  rw [inv_one, one_mul, mul_one] at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  exact (pow_mul_comm_eq _ _ n).symm

theorem smul_add' [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    (N : GleasonNorm G) (c : ℝ) (X Y : OneParam G) :
    c • (X + Y) = c • X + c • Y := by
  symm
  apply add_eq_of_tendsto
  have hc : Tendsto (fun t : ℝ => c * t) (𝓝 0) (𝓝 0) := by
    have := ((continuous_const_mul c).tendsto (0 : ℝ))
    rwa [mul_zero] at this
  filter_upwards [hc.eventually (tendsto_add N X Y)] with t ht
  simp only [smul_apply]
  refine ht.congr' (Eventually.of_forall fun n => ?_)
  rw [mul_div_assoc]

theorem add_smul' [T2Space G] (a b : ℝ) (X : OneParam G) : (a + b) • X = a • X + b • X := by
  symm
  apply add_eq_of_tendsto
  refine Eventually.of_forall fun t => tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [smul_apply, smul_apply, smul_apply, ← X.map_add, ← X.map_natCast_mul]
  congr 1
  rw [← add_mul, mul_left_comm, natCast_mul_div hn]

theorem one_smul' (X : OneParam G) : (1 : ℝ) • X = X := by
  ext t
  simp

theorem mul_smul' (a b : ℝ) (X : OneParam G) : (a * b) • X = a • b • X := by
  ext t
  simp only [smul_apply]
  congr 1
  ring

theorem zero_smul' (X : OneParam G) : (0 : ℝ) • X = 0 := by
  ext t
  simp [X.map_zero]

theorem smul_zero' (c : ℝ) : c • (0 : OneParam G) = 0 := by
  ext t
  simp

theorem add_apply_mem [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    (N : GleasonNorm G) {U : Subgroup G} (hU : IsClosed (U : Set G))
    {X Y : OneParam G} (hX : ∀ t, X t ∈ U) (hY : ∀ t, Y t ∈ U) (t : ℝ) : (X + Y) t ∈ U := by
  have h0 : ∀ᶠ s in 𝓝 (0 : ℝ), (X + Y) s ∈ U := by
    filter_upwards [tendsto_add N X Y] with s hs
    exact hU.mem_of_tendsto hs
      (Eventually.of_forall fun n => pow_mem (mul_mem (hX _) (hY _)) n)
  obtain ⟨n, hn, hn1⟩ :=
    (((tendsto_const_div_atTop_nhds_zero_nat t).eventually h0).and (eventually_ge_atTop 1)).exists
  rw [← natCast_mul_div hn1 t, map_natCast_mul]
  exact pow_mem hn n

@[instance_reducible] noncomputable def addCommGroup [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    (N : GleasonNorm G) : AddCommGroup (OneParam G) where
  add_assoc := add_assoc' N
  zero_add := zero_add'
  add_zero := add_zero'
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel := neg_add_cancel'
  add_comm := add_comm' N

@[instance_reducible] noncomputable def module [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    (N : GleasonNorm G) :
    letI := addCommGroup N; Module ℝ (OneParam G) :=
  letI := addCommGroup N
  { smul := (· • ·)
    one_smul := one_smul'
    mul_smul := mul_smul'
    smul_zero := smul_zero'
    smul_add := smul_add' N
    add_smul := add_smul'
    zero_smul := zero_smul' }

end OneParam

end Bost.LieQuotient.Gleason
