module

public import Bost.TopSide.Model
public import Bost.TopSide.CutoffExistence

@[expose] public section

noncomputable section
open scoped ZeroAtInfty Pointwise
open Filter Set Topology MeasureTheory MeasureTheory.Measure

namespace Bost.TopSide

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G]
  [MeasurableSpace G] [BorelSpace G]
  {Z : Type*} [TopologicalSpace Z] [T2Space Z] [MulAction G Z] [ProperSMul G Z]

section Weighted

variable (μ : Measure G) [IsHaarMeasure μ]

def weightedOrbit (k : C₀(G, ℝ)) (f : C(Z, ℝ)) (z : Z) : ℝ := ∫ g, k g * f (g⁻¹ • z) ∂μ

variable {μ}

omit [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space Z] in
theorem integrable_weighted (k : C₀(G, ℝ)) {f : C(Z, ℝ)} (hf : HasCompactSupport f) (z : Z) :
    Integrable (fun g => k g * f (g⁻¹ • z)) μ :=
  (k.continuous.mul (f.continuous.comp (continuous_inv.smul continuous_const))).integrable_of_hasCompactSupport
    (hasCompactSupport_orbit hf z).mul_left

omit [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space Z] in
theorem weightedOrbit_add (k k' : C₀(G, ℝ)) {f : C(Z, ℝ)} (hf : HasCompactSupport f) (z : Z) :
    weightedOrbit μ (k + k') f z = weightedOrbit μ k f z + weightedOrbit μ k' f z := by
  rw [weightedOrbit, weightedOrbit, weightedOrbit,
    ← integral_add (integrable_weighted k hf z) (integrable_weighted k' hf z)]
  congr 1
  ext g
  simp [add_mul]

omit [IsTopologicalGroup G] [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G] [BorelSpace G] [T2Space Z] [ProperSMul G Z] [μ.IsHaarMeasure] in
theorem weightedOrbit_smul_left (c : ℝ) (k : C₀(G, ℝ)) (f : C(Z, ℝ)) (z : Z) :
    weightedOrbit μ (c • k) f z = c * weightedOrbit μ k f z := by
  rw [weightedOrbit, weightedOrbit, ← integral_const_mul]
  congr 1
  ext g
  simp [mul_assoc]

omit [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space Z] in
theorem norm_weightedOrbit_le (k : C₀(G, ℝ)) {f : C(Z, ℝ)} (hf : HasCompactSupport f)
    (hf0 : ∀ z, 0 ≤ f z) (z : Z) : ‖weightedOrbit μ k f z‖ ≤ ‖k‖ * orbitMass μ f z := by
  rw [orbitMass, ← integral_const_mul]
  refine norm_integral_le_of_norm_le ((integrable_orbit μ hf z).const_mul _) (ae_of_all _ fun g => ?_)
  rw [norm_mul, Real.norm_eq_abs (f _), abs_of_nonneg (hf0 _)]
  exact mul_le_mul_of_nonneg_right (k.toBCF.norm_coe_le_norm g) (hf0 _)

omit [IsTopologicalGroup G] [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G] [BorelSpace G] [T2Space Z] [ProperSMul G Z] [μ.IsHaarMeasure] in
theorem weightedOrbit_nonneg {k : C₀(G, ℝ)} (hk : ∀ g, 0 ≤ k g) {f : C(Z, ℝ)}
    (hf0 : ∀ z, 0 ≤ f z) (z : Z) : 0 ≤ weightedOrbit μ k f z :=
  integral_nonneg fun g => mul_nonneg (hk g) (hf0 _)

omit [T2Space G] [LocallyCompactSpace G] in
omit [SecondCountableTopology G] [T2Space Z] [ProperSMul G Z] in
theorem weightedOrbit_smul (k : C₀(G, ℝ)) (f : C(Z, ℝ)) (h : G) (z : Z) :
    weightedOrbit μ k f (h • z) = weightedOrbit μ (translate h k) f z := by
  rw [weightedOrbit, ← integral_mul_left_eq_self (fun g => k g * f (g⁻¹ • h • z)) h]
  simp only [weightedOrbit, translate_apply, smul_smul, mul_inv_rev, mul_assoc, inv_mul_cancel,
    mul_one]

omit [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space Z] in
theorem continuous_weightedOrbit [LocallyCompactSpace Z] [FirstCountableTopology Z]
    (k : C₀(G, ℝ)) {f : C(Z, ℝ)} (hf : HasCompactSupport f) :
    Continuous (weightedOrbit μ k f) := by
  apply continuous_iff_continuousAt.mpr
  intro y
  obtain ⟨K, hK, hyK⟩ := exists_compact_mem_nhds y
  let D := {g : G | (g • tsupport f ∩ K).Nonempty}
  have hD : IsCompact D := ProperSMul.isCompact_setOfPred_inter_nonempty hf hK
  obtain ⟨C, hC⟩ := hf.exists_bound_of_continuous f.continuous
  apply continuousAt_of_dominated (bound := D.indicator fun _ => ‖k‖ * max 0 C)
  · exact Eventually.of_forall fun z =>
      (k.continuous.mul (f.continuous.comp (continuous_inv.smul continuous_const))).aestronglyMeasurable
  · filter_upwards [hyK] with z hz
    apply ae_of_all
    intro g
    by_cases hg : g ∈ D
    · rw [Set.indicator_of_mem hg, norm_mul]
      exact mul_le_mul (k.toBCF.norm_coe_le_norm g) ((hC _).trans (le_max_right _ _))
        (norm_nonneg _) (norm_nonneg _)
    · rw [Set.indicator_of_notMem hg]
      have hz0 : g⁻¹ • z ∉ tsupport f := by
        intro h
        exact hg ⟨z, ⟨g⁻¹ • z, h, smul_inv_smul g z⟩, hz⟩
      rw [image_eq_zero_of_notMem_tsupport hz0, mul_zero, norm_zero]
  · exact (integrableOn_const (C := ‖k‖ * max 0 C) (hD.measure_lt_top (μ := μ)).ne).integrable_indicator
      hD.isClosed.measurableSet
  · exact ae_of_all _ fun g =>
      (continuous_const.mul (f.continuous.comp (continuous_const_smul g⁻¹))).continuousAt

omit [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space Z] in
theorem exists_orbitMass_bound [LocallyCompactSpace Z] [FirstCountableTopology Z] {f : C(Z, ℝ)}
    (hf : HasCompactSupport f) : ∃ B : ℝ, 0 ≤ B ∧ ∀ z, orbitMass μ f z ≤ B := by
  obtain ⟨C, hC⟩ := hf.isCompact.exists_bound_of_continuousOn (continuous_orbitMass μ hf).continuousOn
  refine ⟨max C 0, le_max_right _ _, fun z => ?_⟩
  by_cases h : ∃ g : G, g⁻¹ • z ∈ tsupport f
  · obtain ⟨g, hg⟩ := h
    rw [← orbitMass_smul μ f g⁻¹ z]
    have := hC _ hg
    rw [Real.norm_eq_abs] at this
    linarith [le_abs_self (orbitMass μ f (g⁻¹ • z)), le_max_left C 0]
  · push Not at h
    have : orbitMass μ f z = 0 := by
      rw [orbitMass]
      simp [image_eq_zero_of_notMem_tsupport (h _)]
    rw [this]
    exact le_max_right _ _

end Weighted

omit [IsTopologicalGroup G] [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] [T2Space Z] in
theorem isCompact_orbitSet {S : Set Z} (hS : IsCompact S) (z : Z) :
    IsCompact {g : G | g⁻¹ • z ∈ S} := by
  convert ProperSMul.isCompact_setOfPred_inter_nonempty (G := G) hS (isCompact_singleton (x := z))
    using 1
  ext g
  simp [Set.inter_singleton_nonempty, Set.mem_smul_set_iff_inv_smul_mem]

theorem exists_positive_family [LocallyCompactSpace Z] [SecondCountableTopology Z] [Nonempty Z] :
    ∃ φ : ℕ → C(Z, ℝ), (∀ n, HasCompactSupport (φ n)) ∧ (∀ n z, 0 ≤ φ n z) ∧
      ∀ z, ∃ n, φ n z ≠ 0 := by
  choose f hfc hf0 hfx using fun x : Z => exists_continuous_nonneg_pos x
  obtain ⟨s, hs, hcover⟩ := countable_cover_nhds (U := fun x => {y | f x y ≠ 0})
    (fun x => (isOpen_ne_fun (f x).continuous continuous_const).mem_nhds (hfx x))
  have hne : s.Nonempty := by
    obtain ⟨z⟩ := ‹Nonempty Z›
    have : z ∈ ⋃ x ∈ s, {y | f x y ≠ 0} := by
      rw [hcover]
      exact mem_univ z
    obtain ⟨x, hx, -⟩ := mem_iUnion₂.mp this
    exact ⟨x, hx⟩
  obtain ⟨u, rfl⟩ := hs.exists_eq_range hne
  refine ⟨fun n => f (u n), fun n => hfc _, fun n z => hf0 _ z, fun z => ?_⟩
  have : z ∈ ⋃ x ∈ range u, {y | f x y ≠ 0} := by
    rw [hcover]
    exact mem_univ z
  obtain ⟨x, ⟨n, rfl⟩, hz⟩ := mem_iUnion₂.mp this
  exact ⟨n, hz⟩

structure OrbitFamily (μ : Measure G) [IsHaarMeasure μ] (Z : Type*) [TopologicalSpace Z]
    [T2Space Z] [MulAction G Z] [ProperSMul G Z] where
  bump : ℕ → C(Z, ℝ)
  compactSupport : ∀ n, HasCompactSupport (bump n)
  nonneg : ∀ n z, 0 ≤ bump n z
  cover : ∀ z, ∃ n, bump n z ≠ 0
  bound : ℕ → ℝ
  bound_nonneg : ∀ n, 0 ≤ bound n
  orbitMass_le : ∀ n z, orbitMass μ (bump n) z ≤ bound n

namespace OrbitFamily

variable {μ : Measure G} [IsHaarMeasure μ] (F : OrbitFamily μ Z)

def weight (n : ℕ) : ℝ := (1 / 2) ^ n / (1 + F.bound n)

omit [IsTopologicalGroup G] [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G] [BorelSpace G] in
theorem weight_pos (n : ℕ) : 0 < F.weight n := by
  have := F.bound_nonneg n
  unfold weight
  positivity

omit [IsTopologicalGroup G] [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G] [BorelSpace G] in
theorem weight_mul_le (n : ℕ) {x : ℝ} (hx : x ≤ F.bound n) : F.weight n * x ≤ (1 / 2) ^ n := by
  have hB := F.bound_nonneg n
  rw [weight, div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

omit [IsTopologicalGroup G] [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G] [BorelSpace G] in
theorem orbitMass_nonneg (n : ℕ) (z : Z) : 0 ≤ orbitMass μ (F.bump n) z :=
  integral_nonneg fun _ => F.nonneg n _

def mass (z : Z) : ℝ := ∑' n, F.weight n * orbitMass μ (F.bump n) z

def value (k : C₀(G, ℝ)) (z : Z) : ℝ := ∑' n, F.weight n * weightedOrbit μ k (F.bump n) z

theorem summable_geometric_half : Summable fun n : ℕ => ((1 : ℝ) / 2) ^ n :=
  summable_geometric_of_lt_one (by norm_num) (by norm_num)

omit [IsTopologicalGroup G] [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G]
    [BorelSpace G] in
theorem mass_term_nonneg (n : ℕ) (z : Z) : 0 ≤ F.weight n * orbitMass μ (F.bump n) z :=
  mul_nonneg (F.weight_pos n).le (F.orbitMass_nonneg n z)

omit [IsTopologicalGroup G] [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G]
    [BorelSpace G] in
theorem mass_term_le (n : ℕ) (z : Z) : F.weight n * orbitMass μ (F.bump n) z ≤ (1 / 2) ^ n :=
  F.weight_mul_le n (F.orbitMass_le n z)

omit [IsTopologicalGroup G] [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G]
    [BorelSpace G] in
theorem summable_mass (z : Z) : Summable fun n => F.weight n * orbitMass μ (F.bump n) z :=
  Summable.of_nonneg_of_le (F.mass_term_nonneg · z) (F.mass_term_le · z) summable_geometric_half

omit [SecondCountableTopology G] [LocallyCompactSpace G] in
theorem norm_value_term_le (k : C₀(G, ℝ)) (n : ℕ) (z : Z) :
    ‖F.weight n * weightedOrbit μ k (F.bump n) z‖ ≤ ‖k‖ * (F.weight n * orbitMass μ (F.bump n) z) := by
  rw [norm_mul, Real.norm_eq_abs (F.weight n), abs_of_pos (F.weight_pos n), mul_left_comm]
  exact mul_le_mul_of_nonneg_left
    (norm_weightedOrbit_le k (F.compactSupport n) (F.nonneg n) z) (F.weight_pos n).le

omit [SecondCountableTopology G] [LocallyCompactSpace G] in
theorem summable_value_norm (k : C₀(G, ℝ)) (z : Z) :
    Summable fun n => ‖F.weight n * weightedOrbit μ k (F.bump n) z‖ :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (F.norm_value_term_le k · z)
    ((F.summable_mass z).mul_left _)

omit [SecondCountableTopology G] [LocallyCompactSpace G] in
theorem summable_value (k : C₀(G, ℝ)) (z : Z) :
    Summable fun n => F.weight n * weightedOrbit μ k (F.bump n) z :=
  (F.summable_value_norm k z).of_norm

omit [SecondCountableTopology G] [LocallyCompactSpace G] in
theorem mass_pos (z : Z) : 0 < F.mass z := by
  obtain ⟨n, hn⟩ := F.cover z
  refine (F.summable_mass z).tsum_pos (F.mass_term_nonneg · z) n
    (mul_pos (F.weight_pos n) ?_)
  exact ((F.bump n).continuous.comp (continuous_inv.smul continuous_const)).integral_pos_of_hasCompactSupport_nonneg_nonzero
    (x := 1) (hasCompactSupport_orbit (F.compactSupport n) z) (fun g => F.nonneg n _)
    (by simpa using hn)

omit [SecondCountableTopology G] [LocallyCompactSpace G] in
theorem norm_value_le (k : C₀(G, ℝ)) (z : Z) : ‖F.value k z‖ ≤ ‖k‖ * F.mass z := by
  calc ‖F.value k z‖ ≤ ∑' n, ‖F.weight n * weightedOrbit μ k (F.bump n) z‖ :=
        norm_tsum_le_tsum_norm (F.summable_value_norm k z)
    _ ≤ ∑' n, ‖k‖ * (F.weight n * orbitMass μ (F.bump n) z) :=
        (F.summable_value_norm k z).tsum_le_tsum (F.norm_value_term_le k · z)
          ((F.summable_mass z).mul_left _)
    _ = ‖k‖ * F.mass z := tsum_mul_left

omit [SecondCountableTopology G] [LocallyCompactSpace G] in
theorem value_add (k k' : C₀(G, ℝ)) (z : Z) : F.value (k + k') z = F.value k z + F.value k' z := by
  rw [value, value, value, ← (F.summable_value k z).tsum_add (F.summable_value k' z)]
  congr 1
  ext n
  rw [weightedOrbit_add k k' (F.compactSupport n), mul_add]

omit [IsTopologicalGroup G] [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G]
    [BorelSpace G] in
theorem value_smul_left (c : ℝ) (k : C₀(G, ℝ)) (z : Z) : F.value (c • k) z = c * F.value k z := by
  rw [value, value, ← tsum_mul_left]
  congr 1
  ext n
  rw [weightedOrbit_smul_left, mul_left_comm]

omit [IsTopologicalGroup G] [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G]
    [BorelSpace G] in
theorem value_nonneg {k : C₀(G, ℝ)} (hk : ∀ g, 0 ≤ k g) (z : Z) : 0 ≤ F.value k z :=
  tsum_nonneg fun n => mul_nonneg (F.weight_pos n).le (weightedOrbit_nonneg hk (F.nonneg n) z)

omit [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G] in
theorem mass_smul (g : G) (z : Z) : F.mass (g • z) = F.mass z := by
  simp only [mass, orbitMass_smul]

omit [T2Space G] [LocallyCompactSpace G] in
omit [SecondCountableTopology G] in
theorem value_smul (k : C₀(G, ℝ)) (h : G) (z : Z) : F.value k (h • z) = F.value (translate h k) z := by
  simp only [value, weightedOrbit_smul]

variable [LocallyCompactSpace Z] [FirstCountableTopology Z]

omit [SecondCountableTopology G] [LocallyCompactSpace G] in
theorem continuous_mass : Continuous F.mass :=
  continuous_tsum (fun n => continuous_const.mul (continuous_orbitMass μ (F.compactSupport n)))
    summable_geometric_half (fun n z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (F.mass_term_nonneg n z)]
      exact F.mass_term_le n z)

omit [SecondCountableTopology G] [LocallyCompactSpace G] in
theorem continuous_value (k : C₀(G, ℝ)) : Continuous (F.value k) :=
  continuous_tsum (fun n => continuous_const.mul (continuous_weightedOrbit k (F.compactSupport n)))
    (summable_geometric_half.mul_left ‖k‖) (fun n z =>
      (F.norm_value_term_le k n z).trans (mul_le_mul_of_nonneg_left (F.mass_term_le n z) (norm_nonneg k)))

omit [LocallyCompactSpace Z] [FirstCountableTopology Z] in
theorem exists_value_gt (z : Z) : ∃ k : C₀(G, ℝ), HasCompactSupport k ∧
    (∀ x, k x ∈ Icc (0 : ℝ) 1) ∧ F.mass z / 2 < F.value k z := by
  have hm := F.mass_pos z
  have ht := (F.summable_mass z).hasSum.tendsto_sum_nat
  obtain ⟨N, hN⟩ := (ht.eventually (lt_mem_nhds (half_lt_self hm))).exists
  let L : Set G := ⋃ n ∈ Finset.range N, {g : G | g⁻¹ • z ∈ tsupport (F.bump n)}
  have hL : IsCompact L :=
    (Finset.range N).isCompact_biUnion fun n _ => isCompact_orbitSet (F.compactSupport n) z
  obtain ⟨k₀, hk₁, -, hkc, hk01⟩ :=
    exists_continuous_one_zero_of_isCompact hL isClosed_empty (disjoint_empty L)
  let k : C₀(G, ℝ) := ⟨k₀, hkc.is_zero_at_infty⟩
  refine ⟨k, hkc, hk01, hN.trans_le ?_⟩
  have heq : ∀ n ∈ Finset.range N, F.weight n * orbitMass μ (F.bump n) z =
      F.weight n * weightedOrbit μ k (F.bump n) z := by
    intro n hn
    congr 1
    rw [orbitMass, weightedOrbit]
    congr 1
    ext g
    by_cases hg : g⁻¹ • z ∈ tsupport (F.bump n)
    · have : k g = 1 := hk₁ (mem_iUnion₂.mpr ⟨n, hn, hg⟩)
      rw [this, one_mul]
    · rw [image_eq_zero_of_notMem_tsupport hg, mul_zero]
  rw [Finset.sum_congr rfl heq]
  exact (F.summable_value k z).sum_le_tsum _ fun n _ =>
    mul_nonneg (F.weight_pos n).le (weightedOrbit_nonneg (fun g => (hk01 g).1) (F.nonneg n) z)

def functional (z : Z) : WeakDual ℝ C₀(G, ℝ) :=
  StrongDual.toWeakDual (LinearMap.mkContinuous
    { toFun := fun k => F.value k z / F.mass z
      map_add' := fun k k' => by rw [F.value_add, add_div]
      map_smul' := fun c k => by rw [F.value_smul_left, smul_eq_mul, RingHom.id_apply, mul_div_assoc] }
    1 (fun k => by
      change ‖F.value k z / F.mass z‖ ≤ 1 * ‖k‖
      rw [one_mul, norm_div, Real.norm_eq_abs (F.mass z), abs_of_pos (F.mass_pos z),
        div_le_iff₀ (F.mass_pos z)]
      exact F.norm_value_le k z))

omit [SecondCountableTopology G] [LocallyCompactSpace G] [LocallyCompactSpace Z] [FirstCountableTopology Z] in
theorem functional_apply (z : Z) (k : C₀(G, ℝ)) : F.functional z k = F.value k z / F.mass z := rfl

omit [LocallyCompactSpace Z] [FirstCountableTopology Z] in
theorem functional_mem (z : Z) : F.functional z ∈ modelSet G := by
  have hm := F.mass_pos z
  refine ⟨⟨fun k hk => ?_, fun k => ?_⟩, ?_⟩
  · rw [functional_apply]
    exact div_nonneg (F.value_nonneg hk z) hm.le
  · rw [functional_apply, norm_div, Real.norm_eq_abs (F.mass z), abs_of_pos hm, div_le_iff₀ hm]
    exact F.norm_value_le k z
  · obtain ⟨k, hkc, hk01, hk⟩ := F.exists_value_gt z
    refine ⟨k, hkc, hk01, ?_⟩
    rw [functional_apply, lt_div_iff₀ hm]
    linarith

def toModel (z : Z) : Model G := ⟨F.functional z, F.functional_mem z⟩

theorem continuous_toModel : Continuous F.toModel :=
  Continuous.subtype_mk (WeakDual.continuous_of_continuous_eval fun k => by
    change Continuous fun z => F.value k z / F.mass z
    exact (F.continuous_value k).div F.continuous_mass fun z => (F.mass_pos z).ne') _

omit [LocallyCompactSpace Z] [FirstCountableTopology Z] in
theorem toModel_smul (g : G) (z : Z) : F.toModel (g • z) = g • F.toModel z :=
  Subtype.ext <| DFunLike.ext _ _ fun k => by
    change F.functional (g • z) k = F.functional z (translate g k)
    rw [functional_apply, functional_apply, F.value_smul, F.mass_smul]

end OrbitFamily

omit [SecondCountableTopology G] [LocallyCompactSpace G] in
theorem exists_orbitFamily (μ : Measure G) [IsHaarMeasure μ] [LocallyCompactSpace Z]
    [SecondCountableTopology Z] [Nonempty Z] : Nonempty (OrbitFamily μ Z) := by
  obtain ⟨φ, hc, h0, hcover⟩ := exists_positive_family (Z := Z)
  choose B hB0 hB using fun n => exists_orbitMass_bound (μ := μ) (hc n)
  exact ⟨⟨φ, hc, h0, hcover, B, hB0, hB⟩⟩

theorem Model.exists_equivariant (Z : Type*) [TopologicalSpace Z] [T2Space Z] [MulAction G Z]
    [ProperSMul G Z] [LocallyCompactSpace Z] [SecondCountableTopology Z] :
    ∃ f : C(Z, Model G), ∀ (g : G) (z : Z), f (g • z) = g • f z := by
  rcases isEmpty_or_nonempty Z with hZ | hZ
  · exact ⟨⟨fun z => isEmptyElim z, continuous_of_discreteTopology⟩, fun _ z => isEmptyElim z⟩
  · obtain ⟨F⟩ := exists_orbitFamily (haar : Measure G) (Z := Z)
    exact ⟨⟨F.toModel, F.continuous_toModel⟩, F.toModel_smul⟩

end Bost.TopSide
