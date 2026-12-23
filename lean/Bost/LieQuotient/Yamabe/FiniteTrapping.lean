module

public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Topology.Algebra.Group.Pointwise

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped Pointwise

namespace Bost.LieQuotient

universe u

def smallSubgroupUnion {G : Type*} [Group G] (V : Set G) : Set G :=
  ⋃ (S : Subgroup G) (_ : (S : Set G) ⊆ V), (S : Set G)

noncomputable def trapStep {G : Type*} [Group G] (S A : Set G) (N : ℕ) (x : G) : ℝ :=
  (N : ℝ)⁻¹ * ∑ j ∈ Finset.range N, (S ^ j * A).indicator (fun _ => (1 : ℝ)) x

noncomputable def trapConv {G : Type*} [Group G] [MeasurableSpace G] (μ : Measure G)
    (f g : G → ℝ) (x : G) : ℝ :=
  ∫ y, f y * g (y⁻¹ * x) ∂μ

section Step

variable {G : Type*} [Group G]

lemma trapIndicator_nonneg {α : Type*} (s : Set α) (x : α) :
    0 ≤ s.indicator (fun _ => (1 : ℝ)) x := by
  by_cases h : x ∈ s <;> simp [h]

lemma trapIndicator_le {α : Type*} (s : Set α) (x : α) : s.indicator (fun _ => (1 : ℝ)) x ≤ 1 := by
  by_cases h : x ∈ s <;> simp [h]

lemma trapStep_nonneg (S A : Set G) (N : ℕ) (x : G) : 0 ≤ trapStep S A N x :=
  mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg N))
    (Finset.sum_nonneg fun _ _ => trapIndicator_nonneg _ x)

lemma trapStep_le_one (S A : Set G) (N : ℕ) (x : G) : trapStep S A N x ≤ 1 := by
  unfold trapStep
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have hsum : ∑ j ∈ Finset.range N, (S ^ j * A).indicator (fun _ => (1 : ℝ)) x ≤ N := by
    calc ∑ j ∈ Finset.range N, (S ^ j * A).indicator (fun _ => (1 : ℝ)) x
        ≤ ∑ j ∈ Finset.range N, (1 : ℝ) :=
          Finset.sum_le_sum fun j _ => trapIndicator_le _ x
      _ = N := by simp
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 hN
  exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hNpos.le)).trans_eq
    (inv_mul_cancel₀ hNpos.ne')

lemma trapStep_ne_zero {S A : Set G} {N : ℕ} {x : G} (hx : trapStep S A N x ≠ 0) :
    ∃ j < N, x ∈ S ^ j * A := by
  by_contra h
  push Not at h
  apply hx
  unfold trapStep
  rw [Finset.sum_eq_zero fun j hj => Set.indicator_of_notMem (h j (Finset.mem_range.1 hj)) _]
  simp

lemma trapStep_eq_one {S A : Set G} {N : ℕ} {x : G} (h1 : (1 : G) ∈ S) (hN : 1 ≤ N)
    (hx : x ∈ A) : trapStep S A N x = 1 := by
  unfold trapStep
  have h : ∀ j ∈ Finset.range N, (S ^ j * A).indicator (fun _ => (1 : ℝ)) x = 1 := by
    intro j _
    rw [Set.indicator_of_mem (by simpa using Set.mul_mem_mul (Set.one_mem_pow (n := j) h1) hx)]
  rw [Finset.sum_congr rfl h, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  exact inv_mul_cancel₀ (Nat.cast_ne_zero.2 (by omega))

lemma trapStep_le_add {S A : Set G} {N : ℕ} {s : G} (hs : s ∈ S) (x : G) :
    trapStep S A N x ≤ trapStep S A N (s * x) + (N : ℝ)⁻¹ := by
  unfold trapStep
  have hterm : ∀ j ∈ Finset.range N, (S ^ j * A).indicator (fun _ => (1 : ℝ)) x ≤
      (S ^ (j + 1) * A).indicator (fun _ => (1 : ℝ)) (s * x) := by
    intro j _
    by_cases hx : x ∈ S ^ j * A
    · have hsx : s * x ∈ S ^ (j + 1) * A := by
        rw [pow_succ', mul_assoc]
        exact Set.mul_mem_mul hs hx
      simp only [Set.indicator_of_mem hx, Set.indicator_of_mem hsx, le_refl]
    · rw [Set.indicator_of_notMem hx]
      exact trapIndicator_nonneg _ _
  have htel := Finset.sum_range_sub
    (fun j => (S ^ j * A).indicator (fun _ => (1 : ℝ)) (s * x)) N
  beta_reduce at htel
  rw [Finset.sum_sub_distrib] at htel
  have hN := trapIndicator_le (S ^ N * A) (s * x)
  have h0 := trapIndicator_nonneg (S ^ 0 * A) (s * x)
  have hsum := Finset.sum_le_sum hterm
  have hinv : (0 : ℝ) ≤ (N : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg N)
  have key : ∑ j ∈ Finset.range N, (S ^ j * A).indicator (fun _ => (1 : ℝ)) x ≤
      ∑ j ∈ Finset.range N, (S ^ j * A).indicator (fun _ => (1 : ℝ)) (s * x) + 1 := by
    linarith
  linarith [mul_le_mul_of_nonneg_left key hinv]

lemma trapStep_lip {S A : Set G} {N : ℕ} {s : G} (hs : s ∈ S) (hs' : s⁻¹ ∈ S) (x : G) :
    |trapStep S A N (s * x) - trapStep S A N x| ≤ (N : ℝ)⁻¹ := by
  rw [abs_sub_le_iff]
  constructor
  · have h := trapStep_le_add (A := A) (N := N) hs' (s * x)
    rw [inv_mul_cancel_left] at h
    linarith
  · have h := trapStep_le_add (A := A) (N := N) hs x
    linarith

end Step

section Conv

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G]
  [BorelSpace G] (μ : Measure G)

lemma measurable_trapStep {S A : Set G} (hA : IsOpen A) (N : ℕ) : Measurable (trapStep S A N) := by
  unfold trapStep
  refine Measurable.const_mul ?_ _
  exact Finset.measurable_sum _ fun j _ =>
    measurable_const.indicator (hA.mul_left (s := S ^ j)).measurableSet

lemma trapConv_mul_left [Measure.IsMulLeftInvariant μ] (f g : G → ℝ) (a x : G) :
    trapConv μ f g (a * x) = trapConv μ (fun y => f (a * y)) g x := by
  unfold trapConv
  rw [← integral_mul_left_eq_self (fun y => f y * g (y⁻¹ * (a * x))) a]
  congr 1
  funext y
  simp [mul_assoc]

lemma trapConv_integrable {f g : G → ℝ} {K : Set G} {α : ℝ} (hf : Measurable f)
    (hg : Measurable g) (hK : MeasurableSet K) (hμK : μ K < ⊤) (hf0 : ∀ y ∉ K, f y = 0)
    (hfα : ∀ y, |f y| ≤ α) (hg1 : ∀ z, |g z| ≤ 1) (x : G) :
    Integrable (fun y => f y * g (y⁻¹ * x)) μ := by
  refine Integrable.mono' ((integrable_indicator_iff hK).2 (integrableOn_const hμK.ne (C := α)))
    (hf.mul (hg.comp (continuous_id.inv.mul continuous_const :
      Continuous fun y : G => y⁻¹ * x).measurable)).aestronglyMeasurable
    (ae_of_all _ fun y => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  by_cases hy : y ∈ K
  · rw [Set.indicator_of_mem hy]
    calc |f y| * |g (y⁻¹ * x)| ≤ α * 1 :=
          mul_le_mul (hfα y) (hg1 _) (abs_nonneg _) ((abs_nonneg _).trans (hfα y))
      _ = α := mul_one α
  · rw [Set.indicator_of_notMem hy, hf0 y hy]
    simp

lemma trapConv_sub_le {f g : G → ℝ} {K : Set G} {α β : ℝ} (hf : Measurable f)
    (hg : Measurable g) (hK : MeasurableSet K) (hμK : μ K < ⊤) (hf0 : ∀ y ∉ K, f y = 0)
    (hfα : ∀ y, |f y| ≤ α) (hg1 : ∀ z, |g z| ≤ 1) (a : G)
    (hga : ∀ y ∈ K, ∀ z, |g (y⁻¹ * a * y * z) - g z| ≤ β) (x : G) :
    |trapConv μ f g (a * x) - trapConv μ f g x| ≤ α * β * μ.real K := by
  unfold trapConv
  rw [← integral_sub (trapConv_integrable μ hf hg hK hμK hf0 hfα hg1 (a * x))
    (trapConv_integrable μ hf hg hK hμK hf0 hfα hg1 x)]
  calc |∫ y, (f y * g (y⁻¹ * (a * x)) - f y * g (y⁻¹ * x)) ∂μ|
      ≤ ∫ y, K.indicator (fun _ => α * β) y ∂μ := by
        rw [← Real.norm_eq_abs]
        refine norm_integral_le_of_norm_le
          ((integrable_indicator_iff hK).2 (integrableOn_const hμK.ne (C := α * β)))
          (ae_of_all _ fun y => ?_)
        rw [Real.norm_eq_abs, ← mul_sub, abs_mul]
        by_cases hy : y ∈ K
        · rw [Set.indicator_of_mem hy]
          have h2 : |g (y⁻¹ * (a * x)) - g (y⁻¹ * x)| ≤ β := by
            simpa [mul_assoc] using hga y hy (y⁻¹ * x)
          exact mul_le_mul (hfα y) h2 (abs_nonneg _) ((abs_nonneg _).trans (hfα y))
        · rw [Set.indicator_of_notMem hy, hf0 y hy]
          simp
    _ = α * β * μ.real K := by
        rw [integral_indicator_const _ hK, smul_eq_mul]
        ring

end Conv

section Algebra

variable {G : Type*} [Group G]

lemma trapGleason_bound (F : G → ℝ) (a x : G) (n : ℕ) (A B : ℝ)
    (hA : |F (a ^ n * x) - F x| ≤ A)
    (hB : ∀ i < n, |(F (a * (a ^ i * x)) - F (a ^ i * x)) - (F (a * x) - F x)| ≤ B) :
    (n : ℝ) * |F (a * x) - F x| ≤ A + n * B := by
  have htel := Finset.sum_range_sub (fun i => F (a ^ i * x)) n
  simp only [pow_succ', mul_assoc, pow_zero, one_mul] at htel
  have hsum : (n : ℝ) * (F (a * x) - F x) = (F (a ^ n * x) - F x) -
      ∑ i ∈ Finset.range n, ((F (a * (a ^ i * x)) - F (a ^ i * x)) - (F (a * x) - F x)) := by
    rw [Finset.sum_sub_distrib, htel, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  have hB' : |∑ i ∈ Finset.range n, ((F (a * (a ^ i * x)) - F (a ^ i * x)) -
      (F (a * x) - F x))| ≤ n * B := by
    calc _ ≤ ∑ i ∈ Finset.range n, |(F (a * (a ^ i * x)) - F (a ^ i * x)) -
          (F (a * x) - F x)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.range n, B := Finset.sum_le_sum fun i hi => hB i (Finset.mem_range.1 hi)
      _ = n * B := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  calc (n : ℝ) * |F (a * x) - F x| = |(n : ℝ) * (F (a * x) - F x)| := by
        rw [abs_mul, Nat.abs_cast]
    _ ≤ |F (a ^ n * x) - F x| + |∑ i ∈ Finset.range n, ((F (a * (a ^ i * x)) -
          F (a ^ i * x)) - (F (a * x) - F x))| := by
        rw [hsum]
        exact abs_sub _ _
    _ ≤ A + n * B := add_le_add hA hB'

lemma trapPow_chain (F : G → ℝ) (Q : Set G) (L : ℝ) (hL : ∀ q ∈ Q, ∀ x, |F (q * x) - F x| ≤ L) :
    ∀ k : ℕ, ∀ g ∈ Q ^ k, ∀ x, |F (g * x) - F x| ≤ k * L := by
  intro k
  induction k with
  | zero =>
    intro g hg x
    rw [pow_zero, Set.mem_one] at hg
    subst hg
    simp
  | succ k ih =>
    intro g hg x
    rw [pow_succ] at hg
    obtain ⟨g', hg', q, hq, rfl⟩ := Set.mem_mul.1 hg
    calc |F (g' * q * x) - F x| = |(F (g' * (q * x)) - F (q * x)) + (F (q * x) - F x)| := by
          rw [mul_assoc]
          congr 1
          ring
      _ ≤ |F (g' * (q * x)) - F (q * x)| + |F (q * x) - F x| := abs_add_le _ _
      _ ≤ k * L + L := add_le_add (ih g' hg' (q * x)) (hL q hq x)
      _ = ((k + 1 : ℕ) : ℝ) * L := by push_cast; ring

end Algebra

section Topology

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

lemma trapEventually_conj_mem {K : Set G} (hK : IsCompact K) {O : Set G} (hO : O ∈ 𝓝 (1 : G)) :
    ∀ᶠ v in 𝓝 (1 : G), ∀ y ∈ K, y⁻¹ * v * y ∈ O := by
  refine hK.eventually_forall_of_forall_eventually fun y _ => ?_
  have hc : Continuous fun z : G × G => z.2⁻¹ * z.1 * z.2 :=
    (continuous_snd.inv.mul continuous_fst).mul continuous_snd
  have ht : Tendsto (fun z : G × G => z.2⁻¹ * z.1 * z.2) (𝓝 ((1 : G), y)) (𝓝 1) := by
    simpa using hc.tendsto ((1 : G), y)
  exact ht.eventually_mem hO

lemma trapExists_nhds_pow_subset {U : Set G} (hU : U ∈ 𝓝 (1 : G)) (M : ℕ) :
    ∃ O ∈ 𝓝 (1 : G), O ^ M ⊆ U := by
  induction M generalizing U with
  | zero =>
    refine ⟨univ, univ_mem, ?_⟩
    rw [pow_zero, Set.one_subset]
    exact mem_of_mem_nhds hU
  | succ M ih =>
    obtain ⟨A, hA, hAA⟩ := exists_nhds_one_split hU
    obtain ⟨O, hO, hOM⟩ := ih hA
    refine ⟨O ∩ A, inter_mem hO hA, ?_⟩
    rw [pow_succ]
    intro z hz
    obtain ⟨u, hu, w, hw, rfl⟩ := Set.mem_mul.1 hz
    exact hAA u (hOM (Set.pow_subset_pow_left inter_subset_left hu)) w hw.2

lemma trapIsCompact_pow {s : Set G} (hs : IsCompact s) : ∀ k : ℕ, IsCompact (s ^ k)
  | 0 => by
    rw [pow_zero, ← Set.singleton_one]
    exact isCompact_singleton
  | k + 1 => by
    rw [pow_succ]
    exact (trapIsCompact_pow hs k).mul hs

end Topology

theorem finite_trapping {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] {U : Set G} (hUo : IsOpen U) (hU1 : (1 : G) ∈ U)
    (hUs : U⁻¹ = U) (hUc : IsCompact (closure U)) (m : ℕ) :
    ∃ V ∈ 𝓝 (1 : G), ∀ Q : Set G, Q ⊆ smallSubgroupUnion V → Q⁻¹ = Q → (1 : G) ∈ Q →
      ∀ n : ℕ, 1 ≤ n → Q ^ n ⊆ U → Q ^ (m * n) ⊆ U ^ 4 := by
  let _ : MeasurableSpace G := borel G
  have _ : BorelSpace G := ⟨rfl⟩
  obtain ⟨μ, hμ⟩ : ∃ μ : Measure G, Measure.IsHaarMeasure μ := ⟨Measure.haar, inferInstance⟩
  have hU1n : U ∈ 𝓝 (1 : G) := hUo.mem_nhds hU1
  have hKo : IsOpen (U ^ 3) := by
    rw [pow_succ]
    exact hUo.mul_left
  have hKc : IsCompact (closure U ^ 3) := trapIsCompact_pow hUc 3
  have hKsub : U ^ 3 ⊆ closure U ^ 3 := Set.pow_subset_pow_left subset_closure
  have hμK : μ (U ^ 3) < ⊤ := (measure_mono hKsub).trans_lt hKc.measure_lt_top
  have hμU : 0 < μ U := hUo.measure_pos μ ⟨1, hU1⟩
  have hμUfin : μ U < ⊤ := (measure_mono subset_closure).trans_lt hUc.measure_lt_top
  have hc : 0 < μ.real U := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos hμU.ne' hμUfin.ne
  obtain ⟨M, hM, hkey⟩ : ∃ M : ℕ, 1 ≤ M ∧ 2 * (m : ℝ) * μ.real (U ^ 3) / M < μ.real U := by
    refine ⟨⌈2 * (m : ℝ) * μ.real (U ^ 3) / μ.real U⌉₊ + 1, by omega, ?_⟩
    have h1 := Nat.le_ceil (2 * (m : ℝ) * μ.real (U ^ 3) / μ.real U)
    have hMpos : (0 : ℝ) < ((⌈2 * (m : ℝ) * μ.real (U ^ 3) / μ.real U⌉₊ + 1 : ℕ) : ℝ) := by
      positivity
    rw [div_lt_iff₀ hMpos]
    rw [div_le_iff₀ hc] at h1
    push_cast
    linarith
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.2 (by omega)
  obtain ⟨O, hO, hOM⟩ := trapExists_nhds_pow_subset hU1n M
  have hO1 : (1 : G) ∈ O := mem_of_mem_nhds hO
  obtain ⟨V, hVdef⟩ : ∃ V : Set G, V = {v | ∀ y ∈ closure U ^ 3, y⁻¹ * v * y ∈ O} := ⟨_, rfl⟩
  have hVmem : ∀ v, v ∈ V ↔ ∀ y ∈ closure U ^ 3, y⁻¹ * v * y ∈ O := by
    intro v
    rw [hVdef]
    rfl
  have hV : V ∈ 𝓝 (1 : G) := by
    rw [hVdef]
    exact trapEventually_conj_mem hKc hO
  refine ⟨V, hV, ?_⟩
  intro Q hQ hQs hQ1 n hn hQn
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  obtain ⟨W, hWdef⟩ : ∃ W : Set G, W = {c | ∃ y ∈ U ^ 3, y * c * y⁻¹ ∈ V} := ⟨_, rfl⟩
  have hWmem : ∀ c, c ∈ W ↔ ∃ y ∈ U ^ 3, y * c * y⁻¹ ∈ V := by
    intro c
    rw [hWdef]
    rfl
  have hW1 : (1 : G) ∈ W := by
    refine (hWmem 1).2 ⟨1, Set.one_mem_pow hU1, (hVmem _).2 ?_⟩
    intro y _
    simpa using hO1
  have hWO : W ⊆ O := by
    intro c hc
    obtain ⟨y, hy, hcy⟩ := (hWmem c).1 hc
    simpa [mul_assoc] using (hVmem _).1 hcy y (hKsub hy)
  have hWU : ∀ j < M, W ^ j ⊆ U := fun j hj =>
    (Set.pow_subset_pow hWO hO1 hj.le).trans hOM
  have hQU : ∀ j < n, Q ^ j ⊆ U := fun j hj =>
    (Set.pow_subset_pow_right hQ1 hj.le).trans hQn
  have hQsubU : Q ⊆ U := by
    have h := (Set.pow_subset_pow_right hQ1 hn).trans hQn
    rwa [pow_one] at h
  have hQinv : ∀ q ∈ Q, q⁻¹ ∈ Q := by
    intro q hq
    rw [← hQs, Set.mem_inv, inv_inv]
    exact hq
  have hQV : ∀ q ∈ Q, ∀ k : ℕ, q ^ k ∈ V ∧ (q ^ k)⁻¹ ∈ V := by
    intro q hq k
    obtain ⟨S, hSV, hqS⟩ := Set.mem_iUnion₂.1 (hQ hq)
    exact ⟨hSV (S.pow_mem hqS k), hSV (S.inv_mem (S.pow_mem hqS k))⟩
  have hU2K : U ^ 2 ⊆ U ^ 3 := Set.pow_subset_pow_right hU1 (by norm_num)
  have hψm : Measurable (trapStep Q U n) := measurable_trapStep hUo n
  have hηm : Measurable (trapStep W U M) := measurable_trapStep hUo M
  have hψsupp : ∀ y, trapStep Q U n y ≠ 0 → y ∈ U ^ 2 := by
    intro y hy
    obtain ⟨j, hj, hyj⟩ := trapStep_ne_zero hy
    rw [pow_two]
    exact Set.mul_subset_mul (hQU j hj) subset_rfl hyj
  have hηsupp : ∀ z, trapStep W U M z ≠ 0 → z ∈ U ^ 2 := by
    intro z hz
    obtain ⟨j, hj, hzj⟩ := trapStep_ne_zero hz
    rw [pow_two]
    exact Set.mul_subset_mul (hWU j hj) subset_rfl hzj
  have hψ0 : ∀ y ∉ U ^ 3, trapStep Q U n y = 0 := fun y hy => by
    by_contra h
    exact hy (hU2K (hψsupp y h))
  have hψq0 : ∀ q ∈ Q, ∀ y ∉ U ^ 3, trapStep Q U n (q * y) = 0 := by
    intro q hq y hy
    by_contra h
    apply hy
    have h1 : q⁻¹ * (q * y) ∈ U * U ^ 2 := Set.mul_mem_mul (hQsubU (hQinv q hq)) (hψsupp _ h)
    rw [inv_mul_cancel_left, ← pow_succ'] at h1
    exact h1
  have hψ1 : ∀ y, |trapStep Q U n y| ≤ 1 := fun y => by
    rw [abs_of_nonneg (trapStep_nonneg _ _ _ _)]
    exact trapStep_le_one _ _ _ _
  have hη1 : ∀ z, |trapStep W U M z| ≤ 1 := fun z => by
    rw [abs_of_nonneg (trapStep_nonneg _ _ _ _)]
    exact trapStep_le_one _ _ _ _
  have hηlip : ∀ a ∈ V, a⁻¹ ∈ V → ∀ y ∈ U ^ 3, ∀ z,
      |trapStep W U M (y⁻¹ * a * y * z) - trapStep W U M z| ≤ (M : ℝ)⁻¹ := by
    intro a ha ha' y hy z
    apply trapStep_lip
    · exact (hWmem _).2 ⟨y, hy, by simpa [mul_assoc] using ha⟩
    · exact (hWmem _).2 ⟨y, hy, by simpa [mul_assoc] using ha'⟩
  have hψqm : ∀ q : G, Measurable fun y => trapStep Q U n (q * y) := fun q =>
    hψm.comp (continuous_const_mul q).measurable
  have hconvleft : ∀ q ∈ Q, ∀ x, trapConv μ (trapStep Q U n) (trapStep W U M) (q * x) -
      trapConv μ (trapStep Q U n) (trapStep W U M) x =
      trapConv μ (fun y => trapStep Q U n (q * y) - trapStep Q U n y) (trapStep W U M) x := by
    intro q hq x
    rw [trapConv_mul_left]
    have h1 : Integrable (fun y => trapStep Q U n (q * y) * trapStep W U M (y⁻¹ * x)) μ :=
      trapConv_integrable μ (hψqm q) hηm hKo.measurableSet hμK (hψq0 q hq) (fun y => hψ1 _) hη1 x
    have h2 : Integrable (fun y => trapStep Q U n y * trapStep W U M (y⁻¹ * x)) μ :=
      trapConv_integrable μ hψm hηm hKo.measurableSet hμK hψ0 hψ1 hη1 x
    simp only [trapConv]
    rw [← integral_sub h1 h2]
    congr 1
    funext y
    ring
  have hA : ∀ q ∈ Q, ∀ x, |trapConv μ (trapStep Q U n) (trapStep W U M) (q ^ n * x) -
      trapConv μ (trapStep Q U n) (trapStep W U M) x| ≤ 1 * (M : ℝ)⁻¹ * μ.real (U ^ 3) := by
    intro q hq x
    exact trapConv_sub_le μ hψm hηm hKo.measurableSet hμK hψ0 hψ1 hη1 (q ^ n)
      (hηlip _ (hQV q hq n).1 (hQV q hq n).2) x
  have hB : ∀ q ∈ Q, ∀ i : ℕ, ∀ x,
      |(trapConv μ (trapStep Q U n) (trapStep W U M) (q * (q ^ i * x)) -
        trapConv μ (trapStep Q U n) (trapStep W U M) (q ^ i * x)) -
        (trapConv μ (trapStep Q U n) (trapStep W U M) (q * x) -
        trapConv μ (trapStep Q U n) (trapStep W U M) x)| ≤
        (n : ℝ)⁻¹ * (M : ℝ)⁻¹ * μ.real (U ^ 3) := by
    intro q hq i x
    rw [hconvleft q hq, hconvleft q hq]
    refine trapConv_sub_le μ ((hψqm q).sub hψm) hηm hKo.measurableSet hμK ?_
      (fun y => trapStep_lip hq (hQinv q hq) y) hη1 (q ^ i)
      (hηlip _ (hQV q hq i).1 (hQV q hq i).2) x
    intro y hy
    show trapStep Q U n (q * y) - trapStep Q U n y = 0
    rw [hψq0 q hq y hy, hψ0 y hy, sub_zero]
  have hD : ∀ q ∈ Q, ∀ x, |trapConv μ (trapStep Q U n) (trapStep W U M) (q * x) -
      trapConv μ (trapStep Q U n) (trapStep W U M) x| ≤
      2 * μ.real (U ^ 3) / (n * M) := by
    intro q hq x
    have h := trapGleason_bound (trapConv μ (trapStep Q U n) (trapStep W U M)) q x n _ _
      (hA q hq x) (fun i _ => hB q hq i x)
    have e1 : (n : ℝ) * (n : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hnpos.ne'
    have e2 : (M : ℝ)⁻¹ * M = 1 := inv_mul_cancel₀ hMpos.ne'
    rw [le_div_iff₀ (mul_pos hnpos hMpos)]
    calc |trapConv μ (trapStep Q U n) (trapStep W U M) (q * x) -
          trapConv μ (trapStep Q U n) (trapStep W U M) x| * (n * M) =
          ((n : ℝ) * |trapConv μ (trapStep Q U n) (trapStep W U M) (q * x) -
          trapConv μ (trapStep Q U n) (trapStep W U M) x|) * M := by ring
      _ ≤ (1 * (M : ℝ)⁻¹ * μ.real (U ^ 3) +
          n * ((n : ℝ)⁻¹ * (M : ℝ)⁻¹ * μ.real (U ^ 3))) * M :=
          mul_le_mul_of_nonneg_right h hMpos.le
      _ = μ.real (U ^ 3) * ((M : ℝ)⁻¹ * M) +
          μ.real (U ^ 3) * ((n : ℝ) * (n : ℝ)⁻¹) * ((M : ℝ)⁻¹ * M) := by ring
      _ = 2 * μ.real (U ^ 3) := by
          rw [e1, e2]
          ring
  have hchain := trapPow_chain _ Q _ hD (m * n)
  have hφ1 : μ.real U ≤ trapConv μ (trapStep Q U n) (trapStep W U M) 1 := by
    have hint1 : Integrable (U.indicator (fun _ => (1 : ℝ))) μ :=
      (integrable_indicator_iff hUo.measurableSet).2 (integrableOn_const hμUfin.ne)
    have hint2 : Integrable (fun y => trapStep Q U n y * trapStep W U M (y⁻¹ * 1)) μ :=
      trapConv_integrable μ hψm hηm hKo.measurableSet hμK hψ0 hψ1 hη1 1
    simp only [trapConv]
    calc μ.real U = ∫ y, U.indicator (fun _ => (1 : ℝ)) y ∂μ := by
          rw [integral_indicator_const _ hUo.measurableSet, smul_eq_mul, mul_one]
      _ ≤ ∫ y, trapStep Q U n y * trapStep W U M (y⁻¹ * 1) ∂μ := by
          refine integral_mono hint1 hint2 fun y => ?_
          by_cases hy : y ∈ U
          · have hy' : y⁻¹ ∈ U := by
              rw [← Set.mem_inv, hUs]
              exact hy
            simp [Set.indicator_of_mem hy, trapStep_eq_one hQ1 hn hy,
              trapStep_eq_one hW1 hM hy']
          · rw [Set.indicator_of_notMem hy]
            exact mul_nonneg (trapStep_nonneg _ _ _ _) (trapStep_nonneg _ _ _ _)
  intro g hg
  have h1 := hchain g hg 1
  rw [mul_one] at h1
  have heq : ((m * n : ℕ) : ℝ) * (2 * μ.real (U ^ 3) / (n * M)) =
      2 * m * μ.real (U ^ 3) / M := by
    have hn0 : (n : ℝ) ≠ 0 := hnpos.ne'
    have hM0 : (M : ℝ) ≠ 0 := hMpos.ne'
    push_cast
    field_simp
  rw [heq] at h1
  have hpos : 0 < trapConv μ (trapStep Q U n) (trapStep W U M) g := by
    have := (abs_le.1 h1).1
    linarith
  obtain ⟨y, hy⟩ := exists_ne_zero_of_integral_ne_zero hpos.ne'
  have hy1 : trapStep Q U n y ≠ 0 := left_ne_zero_of_mul hy
  have hy2 : trapStep W U M (y⁻¹ * g) ≠ 0 := right_ne_zero_of_mul hy
  have hmem : y * (y⁻¹ * g) ∈ U ^ 2 * U ^ 2 := Set.mul_mem_mul (hψsupp y hy1) (hηsupp _ hy2)
  rw [mul_inv_cancel_left, ← pow_add] at hmem
  exact hmem

end Bost.LieQuotient
