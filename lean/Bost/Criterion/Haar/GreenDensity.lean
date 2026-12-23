module

public import Bost.Criterion.Haar.GreenOperators
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import Mathlib.Topology.PartitionOfUnity
public import Mathlib.Analysis.CStarAlgebra.ApproximateUnit
public import Mathlib.Topology.UrysohnsLemma

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure ContinuousLinearMap Set Function Filter
open scoped CompactlySupported BoundedContinuousFunction ENNReal InnerProductSpace Pointwise Topology
  CStarAlgebra

namespace Bost.Criterion.Haar.Green

open LocallyCompact Lafforgue.Dirac Analytic TopSide KK

universe u v

theorem exists_sum_smul_close {X E : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [NormedAddCommGroup E] [NormedSpace ℂ E] (F : C(X, E)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (s : Finset X) (k : s → C(X, ℂ)) (c : s → E), ∀ x, ‖F x - ∑ i, k i x • c i‖ ≤ ε := by
  have ho (y : X) : IsOpen {x | ‖F x - F y‖ < ε} :=
    isOpen_lt (F.continuous.sub continuous_const).norm continuous_const
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun y => {x | ‖F x - F y‖ < ε}) ho
    fun x _ => mem_iUnion.mpr ⟨x, by
      change ‖F x - F x‖ < ε
      rwa [sub_self, norm_zero]⟩
  obtain ⟨p, hp⟩ := PartitionOfUnity.exists_isSubordinate_of_locallyFinite (X := X) isClosed_univ
    (fun i : s => {x | ‖F x - F i‖ < ε}) (fun i => ho i) (locallyFinite_of_finite _) fun x hx => by
      obtain ⟨y, hy, hm⟩ := mem_iUnion₂.mp (hs hx)
      exact mem_iUnion.mpr ⟨⟨y, hy⟩, hm⟩
  refine ⟨s, fun i => ⟨fun x => ((p i x : ℝ) : ℂ), Complex.continuous_ofReal.comp (p i).continuous⟩,
    fun i => F i, fun x => ?_⟩
  have h1 : ∑ i, p i x = 1 := by
    rw [← finsum_eq_sum_of_fintype]
    exact p.sum_eq_one (mem_univ x)
  have he : F x - ∑ i, ((p i x : ℝ) : ℂ) • F i = ∑ i, ((p i x : ℝ) : ℂ) • (F x - F i) := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, ← Complex.ofReal_sum, h1,
      Complex.ofReal_one, one_smul]
  change ‖F x - ∑ i, ((p i x : ℝ) : ℂ) • F i‖ ≤ ε
  rw [he]
  calc
    _ ≤ ∑ i, p i x * ε := by
      refine norm_sum_le_of_le _ fun i _ => ?_
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (p.nonneg i x)]
      by_cases h : p i x = 0
      · rw [h, zero_mul, zero_mul]
      · exact mul_le_mul_of_nonneg_left (hp i (subset_tsupport _ h)).le (p.nonneg i x)
    _ = ε := by rw [← Finset.sum_mul, h1, one_mul]

theorem exists_approximateUnit_close {D : Type*} [NonUnitalCStarAlgebra D] {K : Set D}
    (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) : ∃ e : D, ∀ x ∈ K, ‖e * x - x‖ ≤ ε := by
  let : PartialOrder D := CStarAlgebra.spectralOrder D
  let : StarOrderedRing D := CStarAlgebra.spectralOrderedRing D
  have hu := CStarAlgebra.increasingApproximateUnit D
  have := hu.neBot
  obtain ⟨t, -, ht, hcover⟩ := finite_cover_balls_of_compact hK (show 0 < ε / 3 by positivity)
  have h : ∀ᶠ e in CStarAlgebra.approximateUnit D, ‖e‖ ≤ 1 ∧ ∀ y ∈ t, ‖e * y - y‖ < ε / 3 := by
    refine Filter.Eventually.and hu.eventually_norm ((eventually_all_finite ht).mpr fun y _ => ?_)
    have hy := Metric.tendsto_nhds.mp (hu.tendsto_mul_right y) (ε / 3) (by positivity)
    simpa only [dist_eq_norm] using hy
  obtain ⟨e, he, hy⟩ := h.exists
  refine ⟨e, fun x hx => ?_⟩
  obtain ⟨y, hyt, hxy⟩ := mem_iUnion₂.mp (hcover hx)
  rw [Metric.mem_ball, dist_eq_norm] at hxy
  have h1 : ‖e * (x - y)‖ ≤ ε / 3 :=
    (norm_mul_le _ _).trans ((mul_le_mul he hxy.le (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
  calc
    _ = ‖e * (x - y) + (e * y - y) + (y - x)‖ := by
      congr 1
      rw [mul_sub]
      abel
    _ ≤ ‖e * (x - y)‖ + ‖e * y - y‖ + ‖y - x‖ := norm_add₃_le
    _ ≤ ε / 3 + ε / 3 + ε / 3 := by
      refine add_le_add (add_le_add h1 (hy y hyt).le) ?_
      rw [norm_sub_rev]
      exact hxy.le
    _ = ε := by ring

theorem exists_sum_mul_close {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    {A B : Set X} [CompactSpace A] [CompactSpace B] (k : C(A × B, ℂ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ g ∈ Submodule.span ℂ (range fun ab : C(X, ℂ) × C(X, ℂ) =>
      (ab.1.comp ((ContinuousMap.restrict A (ContinuousMap.id X)).comp ContinuousMap.fst) :
        C(A × B, ℂ)) *
      ab.2.comp ((ContinuousMap.restrict B (ContinuousMap.id X)).comp ContinuousMap.snd)),
      ‖k - g‖ < ε := by
  set f₁ : C(A × B, X) := (ContinuousMap.restrict A (ContinuousMap.id X)).comp ContinuousMap.fst
  set f₂ : C(A × B, X) := (ContinuousMap.restrict B (ContinuousMap.id X)).comp ContinuousMap.snd
  set E : Set C(A × B, ℂ) := range fun ab : C(X, ℂ) × C(X, ℂ) => ab.1.comp f₁ * ab.2.comp f₂ with hE
  have hmul : ∀ a ∈ E, ∀ b ∈ E, a * b ∈ E := by
    rintro _ ⟨⟨a, b⟩, rfl⟩ _ ⟨⟨c, d⟩, rfl⟩
    exact ⟨(a * c, b * d), ContinuousMap.ext fun p => by
      change a (f₁ p) * c (f₁ p) * (b (f₂ p) * d (f₂ p)) =
        a (f₁ p) * b (f₂ p) * (c (f₁ p) * d (f₂ p))
      ring⟩
  have h1 : (1 : C(A × B, ℂ)) ∈ E := ⟨(1, 1), ContinuousMap.ext fun p => by
    change (1 : ℂ) * 1 = 1
    rw [one_mul]⟩
  let S : StarSubalgebra ℂ C(A × B, ℂ) :=
    { carrier := Submodule.span ℂ E
      mul_mem' := fun {a b} ha hb => by
        have h : Submodule.span ℂ E * Submodule.span ℂ E ≤ Submodule.span ℂ E := by
          rw [Submodule.span_mul_span]
          refine Submodule.span_mono ?_
          rintro _ ⟨x, hx, y, hy, rfl⟩
          exact hmul x hx y hy
        exact h (Submodule.mul_mem_mul ha hb)
      add_mem' := fun ha hb => add_mem ha hb
      algebraMap_mem' := fun r => by
        rw [Algebra.algebraMap_eq_smul_one]
        exact Submodule.smul_mem _ r (Submodule.subset_span h1)
      star_mem' := fun {a} ha => by
        refine Submodule.span_induction (p := fun x _ => star x ∈ Submodule.span ℂ E)
          ?_ ?_ ?_ ?_ ha
        · rintro _ ⟨⟨a, b⟩, rfl⟩
          exact Submodule.subset_span ⟨(star a, star b), ContinuousMap.ext fun p => by
            change star (a (f₁ p)) * star (b (f₂ p)) = star (a (f₁ p) * b (f₂ p))
            rw [star_mul']⟩
        · rw [star_zero]
          exact zero_mem _
        · intro x y _ _ hx hy
          rw [star_add]
          exact add_mem hx hy
        · intro r x _ hx
          rw [star_smul]
          exact Submodule.smul_mem _ _ hx }
  have hS : S.SeparatesPoints := by
    intro p q hpq
    have hsep : ∀ x y : X, x ≠ y → ∃ a : C(X, ℂ), a x ≠ a y := by
      intro x y hxy
      obtain ⟨g, hgx, hgy, -, -⟩ := exists_continuous_one_zero_of_isCompact
        (isCompact_singleton (x := x)) (isClosed_singleton (x := y))
        (disjoint_singleton.mpr hxy)
      refine ⟨⟨fun z => (g z : ℂ), Complex.continuous_ofReal.comp g.continuous⟩, ?_⟩
      change (g x : ℂ) ≠ (g y : ℂ)
      rw [hgx rfl, hgy rfl]
      simp
    have hor : p.1 ≠ q.1 ∨ p.2 ≠ q.2 := by
      by_contra! h
      exact hpq (Prod.ext h.1 h.2)
    rcases hor with h | h
    · obtain ⟨a, ha⟩ := hsep p.1 q.1 fun h' => h (Subtype.ext h')
      refine ⟨_, ⟨a.comp f₁ * (1 : C(X, ℂ)).comp f₂,
        Submodule.subset_span ⟨(a, 1), rfl⟩, rfl⟩, ?_⟩
      change a (f₁ p) * 1 ≠ a (f₁ q) * 1
      rwa [mul_one, mul_one]
    · obtain ⟨b, hb⟩ := hsep p.2 q.2 fun h' => h (Subtype.ext h')
      refine ⟨_, ⟨(1 : C(X, ℂ)).comp f₁ * b.comp f₂,
        Submodule.subset_span ⟨(1, b), rfl⟩, rfl⟩, ?_⟩
      change 1 * b (f₂ p) ≠ 1 * b (f₂ q)
      rwa [one_mul, one_mul]
  have hk : k ∈ closure (S : Set C(A × B, ℂ)) := by
    have h := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints S hS
    change k ∈ S.topologicalClosure
    rw [h]
    exact StarSubalgebra.mem_top
  obtain ⟨g, hg, h⟩ := Metric.mem_closure_iff.mp hk ε hε
  exact ⟨g, hg, by rwa [← dist_eq_norm]⟩

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ]
  (L : Subgroup G) [CompactSpace L]

local instance densityCountableSubgroup : SecondCountableTopology L :=
  TopologicalSpace.Subtype.secondCountableTopology (L : Set G)

variable [MeasurableSpace L] [BorelSpace L] (ν : Measure L) [IsHaarMeasure ν] [IsProbabilityMeasure ν]
  {D : Type u} [NonUnitalCStarAlgebra D] (β : IsometricAction ℂ L D) [β.PreservesStar]
  [β.StronglyContinuous]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (π : D →⋆ₙₐ[ℂ] (H →L[ℂ] H))

def scalarVector (u : C_c(G, ℂ)) (d : D) : C_c(G, D) where
  toFun x := u x • d
  continuous_toFun := u.continuous.smul continuous_const
  hasCompactSupport' := u.hasCompactSupport.smul_right

omit [Group G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
@[simp] theorem scalarVector_apply (u : C_c(G, ℂ)) (d : D) (x : G) : scalarVector u d x = u x • d := rfl

omit [IsTopologicalGroup G] [SecondCountableTopology G] [InnerRegular μ] in
theorem exists_bump {V : Set G} (hV : V ∈ 𝓝 (1 : G)) :
    ∃ u : C(G, ℝ), HasCompactSupport u ∧ (∀ x, 0 ≤ u x) ∧ (∀ x, u x ≠ 0 → x ∈ V) ∧
      ∫ x, u x ∂μ = 1 := by
  obtain ⟨W, hWV, hW, h1⟩ := mem_nhds_iff.mp hV
  obtain ⟨f, hf1, hf0, hfs, hf⟩ := exists_continuous_one_zero_of_isCompact
    (isCompact_singleton (x := (1 : G))) hW.isClosed_compl
    (disjoint_compl_right_iff_subset.mpr (singleton_subset_iff.mpr h1))
  have hpos : 0 < ∫ x, f x ∂μ :=
    f.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero hfs (fun x => (hf x).1)
      (x := 1) (by rw [hf1 rfl]; exact one_ne_zero)
  refine ⟨(∫ x, f x ∂μ)⁻¹ • f, hfs.smul_left, fun x => ?_, fun x hx => ?_, ?_⟩
  · exact mul_nonneg (inv_nonneg.mpr hpos.le) (hf x).1
  · by_contra h
    refine hx ?_
    change (∫ x, f x ∂μ)⁻¹ * f x = 0
    rw [hf0 fun hw => h (hWV hw), Pi.zero_apply, mul_zero]
  · change ∫ x, (∫ y, f y ∂μ)⁻¹ * f x ∂μ = 1
    rw [integral_const_mul, inv_mul_cancel₀ hpos.ne']

def pairingSpan : Submodule ℂ C(L, D) :=
  Submodule.span ℂ (range fun p : C_c(G, D) × C_c(G, D) => pairing μ L β p.1 p.2)

include β in
omit [MeasurableSpace ↥L] [BorelSpace ↥L] [β.PreservesStar] [InnerRegular μ] in
theorem mem_closure_pairing_scalar (k : C(L, ℂ)) (d c : D) :
    (⟨fun l => k l • (star d * β l c), k.continuous.smul (continuous_const.mul
      (IsometricAction.StronglyContinuous.continuous_orbit (α := β) c))⟩ : C(L, D)) ∈
      (pairingSpan μ L β).topologicalClosure := by
  obtain ⟨k', hk'⟩ := ContinuousMap.exists_restrict_eq (isCompact_subgroupSet L).isClosed k
  obtain ⟨χ, hχ1, -, hχs, -⟩ := exists_continuous_one_zero_of_isCompact (isCompact_subgroupSet L)
    (t := ∅) isClosed_empty (disjoint_empty _)
  let ψ : C_c(G, ℂ) :=
    { toFun := fun x => (χ x : ℂ) * k' x
      continuous_toFun := (Complex.continuous_ofReal.comp χ.continuous).mul k'.continuous
      hasCompactSupport' := (hχs.comp_left Complex.ofReal_zero).mul_right }
  have hψ (l : L) : ψ (l : G) = k l := by
    change (χ (l : G) : ℂ) * k' (l : G) = k l
    rw [hχ1 l.property, Pi.one_apply, Complex.ofReal_one, one_mul]
    exact DFunLike.congr_fun hk' l
  refine Metric.mem_closure_iff.mpr fun ε hε => ?_
  set δ : ℝ := ε / (‖d‖ * ‖c‖ + 1) / 2 with hδ
  have hδ0 : 0 < δ := by positivity
  have hV : {x : G | ∀ l ∈ (L : Set G), ‖ψ (x * l) - ψ l‖ < δ} ∈ 𝓝 (1 : G) := by
    refine (isCompact_subgroupSet L).eventually_forall_of_forall_eventually fun l _ => ?_
    have hc : Continuous fun p : G × G => ‖ψ (p.1 * p.2) - ψ p.2‖ :=
      ((ψ.continuous.comp (continuous_fst.mul continuous_snd)).sub
        (ψ.continuous.comp continuous_snd)).norm
    refine (hc.continuousAt (x := (1, l))).eventually (gt_mem_nhds ?_)
    simpa only [one_mul, sub_self, norm_zero] using hδ0
  obtain ⟨u, hus, hu0, huV, hu1⟩ := exists_bump μ hV
  let u' : C_c(G, ℂ) :=
    { toFun := fun x => (u x : ℂ)
      continuous_toFun := Complex.continuous_ofReal.comp u.continuous
      hasCompactSupport' := hus.comp_left Complex.ofReal_zero }
  refine ⟨pairing μ L β (scalarVector u' d) (scalarVector ψ c),
    Submodule.subset_span ⟨(_, _), rfl⟩, ?_⟩
  refine lt_of_le_of_lt ((ContinuousMap.dist_le (C := δ * (‖d‖ * ‖c‖)) (by positivity)).mpr
    fun l => ?_) ?_
  · change dist (k l • (star d * β l c))
      (∫ x, star ((u x : ℂ) • d) * β l (ψ (x * l) • c) ∂μ) ≤ _
    have he : (fun x => star ((u x : ℂ) • d) * β l (ψ (x * l) • c)) =
        fun x => ((u x : ℂ) * ψ (x * l)) • (star d * β l c) := by
      funext x
      rw [star_smul, Complex.star_def, Complex.conj_ofReal, β.map_smul, smul_mul_smul_comm]
    have hi : Integrable (fun x => (u x : ℂ) * ψ (x * l)) μ := by
      refine Continuous.integrable_of_hasCompactSupport
        ((Complex.continuous_ofReal.comp u.continuous).mul
          (ψ.continuous.comp (continuous_mul_const _))) ?_
      exact (hus.comp_left Complex.ofReal_zero).mul_right
    have hui : Integrable (fun x => u x) μ := u.continuous.integrable_of_hasCompactSupport hus
    have hk : k l = ∫ x, (u x : ℂ) * ψ (l : G) ∂μ := by
      rw [integral_mul_const, integral_complex_ofReal, hu1, Complex.ofReal_one, one_mul, hψ]
    rw [he, integral_smul_const, dist_eq_norm, ← sub_smul, norm_smul]
    have hsub : ‖k l - ∫ x, (u x : ℂ) * ψ (x * l) ∂μ‖ ≤ δ := by
      rw [hk, ← integral_sub ?_ hi]
      swap
      · exact Integrable.mul_const hui.ofReal _
      calc
        _ ≤ ∫ x, u x * δ ∂μ := by
          refine norm_integral_le_of_norm_le (hui.mul_const δ) (ae_of_all _ fun x => ?_)
          rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hu0 x)]
          by_cases hx : u x = 0
          · rw [hx, zero_mul, zero_mul]
          · refine mul_le_mul_of_nonneg_left ?_ (hu0 x)
            rw [norm_sub_rev]
            exact (huV x hx l l.property).le
        _ = δ := by rw [integral_mul_const, hu1, one_mul]
    refine mul_le_mul hsub ?_ (norm_nonneg _) hδ0.le
    refine (norm_mul_le _ _).trans (mul_le_mul ?_ ?_ (norm_nonneg _) (norm_nonneg _))
    · exact (norm_star d).le
    · exact (β.norm_apply l c).le
  · have h0 : (0 : ℝ) ≤ ‖d‖ * ‖c‖ := by positivity
    rw [hδ, div_div, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith

include β in
omit [MeasurableSpace ↥L] [BorelSpace ↥L] [β.PreservesStar] [InnerRegular μ] in
theorem pairingSpan_dense : (pairingSpan μ L β).topologicalClosure = ⊤ := by
  have h₁ (k : C(L, ℂ)) (c : D) :
      (⟨fun l => k l • β l c, k.continuous.smul
        (IsometricAction.StronglyContinuous.continuous_orbit (α := β) c)⟩ : C(L, D)) ∈
        (pairingSpan μ L β).topologicalClosure := by
    have hcl : IsClosed ((pairingSpan μ L β).topologicalClosure : Set C(L, D)) :=
      Submodule.isClosed_topologicalClosure _
    refine hcl.closure_subset (Metric.mem_closure_iff.mpr fun ε hε => ?_)
    have hS : IsCompact (range fun l : L => β l c) :=
      isCompact_range (IsometricAction.StronglyContinuous.continuous_orbit (α := β) c)
    set δ : ℝ := ε / (‖k‖ + 1) / 2 with hδ
    have hδ0 : 0 < δ := by positivity
    obtain ⟨e, he⟩ := exists_approximateUnit_close hS hδ0
    refine ⟨_, mem_closure_pairing_scalar μ L β k (star e) c, ?_⟩
    refine lt_of_le_of_lt ((ContinuousMap.dist_le (C := ‖k‖ * δ) (by positivity)).mpr
      fun l => ?_) ?_
    · change dist (k l • β l c) (k l • (star (star e) * β l c)) ≤ _
      rw [star_star, dist_eq_norm, ← smul_sub, norm_smul, norm_sub_rev]
      exact mul_le_mul (k.norm_coe_le_norm l) (he _ ⟨l, rfl⟩) (norm_nonneg _) (norm_nonneg _)
    · have h0 : (0 : ℝ) ≤ ‖k‖ := norm_nonneg _
      rw [hδ, div_div, ← mul_div_assoc, div_lt_iff₀ (by positivity)]
      nlinarith
  refine eq_top_iff.mpr fun F _ => ?_
  have hcl : IsClosed ((pairingSpan μ L β).topologicalClosure : Set C(L, D)) :=
    Submodule.isClosed_topologicalClosure _
  refine hcl.closure_subset (Metric.mem_closure_iff.mpr fun ε hε => ?_)
  let F' : C(L, D) := ⟨fun l => β l⁻¹ (F l), continuous_actionComp L β continuous_inv F.continuous⟩
  obtain ⟨s, k, c, h⟩ := exists_sum_smul_close F' (half_pos hε)
  refine ⟨∑ i, ⟨fun l => k i l • β l (c i), (k i).continuous.smul
    (IsometricAction.StronglyContinuous.continuous_orbit (α := β) (c i))⟩,
    sum_mem fun i _ => h₁ (k i) (c i), ?_⟩
  refine lt_of_le_of_lt ((ContinuousMap.dist_le (half_pos hε).le).mpr fun l => ?_)
    (half_lt_self hε)
  rw [ContinuousMap.sum_apply, dist_eq_norm]
  have he : F l - ∑ i, k i l • β l (c i) = β l (F' l - ∑ i, k i l • c i) := by
    rw [map_sub, _root_.map_sum]
    congr 1
    · change F l = β l (β l⁻¹ (F l))
      rw [← β.mul_apply, mul_inv_cancel, β.one_apply]
    · exact Finset.sum_congr rfl fun i _ => (β.map_smul _ _ _).symm
  change ‖F l - ∑ i, k i l • β l (c i)‖ ≤ ε / 2
  rw [he, β.norm_apply]
  exact h l

def baseSpan : Submodule ℂ (Lp H 2 ν →L[ℂ] Lp H 2 ν) :=
  Submodule.span ℂ (range fun p : C_c(G, D) × C_c(G, D) =>
    (adjoint (creation μ L ν β π p.1)).comp (creation μ L ν β π p.2))

omit [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G] [β.PreservesStar] in
theorem norm_baseElement_le (f : C(L, D)) : ‖baseElement L ν β f‖ ≤ ‖f‖ := by
  rw [HaarCrossedProduct.norm_eq]
  have hae : (baseElement L ν β f : L → D) =ᵐ[ν] f := HaarCrossedProduct.coe_ofIntegrable _ _
  calc
    _ = ∫ l, ‖f l‖ ∂ν := integral_congr_ae (hae.fun_comp norm)
    _ ≤ ∫ _ : L, ‖f‖ ∂ν := integral_mono
      (f.continuous.norm.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (integrable_const _) fun l => f.norm_coe_le_norm l
    _ = _ := by rw [integral_const, probReal_univ, one_smul]

def baseLinear : C(L, D) →L[ℂ] (Lp H 2 ν →L[ℂ] Lp H 2 ν) :=
  LinearMap.mkContinuous
    { toFun := fun f => baseIntegrated L ν β π (baseElement L ν β f)
      map_add' := fun f g => by
        have h : baseElement L ν β (f + g) = baseElement L ν β f + baseElement L ν β g := by
          refine HaarCrossedProduct.ext ?_
          filter_upwards [HaarCrossedProduct.coe_add (baseElement L ν β f) (baseElement L ν β g),
            HaarCrossedProduct.coe_ofIntegrable (α := β) (μ := ν) (f + g : C(L, D))
              ((f + g).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
            HaarCrossedProduct.coe_ofIntegrable (α := β) (μ := ν) f
              (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
            HaarCrossedProduct.coe_ofIntegrable (α := β) (μ := ν) g
              (g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
            with x h₀ h₁ h₂ h₃
          rw [h₀, Pi.add_apply]
          exact h₁.trans (congrArg₂ (· + ·) h₂.symm h₃.symm)
        rw [h, map_add]
      map_smul' := fun r f => by
        have h : baseElement L ν β (r • f) = r • baseElement L ν β f := by
          refine HaarCrossedProduct.ext ?_
          filter_upwards [HaarCrossedProduct.coe_smul r (baseElement L ν β f),
            HaarCrossedProduct.coe_ofIntegrable (α := β) (μ := ν) (r • f : C(L, D))
              ((r • f).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
            HaarCrossedProduct.coe_ofIntegrable (α := β) (μ := ν) f
              (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
            with x h₀ h₁ h₂
          rw [h₀, Pi.smul_apply]
          exact h₁.trans (congrArg (r • ·) h₂.symm)
        rw [h, map_smul, RingHom.id_apply] }
    1 fun f => by
      rw [one_mul]
      exact ((baseCovariant L ν β π).integratedHaarAlgHom_norm_le ν _).trans
        (norm_baseElement_le L ν β f)

omit [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G] [β.PreservesStar] in
theorem baseLinear_apply (f : C(L, D)) :
    baseLinear L ν β π f = baseIntegrated L ν β π (baseElement L ν β f) := rfl

omit [InnerRegular μ] in
theorem baseIntegrated_mem_closure [InnerRegular μ] (f : C(L, D)) :
    baseIntegrated L ν β π (baseElement L ν β f) ∈ (baseSpan μ L ν β π).topologicalClosure := by
  have h : (pairingSpan μ L β).map (baseLinear L ν β π).toLinearMap ≤ baseSpan μ L ν β π := by
    rw [pairingSpan, Submodule.map_span]
    refine Submodule.span_mono ?_
    rintro _ ⟨_, ⟨p, rfl⟩, rfl⟩
    exact ⟨p, adjoint_creation_comp_creation μ L ν β π p.1 p.2⟩
  have hf : f ∈ closure (pairingSpan μ L β : Set C(L, D)) := by
    change f ∈ (pairingSpan μ L β).topologicalClosure
    rw [pairingSpan_dense]
    exact Submodule.mem_top
  change baseLinear L ν β π f ∈ closure (baseSpan μ L ν β π : Set (Lp H 2 ν →L[ℂ] Lp H 2 ν))
  exact map_mem_closure (baseLinear L ν β π).continuous hf fun x hx => h ⟨x, hx, rfl⟩

def averaged (M : C_c(G × G, D)) : HaarCrossedProduct (inducedAction L β) μ :=
  inducedElement μ L β (sectionKernel μ (average (L := L) ν β M))

omit [μ.InnerRegular] in
theorem averaged_add (M N : C_c(G × G, D)) :
    averaged μ L ν β (M + N) = averaged μ L ν β M + averaged μ L ν β N := by
  have hi (M : C_c(G × G, D)) (p : G × G) :
      Integrable (fun m : L => β m (M (p.1 * m, p.2 * m))) ν :=
    (continuous_actionComp L β continuous_id (M.continuous.comp
      ((continuous_const.mul continuous_subtype_val).prodMk
        (continuous_const.mul continuous_subtype_val)))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hv (g x : G) : sectionValue (average (L := L) ν β (M + N)) g x =
      sectionValue (average (L := L) ν β M) g x + sectionValue (average (L := L) ν β N) g x := by
    unfold sectionValue
    rw [← smul_add]
    congr 1
    change averageValue ν β (M + N) _ = averageValue ν β M _ + averageValue ν β N _
    unfold averageValue
    rw [← integral_add (hi M _) (hi N _)]
    exact integral_congr_ae (ae_of_all _ fun m => map_add (β m) _ _)
  refine HaarCrossedProduct.ext ?_
  filter_upwards [HaarCrossedProduct.coe_add (averaged μ L ν β M) (averaged μ L ν β N),
    HaarCrossedProduct.coe_ofIntegrable (α := inducedAction L β) (μ := μ)
      (sectionKernel μ (average (L := L) ν β (M + N)))
      ((sectionKernel μ (average (L := L) ν β (M + N))).continuous.integrable_of_hasCompactSupport
        (sectionKernel μ (average (L := L) ν β (M + N))).hasCompactSupport),
    HaarCrossedProduct.coe_ofIntegrable (α := inducedAction L β) (μ := μ)
      (sectionKernel μ (average (L := L) ν β M))
      ((sectionKernel μ (average (L := L) ν β M)).continuous.integrable_of_hasCompactSupport
        (sectionKernel μ (average (L := L) ν β M)).hasCompactSupport),
    HaarCrossedProduct.coe_ofIntegrable (α := inducedAction L β) (μ := μ)
      (sectionKernel μ (average (L := L) ν β N))
      ((sectionKernel μ (average (L := L) ν β N)).continuous.integrable_of_hasCompactSupport
        (sectionKernel μ (average (L := L) ν β N)).hasCompactSupport)] with g h₀ h₁ h₂ h₃
  rw [h₀, Pi.add_apply]
  refine h₁.trans (Eq.trans ?_ (congrArg₂ (· + ·) h₂.symm h₃.symm))
  exact Subtype.ext (BoundedContinuousFunction.ext fun x => hv g x)

omit [μ.InnerRegular] in
theorem averaged_smul (r : ℂ) (M : C_c(G × G, D)) :
    averaged μ L ν β (r • M) = r • averaged μ L ν β M := by
  have hv (g x : G) : sectionValue (average (L := L) ν β (r • M)) g x =
      r • sectionValue (average (L := L) ν β M) g x := by
    unfold sectionValue
    rw [smul_comm r]
    congr 1
    change averageValue ν β (r • M) _ = r • averageValue ν β M _
    unfold averageValue
    rw [← integral_smul]
    exact integral_congr_ae (ae_of_all _ fun m => β.map_smul m r _)
  refine HaarCrossedProduct.ext ?_
  filter_upwards [HaarCrossedProduct.coe_smul r (averaged μ L ν β M),
    HaarCrossedProduct.coe_ofIntegrable (α := inducedAction L β) (μ := μ)
      (sectionKernel μ (average (L := L) ν β (r • M)))
      ((sectionKernel μ (average (L := L) ν β (r • M))).continuous.integrable_of_hasCompactSupport
        (sectionKernel μ (average (L := L) ν β (r • M))).hasCompactSupport),
    HaarCrossedProduct.coe_ofIntegrable (α := inducedAction L β) (μ := μ)
      (sectionKernel μ (average (L := L) ν β M))
      ((sectionKernel μ (average (L := L) ν β M)).continuous.integrable_of_hasCompactSupport
        (sectionKernel μ (average (L := L) ν β M)).hasCompactSupport)] with g h₀ h₁ h₂
  rw [h₀, Pi.smul_apply]
  refine h₁.trans (Eq.trans ?_ (congrArg (r • ·) h₂.symm))
  exact Subtype.ext (BoundedContinuousFunction.ext fun x => hv g x)

def sectionOperator : C_c(G × G, D) →ₗ[ℂ] (Lp H 2 μ →L[ℂ] Lp H 2 μ) where
  toFun M := inducedIntegrated μ L β π (averaged μ L ν β M)
  map_add' M N := by rw [averaged_add, map_add]
  map_smul' r M := by rw [averaged_smul, map_smul, RingHom.id_apply]

def inducedSpan : Submodule ℂ (Lp H 2 μ →L[ℂ] Lp H 2 μ) :=
  Submodule.span ℂ (range fun p : C_c(G, D) × C_c(G, D) =>
    (creation μ L ν β π p.1).comp (adjoint (creation μ L ν β π p.2)))

theorem sectionOperator_outer (ξ η : C_c(G, D)) :
    sectionOperator μ L ν β π (outerKernel ξ η) =
      (creation μ L ν β π ξ).comp (adjoint (creation μ L ν β π η)) :=
  (creation_comp_adjoint_creation (μ := μ) (L := L) ν β π ξ η).symm

omit [μ.InnerRegular] in
theorem exists_sectionOperator_bound {W₁ W₂ : Set G} (h₁ : IsCompact W₁) (h₂ : IsCompact W₂) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (M : C_c(G × G, D)) (r : ℝ), tsupport M ⊆ W₁ ×ˢ W₂ → (∀ p, ‖M p‖ ≤ r) →
      ‖sectionOperator μ L ν β π M‖ ≤ C * r := by
  set T : Set (G × G) := (fun q : (G × G) × L => (q.1.1 * (q.2 : G)⁻¹, q.1.2 * (q.2 : G)⁻¹)) ''
    ((W₁ ×ˢ W₂) ×ˢ univ) with hT
  have hTc : IsCompact T := by
    refine ((h₁.prod h₂).prod isCompact_univ).image ?_
    exact ((continuous_fst.comp continuous_fst).mul
      (continuous_subtype_val.comp continuous_snd).inv).prodMk
      ((continuous_snd.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd).inv)
  set T₁ : Set G := Prod.fst '' T with hT₁
  set T₂ : Set G := Prod.snd '' T with hT₂
  have hT₁c : IsCompact T₁ := hTc.image continuous_fst
  have hT₂c : IsCompact T₂ := hTc.image continuous_snd
  set S : Set G := T₁ * T₂⁻¹ with hS
  have hSc : IsCompact S := hT₁c.mul hT₂c.inv
  obtain ⟨Δ, hΔ⟩ := hT₂c.exists_bound_of_continuousOn
    (continuous_modularFunction_haar μ).continuousOn
  have hΔ' : ∀ x ∈ T₂, ‖modularFunction x‖ ≤ max Δ 0 := fun x hx =>
    (hΔ x hx).trans (le_max_left _ _)
  refine ⟨μ.real S * max Δ 0, mul_nonneg measureReal_nonneg (le_max_right _ _), ?_⟩
  intro M r hM hr
  have hr0 : 0 ≤ r := (norm_nonneg _).trans (hr (1, 1))
  have hav (p : G × G) : ‖averageValue ν β M p‖ ≤ r := by
    refine (norm_integral_le_of_norm_le_const (C := r) (ae_of_all _ fun m => ?_)).trans
      (by rw [probReal_univ, mul_one])
    exact (β.norm_apply _ _).le.trans (hr _)
  have hz (p : G × G) (hp : p ∉ T) : averageValue ν β M p = 0 :=
    averageValue_eq_zero (L := L) ν β M hM hp
  have hsv (g x : G) : ‖sectionValue (average (L := L) ν β M) g x‖ ≤
      S.indicator (fun _ => max Δ 0 * r) g := by
    by_cases h : (x, g⁻¹ * x) ∈ T
    · have hg : g ∈ S := by
        refine ⟨x, ⟨_, h, rfl⟩, (g⁻¹ * x)⁻¹, ?_, by group⟩
        rw [Set.mem_inv, inv_inv]
        exact ⟨_, h, rfl⟩
      rw [indicator_of_mem hg]
      unfold sectionValue
      rw [norm_smul, Complex.norm_real]
      exact mul_le_mul (hΔ' _ ⟨_, h, rfl⟩) (hav _) (norm_nonneg _) (le_max_right _ _)
    · have h0 : sectionValue (average (L := L) ν β M) g x = 0 := by
        unfold sectionValue
        rw [show (average (L := L) ν β M).val (x, g⁻¹ * x) = 0 from hz _ h, smul_zero]
      rw [h0, norm_zero]
      exact indicator_nonneg (fun _ _ => mul_nonneg (le_max_right _ _) hr0) _
  have hn (g : G) : ‖sectionElement μ (average (L := L) ν β M) g‖ ≤
      S.indicator (fun _ => max Δ 0 * r) g := by
    change ‖(sectionElement μ (average (L := L) ν β M) g).val‖ ≤ _
    refine (BoundedContinuousFunction.norm_le
      (indicator_nonneg (fun _ _ => mul_nonneg (le_max_right _ _) hr0) _)).mpr fun x => ?_
    exact hsv g x
  refine ((inducedCovariant μ L β π).integratedHaarAlgHom_norm_le μ _).trans ?_
  rw [HaarCrossedProduct.norm_eq]
  have hae : (averaged μ L ν β M : G → Induced L β) =ᵐ[μ]
      sectionKernel μ (average (L := L) ν β M) :=
    HaarCrossedProduct.coe_ofIntegrable (α := inducedAction L β) (μ := μ) _
      ((sectionKernel μ (average (L := L) ν β M)).continuous.integrable_of_hasCompactSupport
        (sectionKernel μ (average (L := L) ν β M)).hasCompactSupport)
  have hi : Integrable (S.indicator fun _ => max Δ 0 * r) μ :=
    (integrableOn_const hSc.measure_lt_top.ne).integrable_indicator hSc.measurableSet
  calc
    _ = ∫ g, ‖sectionElement μ (average (L := L) ν β M) g‖ ∂μ :=
      integral_congr_ae (hae.fun_comp norm)
    _ ≤ ∫ g, S.indicator (fun _ => max Δ 0 * r) g ∂μ := integral_mono
      ((sectionKernel μ (average (L := L) ν β M)).continuous.integrable_of_hasCompactSupport
        (sectionKernel μ (average (L := L) ν β M)).hasCompactSupport).norm hi hn
    _ = _ := by rw [integral_indicator_const _ hSc.measurableSet, smul_eq_mul, mul_assoc]

def cutKernel (θ₁ θ₂ : C_c(G, ℂ)) (F : C(G × G, D)) : C_c(G × G, D) where
  toFun p := (θ₁ p.1 * θ₂ p.2) • F p
  continuous_toFun := ((θ₁.continuous.comp continuous_fst).mul
    (θ₂.continuous.comp continuous_snd)).smul F.continuous
  hasCompactSupport' := by
    refine HasCompactSupport.intro (θ₁.hasCompactSupport.isCompact.prod
      θ₂.hasCompactSupport.isCompact) fun p hp => ?_
    by_cases h : p.1 ∈ tsupport θ₁
    · rw [image_eq_zero_of_notMem_tsupport (f := θ₂) (fun h' => hp ⟨h, h'⟩), mul_zero, zero_smul]
    · rw [image_eq_zero_of_notMem_tsupport h, zero_mul, zero_smul]

theorem sectionOperator_mem_closure (M : C_c(G × G, D)) :
    sectionOperator μ L ν β π M ∈ (inducedSpan μ L ν β π).topologicalClosure := by
  have bump (K : Set G) (hK : IsCompact K) : ∃ (W : Set G) (θ : C_c(G, ℂ)), IsCompact W ∧
      tsupport θ ⊆ W ∧ (∀ x ∈ K, θ x = 1) ∧ ∀ x, ‖θ x‖ ≤ 1 := by
    obtain ⟨f, h1, -, hfs, hf⟩ := exists_continuous_one_zero_of_isCompact hK
      (t := ∅) isClosed_empty (disjoint_empty _)
    refine ⟨tsupport f, ⟨⟨fun x => (f x : ℂ), Complex.continuous_ofReal.comp f.continuous⟩,
      hfs.comp_left Complex.ofReal_zero⟩, hfs, ?_, fun x hx => ?_, fun x => ?_⟩
    · exact closure_mono fun x hx h => hx (by
        change (f x : ℂ) = 0
        rw [h, Complex.ofReal_zero])
    · change (f x : ℂ) = 1
      rw [h1 hx, Pi.one_apply, Complex.ofReal_one]
    · change ‖(f x : ℂ)‖ ≤ 1
      rw [Complex.norm_real, Real.norm_of_nonneg (hf x).1]
      exact (hf x).2
  obtain ⟨W₁, θ₁, hW₁, hθ₁, h11, hb₁⟩ := bump _ (M.hasCompactSupport.isCompact.image continuous_fst)
  obtain ⟨W₂, θ₂, hW₂, hθ₂, h12, hb₂⟩ := bump _ (M.hasCompactSupport.isCompact.image continuous_snd)
  obtain ⟨C, hC, hbound⟩ := exists_sectionOperator_bound μ L ν β π hW₁ hW₂
  have hsupp (F : C(G × G, D)) : tsupport (cutKernel θ₁ θ₂ F) ⊆ W₁ ×ˢ W₂ := by
    refine closure_minimal (fun p hp => ?_) (hW₁.prod hW₂).isClosed
    have h₁ : θ₁ p.1 ≠ 0 := fun h => hp (by
      change (θ₁ p.1 * θ₂ p.2) • F p = 0
      rw [h, zero_mul, zero_smul])
    have h₂ : θ₂ p.2 ≠ 0 := fun h => hp (by
      change (θ₁ p.1 * θ₂ p.2) • F p = 0
      rw [h, mul_zero, zero_smul])
    exact ⟨hθ₁ (subset_tsupport _ h₁), hθ₂ (subset_tsupport _ h₂)⟩
  have hclosed : IsClosed ((inducedSpan μ L ν β π).topologicalClosure :
      Set (Lp H 2 μ →L[ℂ] Lp H 2 μ)) := Submodule.isClosed_topologicalClosure _
  have hdiff (F F' : C(G × G, D)) (r : ℝ) (hr : ∀ p ∈ W₁ ×ˢ W₂, ‖F p - F' p‖ ≤ r) (hr0 : 0 ≤ r) :
      ‖sectionOperator μ L ν β π (cutKernel θ₁ θ₂ F) -
        sectionOperator μ L ν β π (cutKernel θ₁ θ₂ F')‖ ≤ C * r := by
    have he : cutKernel θ₁ θ₂ F - cutKernel θ₁ θ₂ F' = cutKernel θ₁ θ₂ (F - F') := by
      ext1 p
      exact (smul_sub _ _ _).symm
    rw [← map_sub, he]
    refine hbound _ r (hsupp _) fun p => ?_
    change ‖(θ₁ p.1 * θ₂ p.2) • (F p - F' p)‖ ≤ r
    by_cases hp : p ∈ W₁ ×ˢ W₂
    · rw [norm_smul, norm_mul]
      have h₁ : ‖θ₁ p.1‖ * ‖θ₂ p.2‖ ≤ 1 :=
        (mul_le_mul (hb₁ _) (hb₂ _) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
      exact (mul_le_mul h₁ (hr p hp) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    · have h0 : θ₁ p.1 * θ₂ p.2 = 0 := by
        by_cases h : p.1 ∈ W₁
        · rw [image_eq_zero_of_notMem_tsupport (f := θ₂) (fun h' => hp ⟨h, hθ₂ h'⟩), mul_zero]
        · rw [image_eq_zero_of_notMem_tsupport (f := θ₁) (fun h' => h (hθ₁ h')), zero_mul]
      rw [h0, zero_smul, norm_zero]
      exact hr0
  have happrox (F : C(G × G, D)) (hF : ∀ ε > 0, ∃ F' : C(G × G, D),
      sectionOperator μ L ν β π (cutKernel θ₁ θ₂ F') ∈ (inducedSpan μ L ν β π).topologicalClosure ∧
        ∀ p ∈ W₁ ×ˢ W₂, ‖F p - F' p‖ ≤ ε) :
      sectionOperator μ L ν β π (cutKernel θ₁ θ₂ F) ∈ (inducedSpan μ L ν β π).topologicalClosure := by
    refine hclosed.closure_subset (Metric.mem_closure_iff.mpr fun ε hε => ?_)
    have hpos : 0 < ε / (C + 1) := div_pos hε (by positivity)
    obtain ⟨F', hF', h⟩ := hF _ hpos
    refine ⟨_, hF', ?_⟩
    rw [dist_eq_norm]
    refine (hdiff F F' _ h hpos.le).trans_lt ?_
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
    nlinarith
  set E : Set C(G × G, D) := range fun abc : C(G, ℂ) × C(G, ℂ) × D =>
    (⟨fun p => (abc.1 p.1 * abc.2.1 p.2) • abc.2.2,
      ((abc.1.continuous.comp continuous_fst).mul
        (abc.2.1.continuous.comp continuous_snd)).smul continuous_const⟩ : C(G × G, D)) with hE
  have hgen (F : C(G × G, D)) (hF : F ∈ Submodule.span ℂ E) :
      sectionOperator μ L ν β π (cutKernel θ₁ θ₂ F) ∈
        (inducedSpan μ L ν β π).topologicalClosure := by
    refine Submodule.span_induction (p := fun F _ =>
      sectionOperator μ L ν β π (cutKernel θ₁ θ₂ F) ∈
        (inducedSpan μ L ν β π).topologicalClosure) ?_ ?_ ?_ ?_ hF
    · rintro _ ⟨⟨a, b, c⟩, rfl⟩
      refine happrox _ fun ε hε => ?_
      obtain ⟨A, hA⟩ := hW₁.exists_bound_of_continuousOn a.continuous.continuousOn
      obtain ⟨B, hB⟩ := hW₂.exists_bound_of_continuousOn b.continuous.continuousOn
      have hpos : 0 < ε / (max A 0 * max B 0 + 1) := div_pos hε (by positivity)
      obtain ⟨e, he⟩ := exists_approximateUnit_close (isCompact_singleton (x := c)) hpos
      refine ⟨⟨fun p => (a p.1 * b p.2) • (e * c), ((a.continuous.comp continuous_fst).mul
        (b.continuous.comp continuous_snd)).smul continuous_const⟩, ?_, fun p hp => ?_⟩
      · let ξ : C_c(G, D) := scalarVector
          ⟨⟨fun x => θ₁ x * a x, θ₁.continuous.mul a.continuous⟩, θ₁.hasCompactSupport.mul_right⟩ e
        let η : C_c(G, D) := scalarVector
          ⟨⟨fun x => star (θ₂ x * b x), (θ₂.continuous.mul b.continuous).star⟩,
            θ₂.hasCompactSupport.mul_right.comp_left (star_zero ℂ)⟩ (star c)
        have h : cutKernel θ₁ θ₂ ⟨fun p => (a p.1 * b p.2) • (e * c),
            ((a.continuous.comp continuous_fst).mul
              (b.continuous.comp continuous_snd)).smul continuous_const⟩ = outerKernel ξ η := by
          ext1 p
          change (θ₁ p.1 * θ₂ p.2) • (a p.1 * b p.2) • (e * c) =
            ((θ₁ p.1 * a p.1) • e) * star (star (θ₂ p.2 * b p.2) • star c)
          rw [star_smul, star_star, star_star, smul_mul_smul_comm, smul_smul]
          congr 1
          ring
        rw [h, sectionOperator_outer]
        exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨(ξ, η), rfl⟩)
      · change ‖(a p.1 * b p.2) • c - (a p.1 * b p.2) • (e * c)‖ ≤ ε
        rw [← smul_sub, norm_smul, norm_mul, norm_sub_rev]
        have h₁ : ‖a p.1‖ ≤ max A 0 := (hA _ hp.1).trans (le_max_left _ _)
        have h₂ : ‖b p.2‖ ≤ max B 0 := (hB _ hp.2).trans (le_max_left _ _)
        refine (mul_le_mul (mul_le_mul h₁ h₂ (norm_nonneg _) (le_max_right _ _)) (he c rfl)
          (norm_nonneg _) (mul_nonneg (le_max_right _ _) (le_max_right _ _))).trans ?_
        rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
        nlinarith
    · have h0 : cutKernel θ₁ θ₂ (0 : C(G × G, D)) = 0 := by
        ext1 p
        exact smul_zero _
      rw [h0, map_zero]
      exact zero_mem _
    · intro x y _ _ hx hy
      have h : cutKernel θ₁ θ₂ (x + y) = cutKernel θ₁ θ₂ x + cutKernel θ₁ θ₂ y := by
        ext1 p
        exact smul_add _ _ _
      rw [h, map_add]
      exact add_mem hx hy
    · intro r x _ hx
      have h : cutKernel θ₁ θ₂ (r • x) = r • cutKernel θ₁ θ₂ x := by
        ext1 p
        exact smul_comm _ _ _
      rw [h, map_smul]
      exact Submodule.smul_mem _ _ hx
  have hM : cutKernel θ₁ θ₂ (⟨M, M.continuous⟩ : C(G × G, D)) = M := by
    ext1 p
    change (θ₁ p.1 * θ₂ p.2) • M p = M p
    by_cases hp : p ∈ tsupport M
    · rw [h11 _ ⟨p, hp, rfl⟩, h12 _ ⟨p, hp, rfl⟩, one_mul, one_smul]
    · rw [image_eq_zero_of_notMem_tsupport hp, smul_zero]
  rw [← hM]
  refine happrox _ fun ε hε => ?_
  have : CompactSpace W₁ := isCompact_iff_compactSpace.mp hW₁
  have : CompactSpace W₂ := isCompact_iff_compactSpace.mp hW₂
  let incl : C(W₁ × W₂, G × G) := ⟨fun p => (p.1, p.2),
    (continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)⟩
  obtain ⟨s, k, c, h⟩ := exists_sum_smul_close
    ((⟨M, M.continuous⟩ : C(G × G, D)).comp incl) (half_pos hε)
  have hsm : (0 : ℝ) < ∑ i, ‖c i‖ + 1 := by positivity
  have hk (i : s) := exists_sum_mul_close (k i) (div_pos (half_pos hε) hsm)
  choose g hg hclose using hk
  have hext (i : s) : ∃ f : C(G × G, ℂ), (∀ p : W₁ × W₂, f (incl p) = g i p) ∧
      ∀ d : D, (⟨fun p => f p • d, f.continuous.smul continuous_const⟩ : C(G × G, D)) ∈
        Submodule.span ℂ E := by
    refine Submodule.span_induction (p := fun g _ => ∃ f : C(G × G, ℂ),
      (∀ p : W₁ × W₂, f (incl p) = g p) ∧
        ∀ d : D, (⟨fun p => f p • d, f.continuous.smul continuous_const⟩ : C(G × G, D)) ∈
          Submodule.span ℂ E) ?_ ?_ ?_ ?_ (hg i)
    · rintro _ ⟨⟨a, b⟩, rfl⟩
      refine ⟨⟨fun p => a p.1 * b p.2, (a.continuous.comp continuous_fst).mul
        (b.continuous.comp continuous_snd)⟩, fun _ => rfl, fun d => ?_⟩
      exact Submodule.subset_span ⟨(a, b, d), rfl⟩
    · refine ⟨0, fun _ => rfl, fun d => ?_⟩
      have h : (⟨fun p => (0 : C(G × G, ℂ)) p • d,
          (0 : C(G × G, ℂ)).continuous.smul continuous_const⟩ : C(G × G, D)) = 0 :=
        ContinuousMap.ext fun _ => zero_smul ℂ d
      rw [h]
      exact zero_mem _
    · rintro x y _ _ ⟨f, hf, hfs⟩ ⟨f', hf', hfs'⟩
      refine ⟨f + f', fun p => congrArg₂ (· + ·) (hf p) (hf' p), fun d => ?_⟩
      have h : (⟨fun p => (f + f') p • d, (f + f').continuous.smul continuous_const⟩ : C(G × G, D)) =
          ⟨fun p => f p • d, f.continuous.smul continuous_const⟩ +
            ⟨fun p => f' p • d, f'.continuous.smul continuous_const⟩ :=
        ContinuousMap.ext fun p => add_smul (f p) (f' p) d
      rw [h]
      exact add_mem (hfs d) (hfs' d)
    · rintro r x _ ⟨f, hf, hfs⟩
      refine ⟨r • f, fun p => congrArg (r • ·) (hf p), fun d => ?_⟩
      have h : (⟨fun p => (r • f) p • d, (r • f).continuous.smul continuous_const⟩ : C(G × G, D)) =
          r • ⟨fun p => f p • d, f.continuous.smul continuous_const⟩ :=
        ContinuousMap.ext fun p => smul_assoc r (f p) d
      rw [h]
      exact Submodule.smul_mem _ r (hfs d)
  choose f hf hfs using hext
  refine ⟨∑ i, ⟨fun p => f i p • c i, (f i).continuous.smul continuous_const⟩,
    hgen _ (sum_mem fun i _ => hfs i (c i)), fun p hp => ?_⟩
  let q : W₁ × W₂ := (⟨p.1, hp.1⟩, ⟨p.2, hp.2⟩)
  have h₁ : ‖M p - ∑ i, k i q • c i‖ ≤ ε / 2 := h q
  have h₂ : ‖∑ i, k i q • c i - ∑ i, f i p • c i‖ ≤ ε / 2 := by
    rw [← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ i, ε / 2 / (∑ i, ‖c i‖ + 1) * ‖c i‖ := by
        refine norm_sum_le_of_le _ fun i _ => ?_
        rw [← sub_smul, norm_smul]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        have he : f i p = g i q := hf i q
        rw [he]
        exact ((k i - g i).norm_coe_le_norm q).trans (hclose i).le
      _ ≤ ε / 2 := by
        rw [← Finset.mul_sum, div_mul_eq_mul_div, div_le_iff₀ hsm]
        nlinarith [half_pos hε]
  rw [ContinuousMap.sum_apply]
  change ‖M p - ∑ i, f i p • c i‖ ≤ ε
  calc
    _ ≤ ‖M p - ∑ i, k i q • c i‖ + ‖∑ i, k i q • c i - ∑ i, f i p • c i‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add h₁ h₂
    _ = ε := add_halves ε

theorem inducedIntegrated_mem_closure (Φ : C_c(G, Induced L β)) :
    inducedIntegrated μ L β π (inducedElement μ L β Φ) ∈
      (inducedSpan μ L ν β π).topologicalClosure := by
  have := isMulRightInvariant_subgroup L ν
  have hclosed : IsClosed ((inducedSpan μ L ν β π).topologicalClosure :
      Set (Lp H 2 μ →L[ℂ] Lp H 2 μ)) := Submodule.isClosed_topologicalClosure _
  refine hclosed.closure_subset (Metric.mem_closure_iff.mpr fun ε hε => ?_)
  set S : Set G := tsupport Φ with hS
  have hSc : IsCompact S := Φ.hasCompactSupport.isCompact
  set δ : ℝ := ε / (μ.real S + 1) / 2 with hδ
  have hδ0 : 0 < δ := by
    have : (0 : ℝ) ≤ μ.real S := measureReal_nonneg
    positivity
  have hvan : ∃ K : Set (G ⧸ L), IsCompact K ∧
      ∀ g x : G, (x : G ⧸ L) ∉ K → ‖((Φ g).val : G →ᵇ D) x‖ ≤ δ := by
    have hA : IsCompact (Φ '' S) := hSc.image Φ.continuous
    obtain ⟨t, -, ht, hcover⟩ := finite_cover_balls_of_compact hA (half_pos hδ0)
    have h (f : Induced L β) := f.vanishes (δ / 2) (half_pos hδ0)
    choose K hK hKs using h
    refine ⟨⋃ f ∈ t, K f, ht.isCompact_biUnion fun f _ => hK f, fun g x hx => ?_⟩
    by_cases hg : g ∈ S
    · obtain ⟨f, hf, hm⟩ := mem_iUnion₂.mp (hcover ⟨g, hg, rfl⟩)
      rw [Metric.mem_ball, dist_eq_norm] at hm
      have h₁ : ‖(f.val : G →ᵇ D) x‖ < δ / 2 := hKs f x fun h => hx (mem_biUnion hf h)
      have h₂ : ‖((Φ g).val : G →ᵇ D) x - (f.val : G →ᵇ D) x‖ ≤ ‖Φ g - f‖ :=
        Induced.norm_apply_le (Φ g - f) x
      have h₃ := norm_le_insert' (((Φ g).val : G →ᵇ D) x) ((f.val : G →ᵇ D) x)
      linarith
    · have h0 : ((Φ g).val : G →ᵇ D) x = 0 := by
        rw [image_eq_zero_of_notMem_tsupport hg]
        rfl
      rw [h0, norm_zero]
      exact hδ0.le
  obtain ⟨K, hK, hKs⟩ := hvan
  obtain ⟨C, hC, hCK⟩ := exists_isCompact_image_superset L hK
  obtain ⟨χ₀, h1, -, hχs, hχ⟩ := exists_continuous_one_zero_of_isCompact
    (hC.mul (isCompact_subgroupSet L)) (t := ∅) isClosed_empty (disjoint_empty _)
  let χ : G → ℝ := fun x => ∫ m : L, χ₀ (x * m) ∂ν
  have hχc : Continuous χ := by
    have hc : Continuous fun p : G × L => χ₀ (p.1 * (p.2 : G)) :=
      χ₀.continuous.comp (continuous_fst.mul (continuous_subtype_val.comp continuous_snd))
    have h := continuous_parametric_integral_of_continuous (μ := ν)
      (f := fun (x : G) (m : L) => χ₀ (x * m)) hc isCompact_univ
    simp only [Measure.restrict_univ] at h
    exact h
  have hχi (x : G) : Integrable (fun m : L => χ₀ (x * m)) ν :=
    (χ₀.continuous.comp (continuous_const.mul continuous_subtype_val)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hχ0 (x : G) : 0 ≤ χ x := integral_nonneg fun m => (hχ _).1
  have hχ1 (x : G) : χ x ≤ 1 := by
    refine (integral_mono (hχi x) (integrable_const 1) fun m => (hχ _).2).trans_eq ?_
    rw [integral_const, probReal_univ, one_smul]
  have hχinv (x : G) (m : L) : χ (x * m) = χ x := by
    change ∫ k : L, χ₀ (x * m * k) ∂ν = ∫ k : L, χ₀ (x * k) ∂ν
    have h := integral_mul_left_eq_self (μ := ν) (fun k : L => χ₀ (x * k)) m
    rw [← h]
    refine integral_congr_ae (ae_of_all _ fun k => ?_)
    change χ₀ (x * m * k) = χ₀ (x * ((m * k : L) : G))
    rw [MulMemClass.coe_mul, mul_assoc]
  have hχK (x : G) (hx : (x : G ⧸ L) ∈ K) : χ x = 1 := by
    obtain ⟨y, hy, hyx⟩ := hCK hx
    have h (m : L) : χ₀ (x * m) = 1 := by
      refine h1 ⟨y, hy, y⁻¹ * (x * m), ?_, by group⟩
      have := mul_mem (QuotientGroup.eq.mp hyx) m.property
      rwa [mul_assoc] at this
    change ∫ m : L, χ₀ (x * m) ∂ν = 1
    simp only [h, integral_const, probReal_univ, one_smul]
  have hχsupp : HasCompactSupport χ := by
    refine HasCompactSupport.intro (hχs.isCompact.mul (isCompact_subgroupSet L)) fun x hx => ?_
    have h (m : L) : χ₀ (x * m) = 0 := by
      refine image_eq_zero_of_notMem_tsupport fun h => hx ?_
      exact ⟨x * m, h, (m : G)⁻¹, inv_mem m.property, by group⟩
    change ∫ m : L, χ₀ (x * m) ∂ν = 0
    simp only [h, integral_zero]
  let Kv : G × G → D := fun p =>
    ((modularFunction p.2)⁻¹ : ℂ) • (χ p.1 : ℂ) • ((Φ (p.1 * p.2⁻¹)).val : G →ᵇ D) p.1
  have hmod (y : G) : modularFunction y ≠ 0 := by
    unfold modularFunction
    exact_mod_cast left_ne_zero_of_mul_eq_one (show modularCharacter y⁻¹ * modularCharacter y = 1 by
      rw [← map_mul, inv_mul_cancel, map_one])
  have hKvc : Continuous Kv := by
    have h₁ : Continuous fun p : G × G => ((modularFunction p.2 : ℂ))⁻¹ :=
      (Complex.continuous_ofReal.comp ((continuous_modularFunction_haar μ).comp continuous_snd)).inv₀
        fun p => Complex.ofReal_ne_zero.mpr (hmod p.2)
    exact h₁.smul ((Complex.continuous_ofReal.comp (hχc.comp continuous_fst)).smul
      (continuous_sectionValue L β Φ (continuous_fst.mul continuous_snd.inv) continuous_fst))
  have hKvs : HasCompactSupport Kv := by
    refine HasCompactSupport.intro (hχsupp.isCompact.prod (hSc.inv.mul hχsupp.isCompact))
      fun p hp => ?_
    by_cases h₁ : p.1 ∈ tsupport χ
    · have h₂ : p.1 * p.2⁻¹ ∉ S := fun h => hp ⟨h₁, (p.1 * p.2⁻¹)⁻¹, by
        rw [Set.mem_inv, inv_inv]
        exact h, p.1, h₁, by group⟩
      have h0 : ((Φ (p.1 * p.2⁻¹)).val : G →ᵇ D) p.1 = 0 := by
        rw [image_eq_zero_of_notMem_tsupport h₂]
        rfl
      change _ • _ • ((Φ (p.1 * p.2⁻¹)).val : G →ᵇ D) p.1 = 0
      rw [h0, smul_zero, smul_zero]
    · change _ • (χ p.1 : ℂ) • _ = 0
      rw [image_eq_zero_of_notMem_tsupport h₁, Complex.ofReal_zero, zero_smul, smul_zero]
  have hinv (x y : G) (m : L) : Kv (x * m, y * m) = β m⁻¹ (Kv (x, y)) := by
    have h₁ : x * (m : G) * (y * m)⁻¹ = x * y⁻¹ := by group
    change ((modularFunction (y * m) : ℂ))⁻¹ • (χ (x * m) : ℂ) •
      ((Φ (x * m * (y * m)⁻¹)).val : G →ᵇ D) (x * m) =
        β m⁻¹ (((modularFunction y : ℂ))⁻¹ • (χ x : ℂ) • ((Φ (x * y⁻¹)).val : G →ᵇ D) x)
    rw [modularFunction_mul_subgroup μ L, hχinv, h₁, Induced.apply_mul, β.map_smul, β.map_smul]
  let Kinv : InvariantKernel L β := ⟨⟨⟨Kv, hKvc⟩, hKvs⟩, hinv⟩
  have hsv (g x : G) : sectionValue Kinv g x = (χ x : ℂ) • ((Φ g).val : G →ᵇ D) x := by
    have h₁ : x * (g⁻¹ * x)⁻¹ = g := by group
    change (modularFunction (g⁻¹ * x) : ℂ) • ((modularFunction (g⁻¹ * x) : ℂ))⁻¹ • (χ x : ℂ) •
      ((Φ (x * (g⁻¹ * x)⁻¹)).val : G →ᵇ D) x = _
    rw [h₁, smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr (hmod _))]
  have hav : average (L := L) ν β Kinv.val = Kinv := by
    have h : (average (L := L) ν β Kinv.val).val = Kinv.val := by
      ext1 p
      change ∫ m : L, β m (Kv (p.1 * m, p.2 * m)) ∂ν = Kv p
      have hm (m : L) : β m (Kv (p.1 * m, p.2 * m)) = Kv p := by
        rw [hinv, ← β.mul_apply, mul_inv_cancel, β.one_apply]
      simp only [hm, integral_const, probReal_univ, one_smul]
    cases hA : average (L := L) ν β Kinv.val
    cases hB : Kinv
    rw [hA, hB] at h
    cases h
    rfl
  refine ⟨sectionOperator μ L ν β π Kinv.val, sectionOperator_mem_closure μ L ν β π _, ?_⟩
  have he : sectionOperator μ L ν β π Kinv.val =
      inducedIntegrated μ L β π (inducedElement μ L β (sectionKernel μ Kinv)) := by
    change inducedIntegrated μ L β π (inducedElement μ L β
      (sectionKernel μ (average (L := L) ν β Kinv.val))) = _
    rw [hav]
  rw [he, dist_eq_norm, ← map_sub]
  refine ((inducedCovariant μ L β π).integratedHaarAlgHom_norm_le μ _).trans_lt ?_
  have hn (g : G) : ‖Φ g - sectionElement μ Kinv g‖ ≤ S.indicator (fun _ => δ) g := by
    change ‖(Φ g).val - (sectionElement μ Kinv g).val‖ ≤ _
    refine (BoundedContinuousFunction.norm_le (indicator_nonneg (fun _ _ => hδ0.le) _)).mpr
      fun x => ?_
    change ‖((Φ g).val : G →ᵇ D) x - sectionValue Kinv g x‖ ≤ _
    rw [hsv]
    by_cases hg : g ∈ S
    · rw [indicator_of_mem hg]
      by_cases hx : (x : G ⧸ L) ∈ K
      · rw [hχK x hx, Complex.ofReal_one, one_smul, sub_self, norm_zero]
        exact hδ0.le
      · have h₁ : ((Φ g).val : G →ᵇ D) x - (χ x : ℂ) • ((Φ g).val : G →ᵇ D) x =
            ((1 - χ x : ℝ) : ℂ) • ((Φ g).val : G →ᵇ D) x := by
          rw [Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]
        rw [h₁, norm_smul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr (hχ1 x))]
        exact (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ (hχ0 x))).trans (hKs g x hx)
    · have h0 : ((Φ g).val : G →ᵇ D) x = 0 := by
        rw [image_eq_zero_of_notMem_tsupport hg]
        rfl
      rw [h0, smul_zero, sub_zero, norm_zero, indicator_of_notMem hg]
  rw [HaarCrossedProduct.norm_eq]
  have hae₁ : (inducedElement μ L β Φ : G → Induced L β) =ᵐ[μ] Φ :=
    HaarCrossedProduct.coe_ofIntegrable _ _
  have hae₂ : (inducedElement μ L β (sectionKernel μ Kinv) : G → Induced L β) =ᵐ[μ]
      sectionKernel μ Kinv := HaarCrossedProduct.coe_ofIntegrable _ _
  have hae : (fun g => ‖(inducedElement μ L β Φ - inducedElement μ L β (sectionKernel μ Kinv) :
      HaarCrossedProduct (inducedAction L β) μ) g‖) =ᵐ[μ]
      fun g => ‖Φ g - sectionElement μ Kinv g‖ := by
    have hs : ((inducedElement μ L β Φ - inducedElement μ L β (sectionKernel μ Kinv) :
        HaarCrossedProduct (inducedAction L β) μ) : G → Induced L β) =ᵐ[μ]
        fun g => inducedElement μ L β Φ g - inducedElement μ L β (sectionKernel μ Kinv) g :=
      Lp.coeFn_sub (show Lp (Induced L β) 1 μ from inducedElement μ L β Φ)
        (show Lp (Induced L β) 1 μ from inducedElement μ L β (sectionKernel μ Kinv))
    filter_upwards [hs, hae₁, hae₂] with g h₀ h₁ h₂
    rw [h₀, h₁, h₂]
    rfl
  have hi : Integrable (S.indicator fun _ => δ) μ :=
    (integrableOn_const hSc.measure_lt_top.ne).integrable_indicator hSc.measurableSet
  have hint : Integrable (fun g => ‖Φ g - sectionElement μ Kinv g‖) μ :=
    ((Φ.continuous.integrable_of_hasCompactSupport Φ.hasCompactSupport).sub
      ((sectionKernel μ Kinv).continuous.integrable_of_hasCompactSupport
        (sectionKernel μ Kinv).hasCompactSupport)).norm
  have hsm : (0 : ℝ) ≤ μ.real S := measureReal_nonneg
  calc
    _ = ∫ g, ‖Φ g - sectionElement μ Kinv g‖ ∂μ := integral_congr_ae hae
    _ ≤ ∫ g, S.indicator (fun _ => δ) g ∂μ := integral_mono hint hi hn
    _ = μ.real S * δ := by rw [integral_indicator_const _ hSc.measurableSet, smul_eq_mul]
    _ < ε := by
      rw [hδ, div_div, ← mul_div_assoc, div_lt_iff₀ (by positivity)]
      nlinarith

end Bost.Criterion.Haar.Green
