module

public import Bost.Criterion.Gamma.Action
public import Bost.Criterion.Gamma.Commute
public import Bost.Criterion.Gamma.Equivariant
public import Bost.LocallyCompact.HaarInversion
public import Mathlib.Topology.PartitionOfUnity
public import Mathlib.Analysis.CStarAlgebra.ApproximateUnit

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure Filter ContinuousLinearMap Set Topology
open scoped ENNReal NNReal InnerProductSpace ZeroAtInfty MultiplierAlgebra Pointwise

namespace Bost.Criterion.Gamma.Regular

open Analytic Statement LocallyCompact KK KK.RealCStar Haar

universe u v w

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]
  (D : Obj.{u} ℂ G)

local notation "B" => D.alg.carrier
local notation "L2" => Lp D.alg.carrier 2 μ

local instance compactCoeffOrder : PartialOrder D.alg.carrier := CStarAlgebra.spectralOrder _
local instance compactCoeffStarOrder : StarOrderedRing D.alg.carrier :=
  CStarAlgebra.spectralOrderedRing _

omit [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G] in
theorem exists_unit_uniform {K : Set B} (hK : IsCompact K) {δ : ℝ} (hδ : 0 < δ) :
    ∃ e : B, ‖e‖ ≤ 1 ∧ ∀ a ∈ K, ‖a * e - a‖ ≤ δ := by
  have hA := CStarAlgebra.increasingApproximateUnit B
  obtain ⟨t, htK, htf, hcover⟩ := Metric.finite_approx_of_totallyBounded hK.totallyBounded
    (δ/3) (by positivity)
  have h₁ : ∀ᶠ e in CStarAlgebra.approximateUnit B, ∀ a ∈ t, ‖a * e - a‖ < δ/3 := by
    rw [htf.eventually_all]
    intro a _
    have h := (hA.tendsto_mul_left a).eventually (Metric.ball_mem_nhds a (by positivity : 0 < δ/3))
    filter_upwards [h] with e he
    rwa [dist_eq_norm] at he
  have h₂ : ∀ᶠ e in CStarAlgebra.approximateUnit B, ‖e‖ ≤ 1 := hA.eventually_norm
  have := hA.neBot
  obtain ⟨e, he₁, he₂⟩ := (h₁.and h₂).exists
  refine ⟨e, he₂, fun a ha => ?_⟩
  obtain ⟨b, hb, hab⟩ := mem_iUnion₂.mp (hcover ha)
  rw [Metric.mem_ball, dist_eq_norm] at hab
  have he : a * e - a = (a-b) * e + (b * e - b) + (b - a) := by rw [sub_mul]; abel
  rw [he]
  have h₃ : ‖(a-b) * e‖ ≤ δ/3 := by
    refine (norm_mul_le _ _).trans ?_
    calc ‖a-b‖ * ‖e‖ ≤ ‖a-b‖ * 1 := mul_le_mul_of_nonneg_left he₂ (norm_nonneg _)
      _ ≤ δ/3 := by rw [mul_one]; exact hab.le
  have h₄ : ‖b - a‖ ≤ δ/3 := by rw [norm_sub_rev]; exact hab.le
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  linarith [he₁ b hb]

def lpOf (f : G → B) (hf : Continuous f) (hc : HasCompactSupport f) : L2 :=
  (hf.memLp_of_hasCompactSupport hc).toLp f

omit [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
    [μ.InnerRegular] [SFinite μ] in
theorem lpOf_ae (f : G → B) (hf : Continuous f) (hc : HasCompactSupport f) :
    (lpOf μ D f hf hc : G → B) =ᵐ[μ] f := MemLp.coeFn_toLp _

omit [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G] [μ.InnerRegular]
    [SFinite μ] in
theorem norm_lp_le_of_support {C : Set G} (hC : IsCompact C) (ζ : L2) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ᵐ t ∂μ, ‖ζ t‖ ≤ C.indicator (fun _ => M) t) :
    ‖ζ‖ ≤ Real.sqrt (μ.real C) * M := by
  let v : Lp ℝ 2 μ := indicatorConstLp 2 hC.isClosed.measurableSet hC.measure_lt_top.ne M
  have h₁ : ‖ζ‖ ≤ 1 * ‖v‖ := by
    refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [h, indicatorConstLp_coeFn (p := 2) (hs := hC.isClosed.measurableSet)
      (hμs := hC.measure_lt_top.ne) (c := M)] with t ht hv
    rw [one_mul]
    change _ ≤ ‖v t‖
    rw [show v t = C.indicator (fun _ => M) t from hv]
    exact ht.trans (le_abs_self _)
  refine h₁.trans_eq ?_
  rw [one_mul, norm_indicatorConstLp (by norm_num : (2:ℝ≥0∞) ≠ 0) ENNReal.ofNat_ne_top,
    Real.norm_of_nonneg hM, mul_comm, Real.sqrt_eq_rpow]
  norm_num

omit [SecondCountableTopology G] [LocallyCompactSpace G] [μ.InnerRegular] [SFinite μ] in
theorem norm_scalar_integral_le {C : Set G} (hC : IsCompact C) (a : G → ℂ) (ha : Continuous a)
    (hs : ∀ s ∉ C, a s = 0) {M : ℝ} (hM : 0 ≤ M) (hb : ∀ s, ‖a s‖ ≤ M) (ξ : L2) :
    ‖∫ s, a s • ξ s ∂μ‖ ≤ Real.sqrt (μ.real C) * M * ‖columnIn μ D ξ‖ := by
  have hac : HasCompactSupport a := HasCompactSupport.intro hC hs
  have hint : Integrable (fun s => a s • ξ s) μ := by
    have h₁ : MemLp a 2 μ := ha.memLp_of_hasCompactSupport hac
    have : ENNReal.HolderTriple (2:ℝ≥0∞) 2 1 := inferInstance
    exact memLp_one_iff_integrable.mp (MemLp.smul h₁ (Lp.memLp ξ))
  have hA := CStarAlgebra.increasingApproximateUnit B
  have := hA.neBot
  refine le_of_tendsto ((hA.tendsto_mul_right (∫ s, a s • ξ s ∂μ)).norm) ?_
  filter_upwards [hA.eventually_norm] with e he
  have hf : Continuous fun s => star (a s) • star e := (ha.star).smul continuous_const
  have hfc : HasCompactSupport fun s => star (a s) • star e :=
    HasCompactSupport.intro hC fun s hs' => by rw [hs s hs', star_zero, zero_smul]
  let η := lpOf μ D _ hf hfc
  have h₂ : pair μ D (columnIn μ D η) (columnIn μ D ξ) = e * ∫ s, a s • ξ s ∂μ := by
    rw [pair_columnIn]
    have h := (ContinuousLinearMap.mul ℂ B e).integral_comp_comm hint
    rw [mul_apply'] at h
    rw [← h]
    refine integral_congr_ae ?_
    filter_upwards [lpOf_ae μ D _ hf hfc] with s hs'
    change star (η s) * ξ s = e * (a s • ξ s)
    rw [show η s = star (a s) • star e from hs', star_smul, star_star, star_star, smul_mul_assoc,
      mul_smul_comm]
  have h₃ : ‖columnIn μ D η‖ ≤ Real.sqrt (μ.real C) * M := by
    have hη : ‖columnIn μ D η‖ ≤ ‖η‖ :=
      ContinuousLinearMap.opNorm_le_bound (column μ D η) (norm_nonneg _) (value_norm μ D η)
    refine hη.trans (norm_lp_le_of_support μ D hC η hM ?_)
    filter_upwards [lpOf_ae μ D _ hf hfc] with s hs'
    rw [show η s = star (a s) • star e from hs']
    by_cases hsC : s ∈ C
    · rw [indicator_of_mem hsC, norm_smul, norm_star, norm_star]
      calc ‖a s‖ * ‖e‖ ≤ M * 1 := mul_le_mul (hb s) he (norm_nonneg _) hM
        _ = M := mul_one M
    · rw [indicator_of_notMem hsC, hs s hsC, star_zero, zero_smul, norm_zero]
  rw [← h₂]
  exact ((coeffModule μ D).inner_bound _ _).trans
    (mul_le_mul_of_nonneg_right h₃ (norm_nonneg _))

omit [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G] [μ.InnerRegular]
    [SFinite μ] in
theorem scalar_smul_integrable {C : Set G} (hC : IsCompact C) (a : G → ℂ) (ha : Continuous a)
    (hs : ∀ s ∉ C, a s = 0) (ξ : L2) : Integrable (fun s => a s • ξ s) μ := by
  have h₁ : MemLp a 2 μ := ha.memLp_of_hasCompactSupport (HasCompactSupport.intro hC hs)
  have : ENNReal.HolderTriple (2:ℝ≥0∞) 2 1 := inferInstance
  exact memLp_one_iff_integrable.mp (MemLp.smul h₁ (Lp.memLp ξ))

omit [SecondCountableTopology G] [μ.InnerRegular] [SFinite μ] in
theorem kernel_compact (T : Space μ D →L[ℂ] Space μ D) (K : L2 → L2)
    (hT : ∀ ξ, T (columnIn μ D ξ) = columnIn μ D (K ξ))
    (k₀ : G → B) (hk : Continuous k₀) {C : Set G} (hC : IsCompact C) (hk₀ : ∀ t ∉ C, k₀ t = 0)
    (w : G → G → ℂ) (hw : Continuous fun z : G × G => w z.1 z.2) {C' : Set G} (hC' : IsCompact C')
    (hw₀ : ∀ t ∈ C, ∀ s ∉ C', w t s = 0)
    (hK : ∀ ξ : L2, (K ξ : G → B) =ᵐ[μ] fun t => k₀ t * ∫ s, w t s • ξ s ∂μ) :
    T ∈ (coeffModule μ D).compactOperators := by
  have hkc : HasCompactSupport k₀ := HasCompactSupport.intro hC hk₀
  obtain ⟨M, hM⟩ := hkc.exists_bound_of_continuous hk
  obtain ⟨W, hW⟩ := (hC.prod hC').exists_bound_of_continuousOn hw.continuousOn
  have hM' : 0 ≤ max M 0 := le_max_right _ _
  have hW' : 0 ≤ max W 0 := le_max_right _ _
  have hwb (t : G) (ht : t ∈ C) (s : G) : ‖w t s‖ ≤ max W 0 := by
    by_cases hs : s ∈ C'
    · exact (hW (t,s) ⟨ht,hs⟩).trans (le_max_left _ _)
    · rw [hw₀ t ht s hs, norm_zero]
      exact hW'
  have hwc (t : G) : Continuous (w t) := hw.comp (continuous_const.prodMk continuous_id)
  let R₁ : Space μ D → Space μ D → (Space μ D →L[ℂ] Space μ D) :=
    fun x y => (coeffModule μ D).rankOne x y
  have happrox (ε : ℝ) (hε : 0 < ε) : ∃ F ∈ Submodule.span ℂ
      (Set.range fun p : Space μ D × Space μ D => R₁ p.1 p.2), ‖T - F‖ ≤ ε := by
    let c := Real.sqrt (μ.real C) * (Real.sqrt (μ.real C') * (max W 0 + max M 0))
    have hc : 0 ≤ c := by positivity
    let δ := ε / (c+1)
    have hδ : 0 < δ := by positivity
    have hcδ : c * δ ≤ ε := by
      have h : δ * (c+1) = ε := div_mul_cancel₀ ε (by positivity)
      nlinarith
    have hU (t₀ : G) : ∃ U : Set G, IsOpen U ∧ t₀ ∈ U ∧
        ∀ t ∈ U, ∀ s ∈ C', ‖w t s - w t₀ s‖ < δ := by
      have h : ∀ᶠ t in 𝓝 t₀, ∀ s ∈ C', ‖w t s - w t₀ s‖ < δ := by
        apply hC'.eventually_forall_of_forall_eventually
        intro s _
        have hc₁ : Continuous fun z : G × G => ‖w z.1 z.2 - w t₀ z.2‖ :=
          (hw.sub ((hwc t₀).comp continuous_snd)).norm
        have h0 : ‖w t₀ s - w t₀ s‖ < δ := by rwa [sub_self, norm_zero]
        exact hc₁.continuousAt.eventually_lt (x₀ := (t₀,s)) continuousAt_const h0
      obtain ⟨U, hUs, hUo, ht⟩ := mem_nhds_iff.mp h
      exact ⟨U, hUo, ht, fun t htU => hUs htU⟩
    choose U hUo hUm hUw using hU
    obtain ⟨F₀, hF₀⟩ := hC.elim_finite_subcover (fun t : C => U t) (fun t => hUo t)
      (fun t ht => mem_iUnion.mpr ⟨⟨t,ht⟩, hUm t⟩)
    let q : Fin F₀.card → G := fun i => (F₀.equivFin.symm i).1.1
    have hqC (i : Fin F₀.card) : q i ∈ C := (F₀.equivFin.symm i).1.2
    have hcover : C ⊆ ⋃ i, U (q i) := by
      intro t ht
      obtain ⟨x, hx, hxt⟩ := mem_iUnion₂.mp (hF₀ ht)
      refine mem_iUnion.mpr ⟨F₀.equivFin ⟨x,hx⟩, ?_⟩
      simpa only [q, Equiv.symm_apply_apply] using hxt
    obtain ⟨ψ, hψs, hψ1, hψ01, hψc⟩ := exists_continuous_sum_one_of_isOpen_isCompact
      (fun i => hUo (q i)) hC hcover
    obtain ⟨e, he, heu⟩ := exists_unit_uniform D (hC.image hk) hδ
    have hζ (i : Fin F₀.card) : Continuous fun t => (ψ i t : ℂ) • k₀ t :=
      (Complex.continuous_ofReal.comp (ψ i).continuous).smul hk
    have hζc (i : Fin F₀.card) : HasCompactSupport fun t => (ψ i t : ℂ) • k₀ t :=
      HasCompactSupport.intro hC fun t ht => by rw [hk₀ t ht, smul_zero]
    have hη (i : Fin F₀.card) : Continuous fun s => star (w (q i) s) • star e :=
      (hwc (q i)).star.smul continuous_const
    have hηc (i : Fin F₀.card) : HasCompactSupport fun s => star (w (q i) s) • star e :=
      HasCompactSupport.intro hC' fun s hs => by rw [hw₀ _ (hqC i) s hs, star_zero, zero_smul]
    let ζ (i : Fin F₀.card) := lpOf μ D _ (hζ i) (hζc i)
    let η (i : Fin F₀.card) := lpOf μ D _ (hη i) (hηc i)
    let F : Space μ D →L[ℂ] Space μ D :=
      ∑ i, R₁ (columnIn μ D (ζ i)) (columnIn μ D (η i))
    refine ⟨F, Submodule.sum_mem _ fun i _ => Submodule.subset_span ⟨(_,_), rfl⟩, ?_⟩
    have hint (i : Fin F₀.card) (ξ : L2) : Integrable (fun s => w (q i) s • ξ s) μ :=
      scalar_smul_integrable μ D hC' _ (hwc _) (hw₀ _ (hqC i)) ξ
    have hpair (i : Fin F₀.card) (ξ : L2) :
        pair μ D (columnIn μ D (η i)) (columnIn μ D ξ) = e * ∫ s, w (q i) s • ξ s ∂μ := by
      rw [pair_columnIn]
      have h := (ContinuousLinearMap.mul ℂ B e).integral_comp_comm (hint i ξ)
      rw [mul_apply'] at h
      rw [← h]
      refine integral_congr_ae ?_
      filter_upwards [lpOf_ae μ D _ (hη i) (hηc i)] with s hs
      change star (η i s) * ξ s = e * (w (q i) s • ξ s)
      rw [show η i s = star (w (q i) s) • star e from hs, star_smul, star_star, star_star,
        smul_mul_assoc, mul_smul_comm]
    have hF (ξ : L2) : F (columnIn μ D ξ) = columnIn μ D
        (∑ i, rightCoeff μ D (e * ∫ s, w (q i) s • ξ s ∂μ) (ζ i)) := by
      rw [_root_.map_sum]
      change (∑ i, R₁ (columnIn μ D (ζ i)) (columnIn μ D (η i))) (columnIn μ D ξ) = _
      rw [_root_.sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      change right μ D (pair μ D (columnIn μ D (η i)) (columnIn μ D ξ)) (columnIn μ D (ζ i)) = _
      rw [hpair, columnIn_right]
    have hbound (ξ : L2) : ‖(T - F) (columnIn μ D ξ)‖ ≤ ε * ‖columnIn μ D ξ‖ := by
      rw [_root_.sub_apply, hT, hF, ← map_sub]
      let d := K ξ - ∑ i, rightCoeff μ D (e * ∫ s, w (q i) s • ξ s ∂μ) (ζ i)
      let M₁ := δ * (Real.sqrt (μ.real C') * (max W 0 + max M 0)) * ‖columnIn μ D ξ‖
      have hM₁ : 0 ≤ M₁ := by positivity
      have hsum : ∀ᵐ t ∂μ, (∑ i, rightCoeff μ D (e * ∫ s, w (q i) s • ξ s ∂μ) (ζ i) : L2) t =
          ∑ i, ((ψ i t : ℂ) • k₀ t) * (e * ∫ s, w (q i) s • ξ s ∂μ) := by
        have h₁ := Lp.coeFn_finsetSum (p := 2) (μ := μ) Finset.univ
          (fun i => rightCoeff μ D (e * ∫ s, w (q i) s • ξ s ∂μ) (ζ i))
        have h₂ : ∀ᵐ t ∂μ, ∀ i, rightCoeff μ D (e * ∫ s, w (q i) s • ξ s ∂μ) (ζ i) t =
            ((ψ i t : ℂ) • k₀ t) * (e * ∫ s, w (q i) s • ξ s ∂μ) := by
          rw [ae_all_iff]
          intro i
          filter_upwards [rightCoeff_ae μ D (e * ∫ s, w (q i) s • ξ s ∂μ) (ζ i),
            lpOf_ae μ D _ (hζ i) (hζc i)] with t ha hb
          rw [ha, show ζ i t = (ψ i t : ℂ) • k₀ t from hb]
        filter_upwards [h₁, h₂] with t ha hb
        rw [ha, Finset.sum_apply]
        exact Finset.sum_congr rfl fun i _ => hb i
      have hd : ∀ᵐ t ∂μ, ‖d t‖ ≤ C.indicator (fun _ => M₁) t := by
        filter_upwards [hK ξ, hsum, Lp.coeFn_sub (K ξ)
          (∑ i, rightCoeff μ D (e * ∫ s, w (q i) s • ξ s ∂μ) (ζ i))] with t ha hb hsub
        rw [show d t = _ from hsub, Pi.sub_apply, ha, hb]
        by_cases ht : t ∈ C
        swap
        · simp only [indicator_of_notMem ht, hk₀ t ht, zero_mul, smul_zero,
            Finset.sum_const_zero, sub_zero, norm_zero, le_refl]
        rw [indicator_of_mem ht]
        let X := ∫ s, w t s • ξ s ∂μ
        let Y := fun i => ∫ s, w (q i) s • ξ s ∂μ
        have hψt : (∑ i, (ψ i t : ℂ)) = 1 := by
          have h := hψ1 ht
          rw [Finset.sum_apply] at h
          exact_mod_cast h
        have hXi : Integrable (fun s => w t s • ξ s) μ :=
          scalar_smul_integrable μ D hC' _ (hwc _) (hw₀ _ ht) ξ
        let a := fun s => w t s - ∑ i, (ψ i t : ℂ) * w (q i) s
        have ha₁ : Continuous a :=
          (hwc t).sub (continuous_finsetSum _ fun i _ => continuous_const.mul (hwc (q i)))
        have ha₂ : ∀ s ∉ C', a s = 0 := fun s hs => by
          simp only [a, hw₀ t ht s hs, hw₀ _ (hqC _) s hs, mul_zero, Finset.sum_const_zero, sub_zero]
        have ha₃ : ∀ s, ‖a s‖ ≤ δ := by
          intro s
          by_cases hs : s ∈ C'
          swap
          · rw [ha₂ s hs, norm_zero]; exact hδ.le
          have he₁ : a s = ∑ i, (ψ i t : ℂ) * (w t s - w (q i) s) := by
            simp only [a, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hψt, one_mul]
          rw [he₁]
          refine (norm_sum_le _ _).trans ?_
          have h₁ (i : Fin F₀.card) : ‖(ψ i t : ℂ) * (w t s - w (q i) s)‖ ≤ ψ i t * δ := by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hψ01 i t).1]
            by_cases hz : ψ i t = 0
            · rw [hz, zero_mul, zero_mul]
            have htU : t ∈ U (q i) := hψs i (subset_closure hz)
            exact mul_le_mul_of_nonneg_left (hUw (q i) t htU s hs).le (hψ01 i t).1
          refine (Finset.sum_le_sum fun i _ => h₁ i).trans_eq ?_
          rw [← Finset.sum_mul, show (∑ i, ψ i t) = 1 by exact_mod_cast hψt, one_mul]
        have hXY : X - ∑ i, (ψ i t : ℂ) • Y i = ∫ s, a s • ξ s ∂μ := by
          have h₁ : (∑ i, (ψ i t : ℂ) • Y i) = ∫ s, ∑ i, (ψ i t : ℂ) • (w (q i) s • ξ s) ∂μ := by
            rw [integral_finsetSum]
            · exact Finset.sum_congr rfl fun i _ => (integral_smul _ _).symm
            · exact fun i _ => (hint i ξ).smul (ψ i t : ℂ)
          rw [h₁]
          refine (integral_sub hXi (integrable_finsetSum _ fun i _ =>
            (hint i ξ).smul (ψ i t : ℂ))).symm.trans ?_
          refine integral_congr_ae (Eventually.of_forall fun s => ?_)
          simp only [a, sub_smul, Finset.sum_smul, mul_smul, Pi.smul_apply]
        have hD : k₀ t * X - ∑ i, ((ψ i t : ℂ) • k₀ t) * (e * Y i) =
            (k₀ t - k₀ t * e) * X + k₀ t * (e * (X - ∑ i, (ψ i t : ℂ) • Y i)) := by
          have h₁ : (∑ i, ((ψ i t : ℂ) • k₀ t) * (e * Y i)) =
              k₀ t * (e * ∑ i, (ψ i t : ℂ) • Y i) := by
            rw [Finset.mul_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ => by
              rw [smul_mul_assoc, mul_smul_comm, mul_smul_comm]
          rw [h₁, sub_mul, mul_sub e, mul_sub (k₀ t), mul_assoc]
          abel
        have hX : ‖X‖ ≤ Real.sqrt (μ.real C') * max W 0 * ‖columnIn μ D ξ‖ :=
          norm_scalar_integral_le μ D hC' _ (hwc t) (hw₀ t ht) hW' (hwb t ht) ξ
        have hZ : ‖X - ∑ i, (ψ i t : ℂ) • Y i‖ ≤ Real.sqrt (μ.real C') * δ * ‖columnIn μ D ξ‖ := by
          rw [hXY]
          exact norm_scalar_integral_le μ D hC' a ha₁ ha₂ hδ.le ha₃ ξ
        change ‖k₀ t * X - ∑ i, ((ψ i t : ℂ) • k₀ t) * (e * Y i)‖ ≤ M₁
        rw [hD]
        have h₁ : ‖(k₀ t - k₀ t * e) * X‖ ≤
            δ * (Real.sqrt (μ.real C') * max W 0 * ‖columnIn μ D ξ‖) := by
          refine (norm_mul_le _ _).trans (mul_le_mul ?_ hX (norm_nonneg _) hδ.le)
          rw [norm_sub_rev]
          exact heu _ ⟨t, ht, rfl⟩
        have h₂ : ‖k₀ t * (e * (X - ∑ i, (ψ i t : ℂ) • Y i))‖ ≤
            max M 0 * (Real.sqrt (μ.real C') * δ * ‖columnIn μ D ξ‖) := by
          refine (norm_mul_le _ _).trans (mul_le_mul ((hM t).trans (le_max_left _ _)) ?_
            (norm_nonneg _) hM')
          refine (norm_mul_le _ _).trans ?_
          calc ‖e‖ * ‖X - ∑ i, (ψ i t : ℂ) • Y i‖ ≤ 1 * ‖X - ∑ i, (ψ i t : ℂ) • Y i‖ :=
                mul_le_mul_of_nonneg_right he (norm_nonneg _)
            _ ≤ _ := by rw [one_mul]; exact hZ
        refine (norm_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq ?_)
        simp only [M₁]
        ring
      have h₁ : ‖columnIn μ D d‖ ≤ ‖d‖ :=
        ContinuousLinearMap.opNorm_le_bound (column μ D d) (norm_nonneg _) (value_norm μ D d)
      refine h₁.trans ((norm_lp_le_of_support μ D hC d hM₁ hd).trans ?_)
      have h₂ : Real.sqrt (μ.real C) * M₁ = c * δ * ‖columnIn μ D ξ‖ := by
        simp only [M₁, c]
        ring
      rw [h₂]
      exact mul_le_mul_of_nonneg_right hcδ (norm_nonneg _)
    refine ContinuousLinearMap.opNorm_le_bound _ hε.le fun x => ?_
    exact isClosed_property (denseRange_columnIn μ D)
      (isClosed_le (T - F).continuous.norm (continuous_const.mul continuous_norm)) hbound x
  change T ∈ (Submodule.span ℂ
    (Set.range fun p : Space μ D × Space μ D => R₁ p.1 p.2)).topologicalClosure
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨F, hF, h⟩ := happrox (ε/2) (half_pos hε)
  exact ⟨F, hF, by rw [dist_eq_norm]; linarith⟩

end Bost.Criterion.Gamma.Regular
