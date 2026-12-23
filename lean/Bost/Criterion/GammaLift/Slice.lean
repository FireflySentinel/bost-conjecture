module

public import Bost.Criterion.GammaLift.Central
public import Bost.Criterion.GammaLift.Ideal
public import Bost.Analytic.C0OpenClosed
public import Bost.KK.SuspensionModule

@[expose] public noncomputable section

open Set Filter Topology
open scoped ZeroAtInfty CStarAlgebra ComplexOrder

namespace Bost.Criterion.GammaLift

open KK Analytic Statement LocallyCompact Criterion.Haar Bost.Amenable.HigsonKasparov

universe u v

section Slice

variable {Y T : Type*} [TopologicalSpace Y] [T2Space Y] [TopologicalSpace T] [T2Space T]

def slice (y : Y) : C₀(Y × T, ℂ) →ₙₐ[ℂ] C₀(T, ℂ) :=
  restrictClosedC0Hom (𝕜 := ℂ) (e := fun t : T => (y, t))
    (Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap (Continuous.prodMk_right y)
      (Prod.mk_right_injective y) (isClosedMap_prodMk_left y))

omit [T2Space T] in
theorem slice_apply (y : Y) (K : C₀(Y × T, ℂ)) (t : T) : slice y K t = K (y, t) := rfl

omit [T2Space T] in
theorem slice_star (y : Y) (K : C₀(Y × T, ℂ)) : slice y (star K) = star (slice y K) :=
  ZeroAtInftyContinuousMap.ext fun _ => rfl

omit [T2Space T] in
theorem norm_slice_le (y : Y) (K : C₀(Y × T, ℂ)) : ‖slice y K‖ ≤ ‖K‖ := by
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  exact (BoundedContinuousFunction.norm_le (norm_nonneg K)).mpr fun t =>
    BoundedContinuousFunction.norm_coe_le_norm K.toBCF (y, t)

omit [T2Space T] in
theorem continuous_slice (K : C₀(Y × T, ℂ)) : Continuous fun y : Y => slice y K := by
  refine continuous_iff_continuousAt.mpr fun y₀ => Metric.tendsto_nhds.mpr fun e he => ?_
  have h3 : 0 < e / 3 := by positivity
  have hL : IsCompact {p : Y × T | e / 3 ≤ ‖K p‖} := isCompact_c0_superlevel K h3
  have hT : IsCompact (Prod.snd '' {p : Y × T | e / 3 ≤ ‖K p‖}) := hL.image continuous_snd
  have hev : ∀ᶠ y in 𝓝 y₀, ∀ t ∈ Prod.snd '' {p : Y × T | e / 3 ≤ ‖K p‖},
      ‖K (y, t) - K (y₀, t)‖ < e / 2 := by
    refine hT.eventually_forall_of_forall_eventually fun t _ => ?_
    have hc : Continuous fun z : Y × T => ‖K z - K (y₀, z.2)‖ :=
      (K.continuous.sub (K.continuous.comp (continuous_const.prodMk continuous_snd))).norm
    have h0 : ‖K (y₀, t) - K (y₀, t)‖ < e / 2 := by
      rw [sub_self, norm_zero]
      positivity
    exact hc.continuousAt.eventually_lt continuousAt_const h0
  filter_upwards [hev] with y hy
  rw [dist_eq_norm, ← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  refine lt_of_le_of_lt ((BoundedContinuousFunction.norm_le
    (show (0 : ℝ) ≤ 2 * e / 3 by positivity)).mpr fun t => ?_) (by linarith)
  change ‖K (y, t) - K (y₀, t)‖ ≤ 2 * e / 3
  by_cases ht : t ∈ Prod.snd '' {p : Y × T | e / 3 ≤ ‖K p‖}
  · exact (hy t ht).le.trans (by linarith)
  · have h1 : ‖K (y, t)‖ < e / 3 := lt_of_not_ge fun h => ht ⟨(y, t), h, rfl⟩
    have h2 : ‖K (y₀, t)‖ < e / 3 := lt_of_not_ge fun h => ht ⟨(y₀, t), h, rfl⟩
    exact (norm_sub_le _ _).trans (by linarith)

omit [T2Space T] in
theorem tendsto_slice (K : C₀(Y × T, ℂ)) :
    Tendsto (fun y : Y => ‖slice y K‖) (cocompact Y) (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun e he => ?_
  have h2 : 0 < e / 2 := half_pos he
  have hL : IsCompact {p : Y × T | e / 2 ≤ ‖K p‖} := isCompact_c0_superlevel K h2
  filter_upwards [(hL.image continuous_fst).compl_mem_cocompact] with y hy
  rw [dist_zero_right, norm_norm, ← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  refine lt_of_le_of_lt ((BoundedContinuousFunction.norm_le h2.le).mpr fun t => ?_)
    (half_lt_self he)
  exact le_of_lt (lt_of_not_ge fun h => hy ⟨(y, t), h, rfl⟩)

end Slice

variable {G : Type v} [Group G] [TopologicalSpace G] (P : ProperSupportedObject.{u,v} G)
  {Y : Type u} [TopologicalSpace Y] [T2Space Y]
  (E : HilbertModule ℂ P.obj.alg.carrier)

local notation "B" => P.obj.alg.carrier

def centralFamily (K : C₀(Y × P.space, ℂ)) : BoundedContinuousFunction Y (E.V →L[ℂ] E.V) :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun y => (central P E (slice y K)).val)
    ((E.right.comp ⟨({ toFun := P.centerHom
                       map_add' := map_add P.centerHom
                       map_smul' := fun r h => map_smul P.centerHom r h } :
          C₀(P.space, ℂ) →ₗ[ℂ] B),
      AddMonoidHomClass.continuous_of_bound P.centerHom 1 fun h => by
        rw [one_mul]
        exact norm_centerHom_le P h⟩).continuous.comp (continuous_slice K)) ‖K‖
    fun y => (norm_central_le P E _).trans (norm_slice_le y K)

def multiplier (K : C₀(Y × P.space, ℂ)) :
    (Suspension.c0Module P.obj.admissible.2.1 E Y).adjointable :=
  ⟨Suspension.field (centralFamily P E K), Suspension.field (centralFamily P E (star K)),
    Suspension.isAdjoint_field P.obj.admissible.2.1 fun y => by
      change E.IsAdjoint (central P E (slice y K)).val (central P E (slice y (star K))).val
      rw [slice_star]
      exact isAdjoint_central P E (slice y K)⟩

theorem multiplier_apply (K : C₀(Y × P.space, ℂ)) (v : C₀(Y, E.V)) (y : Y) :
    (show C₀(Y, E.V) from (multiplier P E K).val v) y =
      E.right (P.centerHom (slice y K)) (v y) := rfl

theorem norm_multiplier_apply_le (K : C₀(Y × P.space, ℂ)) (v : C₀(Y, E.V)) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ y, ‖E.right (P.centerHom (slice y K)) (v y)‖ ≤ r * ‖v y‖) :
    ‖(show C₀(Y, E.V) from (multiplier P E K).val v)‖ ≤ r * ‖v‖ := by
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  refine (BoundedContinuousFunction.norm_le (mul_nonneg hr (norm_nonneg v))).mpr fun y => ?_
  change ‖E.right (P.centerHom (slice y K)) (v y)‖ ≤ r * ‖v‖
  exact (h y).trans (mul_le_mul_of_nonneg_left
    (BoundedContinuousFunction.norm_coe_le_norm v.toBCF y) hr)

theorem exists_multiplier_near (v : C₀(Y, E.V)) [LocallyCompactSpace Y] {e : ℝ} (he : 0 < e) :
    ∃ K : C₀(Y × P.space, ℂ), ‖(show C₀(Y, E.V) from (multiplier P E K).val v) - v‖ ≤ e := by
  let : PartialOrder C₀(Y, B) := CStarAlgebra.spectralOrder _
  let : StarOrderedRing C₀(Y, B) := CStarAlgebra.spectralOrderedRing _
  let M := Suspension.c0Module P.obj.admissible.2.1 E Y
  have hd : 0 < e / 4 := by positivity
  obtain ⟨_, ⟨d, rfl⟩, hvd⟩ := Metric.mem_closure_iff.mp (M.mem_closure_right_range v) _ hd
  rw [dist_eq_norm] at hvd
  have hr : 0 < e / 4 / (‖v‖ + 1) := by positivity
  have hcu : ∃ h : C₀(P.space, ℂ), ‖h‖ ≤ 1 ∧ HasCompactSupport h ∧
      ∀ y, ‖P.centerHom h * d y - d y‖ ≤ e / 4 / (‖v‖ + 1) := by
    have hr4 : 0 < e / 4 / (‖v‖ + 1) / 4 := by positivity
    have htb : TotallyBounded (range d) := by
      have h1 : IsCompact (range (ZeroAtInftyContinuousMap.toOnePoint d)) :=
        isCompact_range (map_continuous _)
      refine h1.totallyBounded.subset ?_
      rintro _ ⟨y, rfl⟩
      exact ⟨(y : OnePoint Y), rfl⟩
    obtain ⟨t, -, ht, hcover⟩ := Metric.finite_approx_of_totallyBounded htb _ hr4
    have hnet (a : B) : ∃ f : C₀(P.space, ℂ), HasCompactSupport f ∧
        ∃ b : B, ‖a - P.centerHom f * b‖ < e / 4 / (‖v‖ + 1) / 4 := by
      obtain ⟨_, ⟨f, b, rfl⟩, hb⟩ := Metric.mem_closure_iff.mp (P.nondegenerate a) _
        (half_pos hr4)
      rw [dist_eq_norm] at hb
      have hd' : 0 < e / 4 / (‖v‖ + 1) / 4 / 2 / (‖b‖ + 1) := by positivity
      obtain ⟨K, hK, hsub⟩ := mem_cocompact.mp
        ((ZeroAtInftyContinuousMapClass.zero_at_infty f).eventually
          (Metric.ball_mem_nhds (0 : ℂ) hd'))
      obtain ⟨c, hc1, -, hc, hcb⟩ := exists_continuous_one_zero_of_isCompact hK isClosed_empty
        (disjoint_empty K)
      let w : C₀(P.space, ℂ) := ⟨⟨fun s => (c s : ℂ),
        Complex.continuous_ofReal.comp c.continuous⟩,
        (hc.comp_left (g := fun r : ℝ => (r : ℂ)) Complex.ofReal_zero).is_zero_at_infty⟩
      have hwf : ‖f - w * f‖ ≤ e / 4 / (‖v‖ + 1) / 4 / 2 / (‖b‖ + 1) := by
        rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
        refine (BoundedContinuousFunction.norm_le hd'.le).mpr fun s => ?_
        change ‖f s - (c s : ℂ) * f s‖ ≤ _
        by_cases hs : s ∈ K
        · rw [hc1 hs, Pi.one_apply, Complex.ofReal_one, one_mul, sub_self, norm_zero]
          exact hd'.le
        · have h0 : dist (f s) 0 < e / 4 / (‖v‖ + 1) / 4 / 2 / (‖b‖ + 1) := hsub hs
          rw [dist_zero_right] at h0
          have h2 : f s - (c s : ℂ) * f s = ((1 - c s : ℝ) : ℂ) * f s := by
            rw [Complex.ofReal_sub, Complex.ofReal_one, sub_mul, one_mul]
          rw [h2, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr (hcb s).2)]
          exact (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ (hcb s).1)).trans h0.le
      refine ⟨w * f, ?_, b, ?_⟩
      · exact (hc.comp_left (g := fun r : ℝ => (r : ℂ)) Complex.ofReal_zero).mul_right
      · have h1 : a - P.centerHom (w * f) * b =
            (a - P.centerHom f * b) + P.centerHom (f - w * f) * b := by
          rw [map_sub, sub_mul, sub_add_sub_cancel]
        rw [h1]
        refine lt_of_le_of_lt ((norm_add_le _ _).trans (add_le_add le_rfl
          ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
            ((norm_centerHom_le P _).trans hwf) (norm_nonneg b))))) ?_
        have h2 : e / 4 / (‖v‖ + 1) / 4 / 2 / (‖b‖ + 1) * ‖b‖ ≤
            e / 4 / (‖v‖ + 1) / 4 / 2 := by
          rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
          exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
            (half_pos hr4).le
        linarith
    choose f hfc b hfb using hnet
    let L : Set P.space := ⋃ a ∈ t, tsupport (f a)
    have hL : IsCompact L := ht.isCompact_biUnion fun a _ => hfc a
    obtain ⟨c, hc1, -, hc, hcb⟩ := exists_continuous_one_zero_of_isCompact hL isClosed_empty
      (disjoint_empty L)
    let h : C₀(P.space, ℂ) := ⟨⟨fun s => (c s : ℂ), Complex.continuous_ofReal.comp c.continuous⟩,
      (hc.comp_left (g := fun r : ℝ => (r : ℂ)) Complex.ofReal_zero).is_zero_at_infty⟩
    have hn : ‖h‖ ≤ 1 := by
      rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
      refine (BoundedContinuousFunction.norm_le zero_le_one).mpr fun s => ?_
      change ‖(c s : ℂ)‖ ≤ 1
      rw [Complex.norm_real, Real.norm_of_nonneg (hcb s).1]
      exact (hcb s).2
    refine ⟨h, hn, hc.comp_left (g := fun r : ℝ => (r : ℂ)) Complex.ofReal_zero, fun y => ?_⟩
    obtain ⟨a, ha⟩ := mem_iUnion.mp (hcover (mem_range_self y))
    obtain ⟨hat, hdist⟩ := mem_iUnion.mp ha
    have h1 : h * f a = f a := ZeroAtInftyContinuousMap.ext fun s => by
      change (c s : ℂ) * f a s = f a s
      by_cases hs : s ∈ tsupport (f a)
      · rw [hc1 (mem_biUnion hat hs), Pi.one_apply, Complex.ofReal_one, one_mul]
      · rw [image_eq_zero_of_notMem_tsupport hs, mul_zero]
    have h2 : ‖d y - P.centerHom (f a) * b a‖ ≤ e / 4 / (‖v‖ + 1) / 2 := by
      have h3 : d y - P.centerHom (f a) * b a = (d y - a) + (a - P.centerHom (f a) * b a) :=
        (sub_add_sub_cancel _ _ _).symm
      rw [h3]
      have h5 : ‖d y - a‖ ≤ e / 4 / (‖v‖ + 1) / 4 := by
        rw [← dist_eq_norm]
        exact (Metric.mem_ball.mp hdist).le
      exact (norm_add_le _ _).trans ((add_le_add h5 (hfb a).le).trans_eq (by ring))
    have h4 : P.centerHom h * d y - d y =
        P.centerHom h * (d y - P.centerHom (f a) * b a) - (d y - P.centerHom (f a) * b a) := by
      rw [mul_sub, ← mul_assoc, ← map_mul, h1, sub_sub_sub_cancel_right]
    rw [h4]
    refine (norm_sub_le _ _).trans ((add_le_add ((norm_mul_le _ _).trans
      (mul_le_of_le_one_left (norm_nonneg _) ((norm_centerHom_le P h).trans hn))) le_rfl).trans ?_)
    linarith
  obtain ⟨h, hn, hhc, hh⟩ := hcu
  have hC : IsCompact {y : Y | e / 4 / (‖v‖ + 1) / 2 ≤ ‖d y‖} :=
    isCompact_c0_superlevel d (half_pos hr)
  obtain ⟨φ, hφ1, -, hφ, hφb⟩ := exists_continuous_one_zero_of_isCompact hC isClosed_empty
    (disjoint_empty _)
  let K : C₀(Y × P.space, ℂ) := ⟨⟨fun p => (φ p.1 : ℂ) * h p.2,
    (Complex.continuous_ofReal.comp (φ.continuous.comp continuous_fst)).mul
      (h.continuous.comp continuous_snd)⟩, by
    refine (HasCompactSupport.intro (hφ.prod hhc) fun p hp => ?_).is_zero_at_infty
    change (φ p.1 : ℂ) * h p.2 = 0
    rcases not_and_or.mp (show ¬(p.1 ∈ tsupport φ ∧ p.2 ∈ tsupport h) from hp) with h1 | h1
    · rw [image_eq_zero_of_notMem_tsupport h1, Complex.ofReal_zero, zero_mul]
    · rw [image_eq_zero_of_notMem_tsupport h1, mul_zero]⟩
  have hs (y : Y) : slice y K = (φ y : ℂ) • h := ZeroAtInftyContinuousMap.ext fun _ => rfl
  have hφn (y : Y) : ‖(φ y : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (hφb y).1]
    exact (hφb y).2
  have hK (w : C₀(Y, E.V)) : ‖(show C₀(Y, E.V) from (multiplier P E K).val w)‖ ≤ 1 * ‖w‖ := by
    refine norm_multiplier_apply_le P E K w zero_le_one fun y => ?_
    refine (E.right_bound _ _).trans (mul_le_mul_of_nonneg_right
      ((norm_centerHom_le P _).trans ?_) (norm_nonneg _))
    rw [hs, norm_smul]
    exact (mul_le_mul (hφn y) hn (norm_nonneg _) zero_le_one).trans_eq (mul_one _)
  have hmid : ‖(show C₀(Y, E.V) from (multiplier P E K).val (M.right d v)) - M.right d v‖ ≤
      e / 4 := by
    rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
    refine (BoundedContinuousFunction.norm_le hd.le).mpr fun y => ?_
    change ‖E.right (P.centerHom (slice y K)) (E.right (d y) (v y)) - E.right (d y) (v y)‖ ≤ e / 4
    have h1 : E.right (P.centerHom (slice y K)) (E.right (d y) (v y)) - E.right (d y) (v y) =
        E.right (d y * P.centerHom (slice y K) - d y) (v y) := by
      rw [map_sub, sub_apply, E.right_mul]
    rw [h1]
    have h2 : ‖d y * P.centerHom (slice y K) - d y‖ ≤ e / 4 / (‖v‖ + 1) := by
      rw [← (P.central (slice y K) (d y)).eq, hs]
      by_cases hy : y ∈ {y : Y | e / 4 / (‖v‖ + 1) / 2 ≤ ‖d y‖}
      · rw [hφ1 hy, Pi.one_apply, Complex.ofReal_one, one_smul]
        exact hh y
      · have h3 : ‖d y‖ < e / 4 / (‖v‖ + 1) / 2 := lt_of_not_ge hy
        have h5 : ‖P.centerHom ((φ y : ℂ) • h) * d y‖ ≤ ‖d y‖ := by
          refine (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _)
            ((norm_centerHom_le P _).trans ?_))
          rw [norm_smul]
          exact (mul_le_mul (hφn y) hn (norm_nonneg _) zero_le_one).trans_eq (mul_one _)
        exact (norm_sub_le _ _).trans ((add_le_add h5 le_rfl).trans (by linarith))
    refine (E.right_bound _ _).trans ?_
    refine (mul_le_mul h2 (BoundedContinuousFunction.norm_coe_le_norm v.toBCF y) (norm_nonneg _)
      hr.le).trans ?_
    rw [ZeroAtInftyContinuousMap.norm_toBCF_eq_norm, div_mul_eq_mul_div,
      div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hd.le
  refine ⟨K, ?_⟩
  have h1 : (show C₀(Y, E.V) from (multiplier P E K).val v) - v =
      (show C₀(Y, E.V) from (multiplier P E K).val (v - M.right d v)) +
        ((show C₀(Y, E.V) from (multiplier P E K).val (M.right d v)) - M.right d v) +
        (M.right d v - v) := by
    rw [map_sub]
    change _ = _ - _ + (_ - _) + (_ - v)
    abel
  have h2 := hK (v - M.right d v)
  rw [one_mul] at h2
  have h3 : ‖M.right d v - v‖ ≤ e / 4 := by
    rw [norm_sub_rev]
    exact hvd.le
  rw [h1]
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
    (add_le_add (h2.trans hvd.le) hmid)) h3).trans (by linarith))

end Bost.Criterion.GammaLift
