module

public import Bost.LocallyCompact.CosetTimeKernel
public import Bost.An.Conn.Layer

@[expose] public section

noncomputable section
open Set MeasureTheory Filter Metric
open scoped ContDiff

namespace Bost.LocallyCompact

theorem integrable_timeWeight_mul {K g : ℝ × ℝ → ℝ} {S : Set (ℝ × ℝ)}
    (hS : IsCompact S) (hK : Integrable K) (hzero : ∀ z ∉ S, K z = 0) (hg : Continuous g) :
    Integrable (fun z => K z*g z) := by
  obtain ⟨C,hC⟩ := hS.exists_bound_of_continuousOn hg.continuousOn
  refine (hK.norm.const_mul (max 0 C)).mono' (hK.aestronglyMeasurable.mul hg.aestronglyMeasurable) ?_
  exact Eventually.of_forall fun z => by
    by_cases hz : z ∈ S
    · rw [norm_mul,mul_comm]
      exact mul_le_mul_of_nonneg_right ((hC z hz).trans (le_max_right _ _)) (norm_nonneg _)
    · simp [hzero z hz]

theorem hasDerivAt_timeWeight_integral {K : ℝ × ℝ → ℝ} {S : Set (ℝ × ℝ)}
    (hS : IsCompact S) (hK : Integrable K) (hzero : ∀ z ∉ S, K z = 0)
    {g D : ℝ × (ℝ × ℝ) → ℝ} (hg : Continuous g) (hD : Continuous D)
    (hder : ∀ x z, HasDerivAt (fun t => g (t,z)) (D (x,z)) x) (x : ℝ) :
    HasDerivAt (fun x => ∫ z, K z*g (x,z)) (∫ z, K z*D (x,z)) x := by
  obtain ⟨C,hC⟩ := ((isCompact_closedBall x 1).prod hS).exists_bound_of_continuousOn hD.continuousOn
  have hgi (x : ℝ) : Integrable (fun z => K z*g (x,z)) := integrable_timeWeight_mul hS hK hzero
    (hg.comp (continuous_const.prodMk continuous_id))
  have hDi : Integrable (fun z => K z*D (x,z)) := integrable_timeWeight_mul hS hK hzero
    (hD.comp (continuous_const.prodMk continuous_id))
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun t z => K z*g (t,z))
    (F' := fun t z => K z*D (t,z)) (bound := fun z => max 0 C*‖K z‖)
    (closedBall_mem_nhds x (by norm_num : 0 < (1:ℝ)))
    (Eventually.of_forall fun t => (hgi t).aestronglyMeasurable) (hgi x) hDi.aestronglyMeasurable ?_
    (hK.norm.const_mul _) (Eventually.of_forall fun z t _ => (hder t z).const_mul _)).2
  exact Eventually.of_forall fun z t ht => by
    by_cases hz : z ∈ S
    · rw [norm_mul,mul_comm]
      exact mul_le_mul_of_nonneg_right ((hC (t,z) ⟨ht,hz⟩).trans (le_max_right _ _)) (norm_nonneg _)
    · simp [hzero z hz]

theorem timeWeight_integral_pd {K : ℝ × ℝ → ℝ} {S : Set (ℝ × ℝ)}
    (hS : IsCompact S) (hK : Integrable K) (hzero : ∀ z ∉ S, K z = 0)
    {g : (ℤ → ℝ) → (ℝ × ℝ) → ℝ} (v : ℤ → ℝ) (i : ℤ)
    (hg : ContDiff ℝ ∞ fun z : ℝ × (ℝ × ℝ) => g (Function.update v i z.1) z.2) :
    Bost.An.Gr.pd i (fun w => ∫ z, K z*g w z) v = ∫ z, K z*Bost.An.Gr.pd i (fun w => g w z) v ∧
    Integrable (fun z => K z*Bost.An.Gr.pd i (fun w => g w z) v) := by
  let F := fun z : ℝ × (ℝ × ℝ) => g (Function.update v i z.1) z.2
  let D := fun z => fderiv ℝ F z ((1,0) : ℝ × (ℝ × ℝ))
  have hc : Continuous D := (hg.continuous_fderiv (by simp)).clm_apply continuous_const
  have hd (x : ℝ) (z : ℝ × ℝ) : HasDerivAt (fun t => F (t,z)) (D (x,z)) x := by
    have h : HasDerivAt (fun t : ℝ => (t,z)) (1,0) x :=
      (hasDerivAt_id x).prodMk (hasDerivAt_const _ _)
    exact (((hg.differentiable (by simp)) (x,z)).hasFDerivAt).comp_hasDerivAt x h
  have he (z : ℝ × ℝ) : Bost.An.Gr.pd i (fun w => g w z) v = D (v i,z) := (hd _ _).deriv
  simp_rw [he]
  exact ⟨(hasDerivAt_timeWeight_integral hS hK hzero hg.continuous hc hd (v i)).deriv,
    integrable_timeWeight_mul hS hK hzero (hc.comp (continuous_const.prodMk continuous_id))⟩

theorem contDiff_timeWeight_integral {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [ProperSpace U] {K : ℝ × ℝ → ℝ} {S : Set (ℝ × ℝ)}
    (hS : IsCompact S) (hK : Integrable K) (hKm : Measurable K) (hzero : ∀ z ∉ S, K z = 0)
    {g : U × (ℝ × ℝ) → ℝ} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (fun x => ∫ z, K z*g (x,z)) := by
  let positiveMeasure := (volume : Measure (ℝ × ℝ)).withDensity fun z => ENNReal.ofReal (K z)
  let negativeMeasure := (volume : Measure (ℝ × ℝ)).withDensity fun z => ENNReal.ofReal (-K z)
  let : IsFiniteMeasure positiveMeasure := isFiniteMeasure_withDensity_ofReal hK.2
  let : IsFiniteMeasure negativeMeasure := isFiniteMeasure_withDensity_ofReal hK.neg.2
  have hiPos : Integrable (fun z => max (K z) 0) := hK.pos_part
  have hiNeg : Integrable (fun z => max (-K z) 0) := hK.neg_part
  have he (x : U) : (∫ z, K z*g (x,z)) = (∫ z in S, g (x,z) ∂positiveMeasure) - ∫ z in S, g (x,z) ∂negativeMeasure := by
    have hkmNeg : Measurable (fun z => ENNReal.ofReal (-K z)) := hKm.neg.ennreal_ofReal
    dsimp only [positiveMeasure,negativeMeasure]
    rw [setIntegral_withDensity_eq_setIntegral_toReal_smul hKm.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)
      _ hS.measurableSet, setIntegral_withDensity_eq_setIntegral_toReal_smul hkmNeg
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) _ hS.measurableSet]
    simp only [ENNReal.toReal_ofReal', smul_eq_mul]
    have hpos (z : ℝ × ℝ) (hz : z ∉ S) : max (K z) 0 = 0 := by rw [hzero z hz,max_self]
    have hneg (z : ℝ × ℝ) (hz : z ∉ S) : max (-K z) 0 = 0 := by rw [hzero z hz,neg_zero,max_self]
    have hcx : Continuous (fun z : ℝ × ℝ => g (x,z)) :=
      hg.continuous.comp (continuous_const.prodMk continuous_id)
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => by rw [hpos z hz,zero_mul]),
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => by rw [hneg z hz,zero_mul]),
      ← integral_sub (integrable_timeWeight_mul hS hiPos hpos hcx) (integrable_timeWeight_mul hS hiNeg hneg hcx)]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    dsimp only
    by_cases hz : 0 ≤ K z
    · simp [max_eq_left hz, max_eq_right (neg_nonpos.mpr hz)]
    · rw [max_eq_right (le_of_not_ge hz),max_eq_left (neg_nonneg.mpr (le_of_not_ge hz))]
      ring
  simp_rw [he]
  exact (OAI.ScalarConductivity.contDiff_compact_integral (μ := positiveMeasure) hg hS).sub
    (OAI.ScalarConductivity.contDiff_compact_integral (μ := negativeMeasure) hg hS)

open Bost.An Bost.An.Cn

variable {G : Type*} [Group G]

def cosetLayerCoefficient (F : SmoothField G) (K : F.Lab → F.Lab → ℝ)
    (kernel : ℝ × ℝ → ℝ) (E : ℝ → ℝ) (v : ℤ → ℝ) (b : ℤ → G) (s : ℝ) (i : ℤ) : ℝ :=
  -(∫ z, kernel z * layF F K E b s i v z)

theorem cosetLayerCoefficient_smooth (F : SmoothField G) (K : F.Lab → F.Lab → ℝ)
    {kernel : ℝ × ℝ → ℝ} {S : Set (ℝ × ℝ)} (hS : IsCompact S) (hK : Integrable kernel)
    (hKm : Measurable kernel) (hzero : ∀ z ∉ S, kernel z = 0)
    {E : ℝ → ℝ} (hE : ContDiff ℝ ∞ E) {b : ℤ → G} (hb : Tame b)
    (T : Finset ℤ) (v : ℤ → ℝ) (i : ℤ) :
    ContDiff ℝ ∞ fun x : (T → ℝ) × ℝ => cosetLayerCoefficient F K kernel E
      (Function.updateFinset v T x.1) b x.2 i := by
  have hh := layF_smooth F K hb hE
    (w := fun z : ((T → ℝ) × ℝ) × (ℝ × ℝ) => Function.updateFinset v T z.1.1)
    (fun k => (Gr.contDiff_updateFinset_apply T v k).comp (contDiff_fst.comp contDiff_fst))
    (contDiff_snd.comp contDiff_fst) i contDiff_snd
  exact (contDiff_timeWeight_integral hS hK hKm hzero hh).neg

theorem cosetLayerCoefficient_jump (F : SmoothField G) (K : F.Lab → F.Lab → ℝ)
    (kernel : ℝ × ℝ → ℝ) (E : ℝ → ℝ) (v : ℤ → ℝ) {b : ℤ → G} (s : ℝ) (i : ℤ)
    (hi : b i = b (i+1)) : cosetLayerCoefficient F K kernel E v b s i = 0 := by
  have hh (t : ℝ) : dY F E v b i t = 0 := by
    ext j
    simp [dY_eq, jmp_eq_zero hi, Dd]
  simp [cosetLayerCoefficient,layF,hh,pair_zero_left]

theorem cosetLayerCoefficient_time (F : SmoothField G) (K : F.Lab → F.Lab → ℝ)
    (kernel : ℝ × ℝ → ℝ) (E : ℝ → ℝ) (v : ℤ → ℝ) (b : ℤ → G) (s c : ℝ) (i : ℤ) :
    cosetLayerCoefficient F K kernel E (fun k => v k+c) b (s+c) i =
      cosetLayerCoefficient F K kernel E v b s i := by
  have hY (t : ℝ) : dY F E (fun k => v k+c) b i (t+c) = dY F E v b i t := by
    ext j
    simp only [dY_eq,add_sub_add_right_eq_sub,avg_time]
  simp only [cosetLayerCoefficient,layF,add_right_comm s c,hY,avg_time]

theorem cosetLayerCoefficient_shift (F : SmoothField G) (K : F.Lab → F.Lab → ℝ)
    (kernel : ℝ × ℝ → ℝ) (E : ℝ → ℝ) (v : ℤ → ℝ) {b : ℤ → G} (hb : Tame b) (s : ℝ) (i m : ℤ) :
    cosetLayerCoefficient F K kernel E (fun k => v (k+m)) (fun k => b (k+m)) s i =
      cosetLayerCoefficient F K kernel E v b s (i+m) := by
  have hY (t : ℝ) : dY F E (fun k => v (k+m)) (fun k => b (k+m)) i t = dY F E v b (i+m) t := by
    ext j
    simp only [dY_eq,avg_shift hb,jmp,add_right_comm i 1 m]
  simp only [cosetLayerCoefficient,layF,hY,avg_shift hb]

theorem cosetLayerCoefficient_left (F : SmoothField G) (K : F.Lab → F.Lab → ℝ)
    (hKg : ∀ (g : G) i j, K (g • i) (g • j) = K i j)
    (kernel : ℝ × ℝ → ℝ) (E : ℝ → ℝ) (v : ℤ → ℝ) {b : ℤ → G} (hb : Tame b)
    (s : ℝ) (i : ℤ) (g : G) :
    cosetLayerCoefficient F K kernel E v (fun k => g*b k) s i =
      cosetLayerCoefficient F K kernel E v b s i := by
  have he (z : ℝ × ℝ) : layF F K E (fun k => g*b k) s i v z = layF F K E b s i v z := by
    unfold layF pair
    let e : Equiv.Perm F.Lab := MulAction.toPerm g
    rw [← finsum_comp_equiv e]
    refine finsum_congr fun o => ?_
    rw [← finsum_comp_equiv e]
    exact finsum_congr fun j => by
      simp only [e,MulAction.toPerm_apply,hKg,dY_left F hb,avg_left hb,F.equivar]
  simp only [cosetLayerCoefficient,he]

theorem cosetLayerCoefficient_away (F : SmoothField G) (K : F.Lab → F.Lab → ℝ)
    (kernel : ℝ × ℝ → ℝ) (E : ℝ → ℝ) (v : ℤ → ℝ) {b : ℤ → G} (hb : Tame b)
    (s : ℝ) (i k : ℤ) (c : G) (hi : i < k-1 ∨ k < i) :
    cosetLayerCoefficient F K kernel E (insV k v) (insB k c b) s i =
      cosetLayerCoefficient F K kernel E v b s (if i < k then i else i-1) := by
  have he (t : ℝ) : dY F E (insV k v) (insB k c b) i t =
      dY F E v b (if i < k then i else i-1) t := by
    ext j
    simp only [dY_eq,avg_ins hb]
    rcases hi with hi | hi
    · simp only [ite_eq_left (show i < k by omega),insV_lt v (show i < k by omega),jmp_ins_lt c b hi]
    · simp only [ite_eq_right (show ¬ i < k by omega),insV_ge v hi.le,jmp_ins_gt c b hi]
  simp only [cosetLayerCoefficient,layF,avg_ins hb,he]

theorem cosetLayerCoefficient_face (F : SmoothField G) (K : F.Lab → F.Lab → ℝ)
    {kernel : ℝ × ℝ → ℝ} {S : Set (ℝ × ℝ)} (hS : IsCompact S) (hK : Integrable kernel)
    (hzero : ∀ z ∉ S, kernel z = 0) {E : ℝ → ℝ} (hE : ContDiff ℝ ∞ E)
    (v : ℤ → ℝ) {b : ℤ → G} (hb : Tame b) (s : ℝ) (k : ℤ) (c : G) :
    cosetLayerCoefficient F K kernel E (insV k v) (insB k c b) s (k-1) +
      cosetLayerCoefficient F K kernel E (insV k v) (insB k c b) s k =
      cosetLayerCoefficient F K kernel E v b s (k-1) := by
  classical
  have hI (i : ℤ) : Integrable (fun z => kernel z * layF F K E (insB k c b) s i (insV k v) z) :=
    integrable_timeWeight_mul hS hK hzero (layF_smooth F K (hb.ins k c) hE
      (w := fun _ => insV k v) (fun _ => contDiff_const) contDiff_const i contDiff_id).continuous
  obtain ⟨T,hT⟩ := Y_labels F hb
  obtain ⟨U,hU⟩ := Y_labels F (hb.ins k c)
  let I₀ := T ∪ U
  have h₁ (o : F.Lab) (ho : o ∉ I₀) := hT o (fun h => ho (Finset.mem_union_left _ h))
  have h₂ (o : F.Lab) (ho : o ∉ I₀) := hU o (fun h => ho (Finset.mem_union_right _ h))
  have he (z : ℝ × ℝ) : layF F K E (insB k c b) s (k-1) (insV k v) z +
      layF F K E (insB k c b) s k (insV k v) z = layF F K E b s (k-1) v z := by
    unfold layF
    rw [pair_fin K _ _ I₀ (fun o ho => (h₂ o ho _ _ _ _).2.2.1) (fun o ho => (h₂ o ho _ _ _ 0).1),
      pair_fin K _ _ I₀ (fun o ho => (h₂ o ho _ _ _ _).2.2.1) (fun o ho => (h₂ o ho _ _ _ 0).1),
      pair_fin K _ _ I₀ (fun o ho => (h₁ o ho _ _ _ _).2.2.1) (fun o ho => (h₁ o ho _ _ _ 0).1),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun o _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [avg_ins hb, ← add_mul, ← mul_add, dY_add_face F hb]
  unfold cosetLayerCoefficient
  rw [← neg_add, ← integral_add (hI _) (hI _)]
  congr 1
  exact integral_congr_ae (Eventually.of_forall fun z => by dsimp only; rw [← mul_add, he])

theorem cosetLayer_curvature (F : SmoothField G) (K : F.Lab → F.Lab → ℝ)
    {kernel : ℝ × ℝ → ℝ} {S : Set (ℝ × ℝ)} (hS : IsCompact S) (hK : Integrable kernel)
    (hzero : ∀ z ∉ S, kernel z = 0) {E : ℝ → ℝ} (hE : ContDiff ℝ ∞ E)
    (v : ℤ → ℝ) {b : ℤ → G} (hb : Tame b) (s : ℝ) (i j : ℤ) :
    Conn.pd (fun w => cosetLayerCoefficient F K kernel E w b s j) i v -
      Conn.pd (fun w => cosetLayerCoefficient F K kernel E w b s i) j v =
      ∫ z, kernel z * (layD F K E b s i j v z - layD F K E b s j i v z) := by
  have hh (i j : ℤ) :
      Conn.pd (fun w => cosetLayerCoefficient F K kernel E w b s j) i v =
        -(∫ z, kernel z * Gr.pd i (fun w => layF F K E b s j w z) v) ∧
      Integrable (fun z => kernel z * Gr.pd i (fun w => layF F K E b s j w z) v) := by
    have h := timeWeight_integral_pd hS hK hzero v i (g := layF F K E b s j)
      (layF_smooth F K hb hE (w := fun z : ℝ × (ℝ × ℝ) => Function.update v i z.1)
        (fun k => by
          by_cases he : k = i
          · subst k; simpa only [Function.update_self] using contDiff_fst
          · simpa only [Function.update_of_ne he] using contDiff_const (c := v k))
        contDiff_const j contDiff_snd)
    refine ⟨?_,h.2⟩
    change deriv (-(fun t => ∫ z, kernel z*layF F K E b s j (Function.update v i t) z)) (v i) = _
    rw [deriv.neg]
    exact congrArg Neg.neg h.1
  rw [(hh i j).1,(hh j i).1,neg_sub_neg, ← integral_sub (hh j i).2 (hh i j).2]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  dsimp only
  rw [← mul_sub, layF_pd F K hb hE]

end Bost.LocallyCompact
