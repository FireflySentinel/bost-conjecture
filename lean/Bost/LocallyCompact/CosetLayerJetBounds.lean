module

public import Bost.LocallyCompact.CosetLayerContraction
public import Bost.An.Conn.VectorBound

@[expose] public section

noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff

namespace Bost.LocallyCompact

open Bost.An Bost.An.Cn

variable {G : Type*} [Group G]

theorem abs_bil_cv_le (F : SmoothField G) (K : F.Lab → F.Lab → ℝ)
    (hK : ∀ i j, |K i j| ≤ 1) {E₀ : ℝ → ℝ} {δ t B : ℝ}
    (hδ : 0 < δ) (hE₀ : Dist E₀ t) (hB : 0 ≤ B) (hF : Var.Control 3 B F.Y)
    {v : ℤ → ℝ} (hv : Monotone v) {b : ℤ → G} (hb : Tame b) (s : ℝ) (z : ℝ×ℝ)
    (l m : List Var.Axis) (hlm : l.length + m.length ≤ 3) :
    |Var.bil F K (cv δ E₀) b l m v s z| ≤ (Var.jetC*B)^2*(max 1 δ⁻¹)^3 := by
  let E := cv δ E₀
  obtain ⟨S,hS⟩ := Var.J_labels F (E := E) hb
  have hd : 0 ≤ δ⁻¹ := inv_nonneg.mpr hδ.le
  have hD : 1 ≤ max 1 δ⁻¹ := le_max_left _ _
  have hJ (u : ℝ) (a : List Var.Axis) (ha : a.length ≤ 3) :
      (∑ i ∈ S, |Var.J F E b a v u i|) ≤ Var.jetC*(δ⁻¹)^a.length*B :=
    Var.vector_bound hδ hb hv hE₀ hB (fun o S => F.smooth S o) F.finite_supp hF u a ha S
  refine (pair_abs_fin hK (hS l v _) (hS m v _)).trans ?_
  refine (mul_le_mul (hJ _ l (by omega)) (hJ _ m (by omega))
    (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    (mul_nonneg (mul_nonneg (zero_le_one.trans Var.jetC_one) (pow_nonneg hd _)) hB)).trans ?_
  calc
    _ = (Var.jetC*B)^2*(δ⁻¹)^(l.length+m.length) := by rw [pow_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((pow_le_pow_left₀ hd (le_max_right _ _) _).trans (pow_le_pow_right₀ hD hlm)) (sq_nonneg _)

private theorem pd_bil (F : SmoothField G) (K : F.Lab → F.Lab → ℝ)
    {E : ℝ → ℝ} (hs : ContDiff ℝ ∞ E) {b : ℤ → G} (hb : Tame b)
    (v : ℤ → ℝ) (s : ℝ) (z : ℝ×ℝ) (i : ℤ) (l m : List Var.Axis) :
    Gr.pd i (fun w => Var.bil F K E b l m w s z) v =
      Var.bil F K E b (some i::l) m v s z + Var.bil F K E b l (some i::m) v s z := by
  simpa only [Gr.pd,Var.V,Var.U,Function.update_eq_self] using
    (Var.bil_shift F K hb hs l m (some i) v s (v i) z).deriv

private theorem smooth_bil_update (F : SmoothField G) (K : F.Lab → F.Lab → ℝ)
    {E : ℝ → ℝ} (hs : ContDiff ℝ ∞ E) {b : ℤ → G} (hb : Tame b)
    (v : ℤ → ℝ) (s : ℝ) (i : ℤ) (l m : List Var.Axis) :
    ContDiff ℝ ∞ (fun z : ℝ × (ℝ×ℝ) => Var.bil F K E b l m (Function.update v i z.1) s z.2) := by
  refine Var.bil_smooth F K hb hs l m (fun j => ?_) contDiff_const contDiff_snd
  by_cases h : j = i
  · subst j
    simpa only [Function.update_self] using contDiff_fst
  · simpa only [Function.update_of_ne h] using contDiff_const (c := v j)

private theorem abs_weighted_integral_le (k h : ℝ×ℝ → ℝ) (hk : Integrable k)
    (hh : Integrable (fun z => k z*h z)) {M : ℝ} (hM : ∀ z, |h z| ≤ M) :
    |∫ z, k z*h z| ≤ M*∫ z, |k z| := by
  change ‖∫ z, k z*h z‖ ≤ _
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [← integral_const_mul]
  refine integral_mono hh.norm (hk.abs.const_mul _) (fun z => ?_)
  rw [Real.norm_eq_abs,abs_mul,mul_comm M]
  exact mul_le_mul_of_nonneg_left (hM z) (abs_nonneg _)

theorem integral_sampledTimeWeight_abs_le {d C : ℝ} (hd : 0 < d) (ds : List ℝ) (hds : ∀ e ∈ ds, 0 < e)
    (hsize : ds.sum+d ≤ 1/4) (hC : 0 ≤ C)
    (hbound : ∀ z, |sampledTimeWeight d (timeCentreChain (-1/2) ds) z| ≤ C) :
    (∫ z, |sampledTimeWeight d (timeCentreChain (-1/2) ds) z|) ≤ C := by
  let σ := timeCentreChain (-1/2) ds
  let : IsProbabilityMeasure σ := timeCentreChain_probability (-1/2) ds hds
  have hs := ae_timeCentreChain_mem_Icc (-1/2) ds hds
  let k := sampledTimeWeight d σ
  have hk : Integrable k := (sampledTimeWeight_integrable hd σ hs).1
  have hz (z : ℝ×ℝ) (hz : z ∉ box) : k z = 0 := by
    by_contra h
    obtain ⟨ht,hu⟩ := sampledTimeWeight_support hd σ hs h
    exact hz ⟨⟨by linarith [ht.1],by linarith [ht.2]⟩,⟨by linarith [hu.1],by linarith [hu.2]⟩⟩
  have hbox : (volume.real box) = 1/4 := by
    rw [Measure.real,box,Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Icc]
    norm_num
  have hmeasure : volume box ≠ ⊤ := box_compact.measure_lt_top.ne
  have hconst : Integrable (fun _ : ℝ×ℝ => C) (volume.restrict box) := by
    rw [integrable_const_iff]
    exact Or.inr (isFiniteMeasure_restrict.mpr hmeasure)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := box) (fun z hz' => by
    change |k z| = 0
    rw [hz z hz',abs_zero])]
  apply (integral_mono hk.abs.integrableOn hconst hbound).trans
  rw [setIntegral_const,hbox,smul_eq_mul]
  linarith

theorem cosetLayerConnection_M_bil (F : SmoothField G) (K : F.Lab → F.Lab → ℝ)
    (hKg : ∀ (g : G) i j, K (g • i) (g • j) = K i j)
    (k : ℝ×ℝ → ℝ) (hk : Integrable k) (hkm : Measurable k) (hzero : ∀ z ∉ box, k z = 0)
    {E : ℝ → ℝ} (hs : ContDiff ℝ ∞ E) {t : ℝ} (hE : Dist E t) (ht : t < 1/8)
    (v : ℤ → ℝ) {b : ℤ → G} (hb : Tame b) (s : ℝ) (i j : ℤ) :
    (cosetLayerConnection F K hKg k hk hkm hzero E hs hE ht).M v b s i j =
      ∫ z, k z * (Var.bil F K E b [some i] [some j] v s z - Var.bil F K E b [some j] [some i] v s z) := by
  simp only [Conn.M,cosetLayerConnection,hb,ite_true]
  rw [cosetLayer_curvature F K box_compact hk hzero hs v hb s i j]
  simp only [layD,Var.bil,Var.J_cut F hb hs]

theorem cosetLayerConnection_beta_bil (F : SmoothField G) (K : F.Lab → F.Lab → ℝ)
    (hKg : ∀ (g : G) i j, K (g • i) (g • j) = K i j)
    (k : ℝ×ℝ → ℝ) (hk : Integrable k) (hkm : Measurable k) (hzero : ∀ z ∉ box, k z = 0)
    {E : ℝ → ℝ} (hs : ContDiff ℝ ∞ E) {t : ℝ} (hE : Dist E t) (ht : t < 1/8)
    (v : ℤ → ℝ) {b : ℤ → G} (hb : Tame b) (s : ℝ) (i : ℤ) :
    (cosetLayerConnection F K hKg k hk hkm hzero E hs hE ht).beta v b s i =
      ∫ z, k z * (Var.bil F K E b [none] [some i] v s z - Var.bil F K E b [some i] [none] v s z) := by
  rw [cosetLayerConnection_beta F K hKg k hk hkm hzero E hs hE ht v hb s i]
  simp only [Var.bil,Var.J_time,Var.J_cut F hb hs]

theorem cosetLayerConnection_auxiliary_le (F : SmoothField G) (K : F.Lab → F.Lab → ℝ)
    (hKg : ∀ (g : G) i j, K (g • i) (g • j) = K i j) (hK : ∀ i j, |K i j| ≤ 1)
    (k : ℝ×ℝ → ℝ) (hk : Integrable k) (hkm : Measurable k) (hzero : ∀ z ∉ box, k z = 0)
    {E₀ : ℝ → ℝ} {δ t B : ℝ} (hδ : 0 < δ) (hE₀ : Dist E₀ t) (ht : t+δ < 1/8)
    (hB : 0 ≤ B) (hF : Var.Control 3 B F.Y)
    {v : ℤ → ℝ} (hv : Monotone v) {b : ℤ → G} (hb : Tame b) (s : ℝ) (i j l : ℤ) :
    let C := cosetLayerConnection F K hKg k hk hkm hzero (cv δ E₀)
      (cv_smooth hδ hE₀.locInt) (hE₀.cv hδ) ht
    let M := (Var.jetC*B)^2*(max 1 δ⁻¹)^3*(∫ z, |k z|)
    |C.a v b s i| ≤ M ∧
      |Conn.pd (fun w => C.M w b s i j) l v| ≤ 4*M ∧
      |Conn.pd (fun w => C.beta w b s i) l v| ≤ 4*M := by
  dsimp only
  let E := cv δ E₀
  let hc := cv_smooth hδ hE₀.locInt
  let C := cosetLayerConnection F K hKg k hk hkm hzero E hc (hE₀.cv hδ) ht
  let M₀ := (Var.jetC*B)^2*(max 1 δ⁻¹)^3
  have hb₀ (a c : List Var.Axis) (h : a.length+c.length ≤ 3) (z : ℝ×ℝ) :
      |Var.bil F K E b a c v s z| ≤ M₀ :=
    abs_bil_cv_le F K hK hδ hE₀ hB hF hv hb s z a c h
  have hi (a c : List Var.Axis) : Integrable (fun z => k z*Var.bil F K E b a c v s z) :=
    integrable_timeWeight_mul box_compact hk hzero
      (Var.bil_smooth F K hb hc a c (w := fun _ : ℝ×ℝ => v)
        (fun _ => contDiff_const) (s := fun _ => s) contDiff_const contDiff_id).continuous
  have hsingle : |C.a v b s i| ≤ M₀*(∫ z, |k z|) := by
    simp only [C,cosetLayerConnection,hb,ite_true]
    change |-(∫ z, k z*layF F K E b s i v z)| ≤ _
    rw [abs_neg]
    have he (z : ℝ×ℝ) : Var.bil F K E b [some i] [] v s z = layF F K E b s i v z := by
      unfold Var.bil
      rw [Var.J_cut F hb hc]
      rfl
    simpa only [he] using
      abs_weighted_integral_le _ _ hk (hi [some i] []) (hb₀ [some i] [] (by simp))
  have hdif (a c e f : List Var.Axis) (h₁ : a.length+c.length ≤ 2) (h₂ : e.length+f.length ≤ 2) :
      |Conn.pd (fun w => ∫ z, k z*(Var.bil F K E b a c w s z - Var.bil F K E b e f w s z)) l v| ≤
        4*(M₀*(∫ z, |k z|)) := by
    let h := fun w z => Var.bil F K E b a c w s z - Var.bil F K E b e f w s z
    have hs := (smooth_bil_update F K hc hb v s l a c).sub (smooth_bil_update F K hc hb v s l e f)
    obtain ⟨he,hI⟩ := timeWeight_integral_pd box_compact hk hzero v l (g := h) hs
    change |Gr.pd l (fun w => ∫ z, k z*h w z) v| ≤ _
    rw [he]
    have hb' (p q : List Var.Axis) (z : ℝ×ℝ) :
        DifferentiableAt ℝ (fun t => Var.bil F K E b p q (Function.update v l t) s z) (v l) := by
      simpa only [Var.V,Var.U] using (Var.bil_shift F K hb hc p q (some l) v s (v l) z).differentiableAt
    have he' (z : ℝ×ℝ) : Gr.pd l (fun w => h w z) v =
        (Var.bil F K E b (some l::a) c v s z + Var.bil F K E b a (some l::c) v s z) -
          (Var.bil F K E b (some l::e) f v s z + Var.bil F K E b e (some l::f) v s z) := by
      change deriv (fun t => Var.bil F K E b a c (Function.update v l t) s z -
        Var.bil F K E b e f (Function.update v l t) s z) (v l) = _
      rw [deriv_fun_sub (hb' a c z) (hb' e f z)]
      exact congrArg₂ (· - ·) (pd_bil F K hc hb v s z l a c) (pd_bil F K hc hb v s z l e f)
    refine (abs_weighted_integral_le _ _ hk hI (M := 4*M₀) (fun z => ?_)).trans_eq (by ring)
    rw [he' z]
    exact ((abs_sub _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add (hb₀ _ _ (by simp; omega) z) (hb₀ _ _ (by simp; omega) z)))
      ((abs_add_le _ _).trans (add_le_add (hb₀ _ _ (by simp; omega) z) (hb₀ _ _ (by simp; omega) z))))).trans_eq (by ring)
  refine ⟨hsingle,?_ ,?_⟩
  · change |Conn.pd (fun w => C.M w b s i j) l v| ≤ _
    rw [show (fun w => C.M w b s i j) = _ from funext fun w =>
      cosetLayerConnection_M_bil F K hKg k hk hkm hzero hc (hE₀.cv hδ) ht w hb s i j]
    exact hdif [some i] [some j] [some j] [some i] (by simp) (by simp)
  · change |Conn.pd (fun w => C.beta w b s i) l v| ≤ _
    rw [show (fun w => C.beta w b s i) = _ from funext fun w =>
      cosetLayerConnection_beta_bil F K hKg k hk hkm hzero hc (hE₀.cv hδ) ht w hb s i]
    exact hdif [none] [some i] [some i] [none] (by simp) (by simp)

theorem cdfSampledLayerConnection_auxiliary_le (F : SmoothField G) (K : F.Lab → F.Lab → ℝ)
    (hKg : ∀ (g : G) i j, K (g • i) (g • j) = K i j) (hK : ∀ i j, |K i j| ≤ 1)
    {d : ℝ} (hd : 0 < d) (ds : List ℝ) (hds : ∀ e ∈ ds, 0 < e) (hsize : ds.sum+d ≤ 1/4)
    (δ : ℕ → ℝ) (hδ : ∀ j, 0 < δ j) (j : ℕ) (ht : (∑ k ∈ Finset.range (j+1), δ k) < 1/8)
    {B U : ℝ} (hB : 0 ≤ B) (hF : Var.Control 3 B F.Y)
    (hU : (∫ z, |sampledTimeWeight d (timeCentreChain (-1/2) ds) z|) ≤ U)
    {v : ℤ → ℝ} (hv : Monotone v) {b : ℤ → G} (hb : Tame b) (s : ℝ) (i p l : ℤ) :
    let C := sampledLayerConnection F K hKg hd ds hds hsize (cdf δ j) (cdf_smooth hδ j) (cdf_dist' hδ j) ht
    let M := (Var.jetC*B)^2*(max 1 (δ j)⁻¹)^3*U
    |C.a v b s i| ≤ M ∧
      |Conn.pd (fun w => C.M w b s i p) l v| ≤ 4*M ∧
      |Conn.pd (fun w => C.beta w b s i) l v| ≤ 4*M := by
  dsimp only
  let σ := timeCentreChain (-1/2) ds
  let : IsProbabilityMeasure σ := timeCentreChain_probability (-1/2) ds hds
  have hσ := ae_timeCentreChain_mem_Icc (-1/2) ds hds
  let k := sampledTimeWeight d σ
  have hk := (sampledTimeWeight_integrable hd σ hσ).1
  have hm := measurable_sampledTimeWeight hd σ
  have hz (z : ℝ×ℝ) (hz : z ∉ box) : k z = 0 := by
    by_contra h
    obtain ⟨ht,hu⟩ := sampledTimeWeight_support hd σ hσ h
    exact hz ⟨⟨by linarith [ht.1],by linarith [ht.2]⟩,⟨by linarith [hu.1],by linarith [hu.2]⟩⟩
  let D := (Var.jetC*B)^2*(max 1 (δ j)⁻¹)^3
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hn : D*(∫ z, |k z|) ≤ D*U := mul_le_mul_of_nonneg_left hU hD
  unfold sampledLayerConnection
  cases j with
  | zero =>
    have ht' : (0:ℝ)+δ 0 < 1/8 := by simpa using ht
    obtain ⟨ha,hM,hβ⟩ := cosetLayerConnection_auxiliary_le F K hKg hK k hk hm hz
      (hδ 0) heav_dist ht' hB hF hv hb s i p l
    exact ⟨ha.trans hn,hM.trans (by gcongr),hβ.trans (by gcongr)⟩
  | succ j =>
    have ht' : (∑ k ∈ Finset.range (j+1), δ k)+δ (j+1) < 1/8 := by
      rw [Finset.sum_range_succ] at ht
      exact ht
    obtain ⟨ha,hM,hβ⟩ := cosetLayerConnection_auxiliary_le F K hKg hK k hk hm hz
      (hδ (j+1)) (cdf_dist' hδ j) ht' hB hF hv hb s i p l
    exact ⟨ha.trans hn,hM.trans (by gcongr),hβ.trans (by gcongr)⟩

end Bost.LocallyCompact
