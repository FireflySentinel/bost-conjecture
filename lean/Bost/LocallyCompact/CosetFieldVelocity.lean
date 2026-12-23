module

public import Bost.LocallyCompact.CosetFieldNorms
public import Bost.LocallyCompact.CosetTerminalFisher
public import Bost.An.Conn.Bilinear
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

@[expose] public section

noncomputable section
open Set MeasureTheory Filter Metric
open scoped ContDiff Topology

namespace Bost.LocallyCompact

open Bost.An Bost.An.Cn

variable {G X Lab : Type*} [Group G] [MulAction G X] [MulAction G Lab]

theorem centreWindow_diff_le_one [PseudoMetricSpace X] (r : ℝ) (x y z : X) :
    |centreWindow r x z-centreWindow r y z| ≤ 1 := by
  apply abs_le.mpr
  constructor <;> linarith [centreWindow_nonneg r x z,centreWindow_nonneg r y z,
    centreWindow_le_one r x z,centreWindow_le_one r y z]

private theorem derivative_zero_at_zero_of_nonneg {Y : (X →₀ ℝ) → ℝ} (hY : Sm Y)
    (hn : ∀ P, 0 ≤ Y P) {P : X →₀ ℝ} (hP : Y P = 0) (J : X →₀ ℝ) : Dd J Y P = 0 := by
  have hmin : IsMinOn (fun t : ℝ => Y (P+t • J)) univ 0 := by
    intro t _
    simp only [zero_smul,add_zero,hP]
    exact hn _
  exact (hmin.isLocalMin univ_mem).hasDerivAt_eq_zero (cosetDirection_hasDerivAt hY P J)

theorem sum_abs_direction_le_of_fisher (Y : (X →₀ ℝ) → Lab → ℝ)
    (hY : ∀ o, Sm (fun P => Y P o)) (hn : ∀ P o, 0 ≤ Y P o)
    (P J : X →₀ ℝ) (S : Finset Lab) {M B : ℝ}
    (hmass : (∑ o ∈ S, Y P o) ≤ M)
    (hmeasure : (∑ o ∈ S, (Dd J (fun P => Y P o) P)^2/Y P o) ≤ B) :
    (∑ o ∈ S, |Dd J (fun P => Y P o) P|) ≤ Real.sqrt B*Real.sqrt M := by
  let a := fun o => Real.sqrt (Y P o)
  let b := fun o => |Dd J (fun P => Y P o) P|/a o
  have ha (o : Lab) : (a o)^2 = Y P o := Real.sq_sqrt (hn P o)
  have hb (o : Lab) : (b o)^2 = (Dd J (fun P => Y P o) P)^2/Y P o := by
    dsimp only [b]
    rw [div_pow,sq_abs,ha]
  have hba (o : Lab) : b o*a o = |Dd J (fun P => Y P o) P| := by
    rcases (hn P o).eq_or_lt with h|h
    · have hz := derivative_zero_at_zero_of_nonneg (hY o) (fun P => hn P o) h.symm J
      simp only [b,hz,abs_zero,zero_div,zero_mul]
    · exact div_mul_cancel₀ _ (Real.sqrt_ne_zero'.mpr h)
  have hc := Real.sum_mul_le_sqrt_mul_sqrt S b a
  simp only [hba,hb,ha] at hc
  exact hc.trans (mul_le_mul (Real.sqrt_le_sqrt hmeasure) (Real.sqrt_le_sqrt hmass)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

private theorem direction_pullback (F : CosetSpatialField G X Lab) (o : X)
    (P : G →₀ ℝ) (g h : G) (z : Lab) :
    Dd (jump g h) (fun P => (F.pullback o).Y P z) P =
      Dd (jump (g • o) (h • o)) (fun P => F.field P z) (P.mapDomain (· • o)) := by
  unfold Dd
  congr 1
  funext t
  change F.field ((P+t • jump g h).mapDomain (· • o)) z = _
  rw [Finsupp.mapDomain_add,Finsupp.mapDomain_smul]
  congr 2
  apply congrArg (t • ·)
  simpa only [Finsupp.lmapDomain_apply,Finsupp.mapDomain_single,jump] using
    (Finsupp.lmapDomain ℝ ℝ (· • o)).map_sub (Finsupp.single g 1) (Finsupp.single h 1)

theorem smoothField_time_abs_le (F : SmoothField G) {r D M : ℝ}
    {E : ℝ → ℝ} (hE : Dist E r) (hD : 0 < D)
    (hbound : ∀ P, IsProb P → ∀ g h (S : Finset F.Lab),
      (∑ o ∈ S, |Dd (jump g h) (fun P => F.Y P o) P|) ≤ M)
    (v : ℤ → ℝ) {b : ℤ → G} (hb : Tame b) (hv : Monotone v) (u : ℝ) (S : Finset F.Lab) :
    (∑ o ∈ S, |tY F (cv D E) v b u o|) ≤ 2*Cmu 1*D⁻¹*M := by
  let P := avg (cv D E) v b u
  let c := fun o => if 0 ≤ tY F (cv D E) v b u o then (1:ℝ) else -1
  let φ := fun g => ∑ o ∈ S, c o * Dd (jump g 1) (fun P => F.Y P o) P
  have hc (o : F.Lab) : |c o| = 1 := by dsimp only [c]; split <;> norm_num
  have hs (o : F.Lab) : c o*tY F (cv D E) v b u o = |tY F (cv D E) v b u o| := by
    dsimp only [c]
    split
    · rename_i h; rw [abs_of_nonneg h,one_mul]
    · rename_i h; rw [abs_of_neg (lt_of_not_ge h),neg_one_mul]
  have hP : IsProb P := avg_prob hb (hE.cv hD) hv u
  have hφ (g : G) : |φ g| ≤ M := by
    dsimp only [φ]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    simpa only [abs_mul,hc,one_mul] using hbound P hP g 1 S
  have he (g h : G) : φ g-φ h = ∑ o ∈ S, c o*Dd (jump g h) (fun P => F.Y P o) P := by
    dsimp only [φ]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun o _ => ?_
    rw [← mul_sub]
    congr 1
    have hz : jump g 1 = jump g h+jump h 1 := by unfold jump; abel
    rw [hz,Dd_add_dir (Y_sm F o),add_sub_cancel_right]
  have h := Var.time_weight_le hD hb hv hE (T := hb.toFinset)
    (fun i hi => hb.mem_toFinset.mpr hi) hφ 1 u
  simp only [iteratedDeriv_one,pow_one] at h
  simp_rw [he,Finset.mul_sum] at h
  rw [Finset.sum_comm] at h
  have hsum (o : F.Lab) : (∑ j ∈ hb.toFinset, deriv (cv D E) (u-v j) *
      (c o * Dd (jump (b j) (b (j+1))) (fun P => F.Y P o) P)) =
        -|tY F (cv D E) v b u o| := by
    simp only [mul_left_comm _ (c o),← Finset.mul_sum]
    change c o*(∑ j ∈ hb.toFinset, dY F (cv D E) v b j u o) = _
    rw [sum_dY F hb (cv_smooth hD hE.locInt) v u o _ (fun i hi => hb.mem_toFinset.mpr hi),mul_neg,hs]
  simp only [hsum,Finset.sum_neg_distrib,abs_neg] at h
  exact (le_abs_self _).trans h

theorem smoothField_cut_abs_integrable (F : SmoothField G) {r B M : ℝ}
    {E : ℝ → ℝ} (hE : Dist E r) (hr : 0 ≤ r) (hs : ContDiff ℝ ∞ E)
    (hB : 0 ≤ B) (_ : 0 ≤ M) (hderiv : ∀ t, |deriv E t| ≤ B)
    (hbound : ∀ P, IsProb P → ∀ g h (S : Finset F.Lab),
      (∑ o ∈ S, |Dd (jump g h) (fun P => F.Y P o) P|) ≤ M)
    (v : ℤ → ℝ) {b : ℤ → G} (hb : Tame b) (hv : Monotone v) (s : ℝ) (j : ℤ)
    (S : Finset F.Lab) :
    Integrable (fun t => ∑ o ∈ S, |dY F E v b j (s+t) o|) ∧
      (∫ t, ∑ o ∈ S, |dY F E v b j (s+t) o|) ≤ (2*r)*B*M := by
  let L := Icc (v j-s-r) (v j-s+r)
  let f := fun t => ∑ o ∈ S, |dY F E v b j (s+t) o|
  have hf (t : ℝ) : 0 ≤ f t := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hfc : Continuous f := continuous_finsetSum _ fun o _ =>
    (dY_smooth F hb hs (w := fun _ : ℝ => v) (fun _ => contDiff_const)
      (contDiff_const.add contDiff_id) j o).continuous.abs
  have hz {t : ℝ} (ht : t ∉ L) : deriv E (s+t-v j) = 0 := by
    have h : s+t-v j < -r ∨ r < s+t-v j := by
      rcases not_and_or.mp ht with h | h
      · exact Or.inl (by linarith [lt_of_not_ge h])
      · exact Or.inr (by linarith [lt_of_not_ge h])
    rcases h with h | h
    · have he : E =ᶠ[𝓝 (s+t-v j)] fun _ => (0:ℝ) :=
        (gt_mem_nhds h).mono fun u hu => hE.zero _ hu.le
      rw [he.deriv_eq,deriv_const]
    · have he : E =ᶠ[𝓝 (s+t-v j)] fun _ => (1:ℝ) :=
        (lt_mem_nhds h).mono fun u hu => hE.one _ hu
      rw [he.deriv_eq,deriv_const]
  have hle (t : ℝ) : f t ≤ L.indicator (fun _ => B*M) t := by
    by_cases ht : t ∈ L
    · rw [indicator_of_mem ht]
      simp only [f,dY_eq,abs_mul,← Finset.mul_sum]
      exact mul_le_mul (hderiv _) (hbound _ (avg_prob hb hE hv _) _ _ S) (Finset.sum_nonneg fun _ _ => abs_nonneg _) hB
    · rw [indicator_of_notMem ht]
      simp only [f,dY_eq,hz ht,zero_mul,abs_zero,Finset.sum_const_zero,le_rfl]
  have hi : Integrable (L.indicator (fun _ => B*M)) :=
    (integrableOn_const measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc
  have hfi : Integrable f := hi.mono' hfc.aestronglyMeasurable (ae_of_all _ fun t => by
    rw [Real.norm_eq_abs,abs_of_nonneg (hf t)]
    exact hle t)
  refine ⟨hfi,(integral_mono hfi hi hle).trans_eq ?_⟩
  rw [integral_indicator measurableSet_Icc,setIntegral_const,Measure.real,Real.volume_Icc]
  simp only [smul_eq_mul]
  rw [ENNReal.toReal_ofReal (show 0 ≤ v j-s+r-(v j-s-r) by linarith)]
  ring

section CosetFields

variable [PseudoMetricSpace X] [IsIsometricSMul G X]

theorem intermediateField_abs_direction_le {r Λ : ℝ} (hr : 0 < r) (hΛ : 0 < Λ)
    (h₂ : ∀ z : X, (ball z (2*r)).Finite) (h₄ : ∀ z : X, (ball z (4*r)).Finite)
    (h₆ : ∀ z : X, (ball z (6*r)).Finite) (o : X)
    {N : ℕ} (hN : ∀ z : X, (ball z (4*r)).ncard ≤ N)
    {B : ℝ} (hB : 0 ≤ B) (hU : ∀ t, |deriv (scoreCutoff 0.70 0.75) t| ≤ B)
    (hD : ∀ t, |deriv (scoreCutoff 0.55 0.60) t| ≤ B)
    (P : G →₀ ℝ) (hP : IsProb P) (g h : G) (S : Finset (X ⊕ (X × Option X))) :
    let F := CosetSpatialField.intermediateField (G := G) hr hΛ h₂ h₄ h₆
    (∑ z ∈ S, |Dd (jump g h) (fun P => (F.pullback o).Y P z) P|) ≤
      Real.sqrt (16*(N:ℝ)*B^2*Real.exp (-(0.05*Λ))+(17/4)*Λ^2)*Real.sqrt 2 := by
  dsimp only
  let F := CosetSpatialField.intermediateField (G := G) hr hΛ h₂ h₄ h₆
  let Q := P.mapDomain (· • o)
  change (∑ z ∈ S, |Dd (jump g h) (fun P => (F.pullback o).Y P z) P|) ≤ _
  simp_rw [direction_pullback]
  refine sum_abs_direction_le_of_fisher F.field F.smooth (fun P z => ?_) Q (jump (g • o) (h • o)) S ?_ ?_
  · cases z with
    | inl y => exact cosetGibbs_nonneg ..
    | inr zx => exact mul_nonneg (cosetGibbs_nonneg ..) (cosetFitCoordinate_nonneg hr Λ h₄ h₆ P zx.1 zx.2)
  · rw [← Finset.sum_coe_sort]
    exact intermediateField_mass hr hΛ h₂ h₄ h₆ Q S
  · rw [← Finset.sum_coe_sort]
    simpa only [one_pow,mul_one] using intermediateField_fisher_of_score_bound hr hΛ h₂ h₄ h₆
      Q (isProb_mapDomain (· • o) hP) (g • o) (h • o) (centreWindow_diff_le_one r _ _) hN hB hU hD S

theorem terminalField_abs_direction_le {r : ℝ} (hr : 0 < r)
    (h₂ : ∀ z : X, (ball z (2*r)).Finite) (h₄ : ∀ z : X, (ball z (4*r)).Finite) (o : X)
    {N : ℕ} (hN : ∀ z : X, (ball z (4*r)).ncard ≤ N)
    {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C) (hcut : ∀ t, |deriv (scoreCutoff 0.58 0.69) t| ≤ B)
    (htr : ∀ t, |deriv Real.smoothTransition t| ≤ C)
    (P : G →₀ ℝ) (hP : IsProb P) (g h : G) (S : Finset X) :
    let F := CosetSpatialField.terminalField (G := G) hr h₂
    (∑ z ∈ S, |Dd (jump g h) (fun P => (F.pullback o).Y P z) P|) ≤
      Real.sqrt ((16+16*(1+2*C)^2)*(N:ℝ)*B^2) := by
  classical
  dsimp only
  let F := CosetSpatialField.terminalField (G := G) hr h₂
  let Q := P.mapDomain (· • o)
  change (∑ z ∈ S, |Dd (jump g h) (fun P => (F.pullback o).Y P z) P|) ≤ _
  rw [show Real.sqrt ((16+16*(1+2*C)^2)*(N:ℝ)*B^2) =
    Real.sqrt ((16+16*(1+2*C)^2)*(N:ℝ)*B^2)*Real.sqrt 1 by rw [Real.sqrt_one,mul_one]]
  simp_rw [direction_pullback]
  refine sum_abs_direction_le_of_fisher F.field F.smooth (centreSelect_nonneg r) Q (jump (g • o) (h • o)) S ?_ ?_
  · obtain ⟨T,hT⟩ := F.finite Q.support
    have hsup : Function.support (centreSelect r Q) ⊆ (↑(S ∪ T) : Set X) :=
      fun z hz => Finset.mem_union_right _ (by by_contra h; exact hz (hT Q le_rfl z h))
    change (∑ z ∈ S, centreSelect r Q z) ≤ 1
    refine (Finset.sum_le_sum_of_subset_of_nonneg (s := S) (t := S ∪ T)
      Finset.subset_union_left (fun z _ _ => centreSelect_nonneg r Q z)).trans ?_
    rw [← finsum_eq_sum_of_support_subset _ hsup]
    exact centreSelect_sum_le ..
  · rw [← Finset.sum_coe_sort]
    simpa only [F,CosetSpatialField.terminalField,mul_one] using centreSelect_fisher_of_score_bound hr h₂ h₄ hN Q
      (isProb_mapDomain (· • o) hP) (g • o) (h • o) (centreWindow_diff_le_one r _ _) hB hC hcut htr S

end CosetFields

end Bost.LocallyCompact
