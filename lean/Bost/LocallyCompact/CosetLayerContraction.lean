module

public import Bost.LocallyCompact.CosetLayerVelocity
public import Bost.LocallyCompact.CosetCurvatureContraction
public import Bost.An.Conn.Gain
public import Bost.An.Scalar.Differential

@[expose] public section

noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff

namespace Bost.LocallyCompact

open Bost.An Bost.An.Cn

variable {G : Type*} [Group G]

private theorem bil_sum_right (F : SmoothField G) (K : F.Lab → F.Lab → ℝ)
    {E : ℝ → ℝ} {b : ℤ → G} (hb : Tame b) (hs : ContDiff ℝ ∞ E)
    (v : ℤ → ℝ) (s : ℝ) (z : ℝ × ℝ) (l : List Var.Axis) :
    ∑ i ∈ hb.toFinset, Var.bil F K E b l [some i] v s z = -Var.bil F K E b l [none] v s z := by
  obtain ⟨S,hS⟩ := Var.bil_fin F K hb E
  simp_rw [hS]
  rw [Finset.sum_comm,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun o _ => ?_
  rw [Finset.sum_comm,← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun q _ => by
    rw [← Finset.mul_sum,Var.J_sum F hb hs v _ _ _ (fun i hi => hb.mem_toFinset.mpr hi)]; ring

theorem cosetLayerConnection_beta (F : SmoothField G) (K : F.Lab → F.Lab → ℝ)
    (hKg : ∀ (g : G) i j, K (g • i) (g • j) = K i j)
    (kernel : ℝ × ℝ → ℝ) (hK : Integrable kernel) (hKm : Measurable kernel)
    (hzero : ∀ z ∉ box, kernel z = 0) (E : ℝ → ℝ) (hs : ContDiff ℝ ∞ E)
    {r : ℝ} (hE : Dist E r) (hr : r < 1/8) (v : ℤ → ℝ) {b : ℤ → G} (hb : Tame b)
    (s : ℝ) (j : ℤ) :
    (cosetLayerConnection F K hKg kernel hK hKm hzero E hs hE hr).beta v b s j =
      ∫ z, kernel z * (pair K (tY F E v b (s+z.1)) (dY F E v b j (s+z.2)) -
        pair K (dY F E v b j (s+z.1)) (tY F E v b (s+z.2))) := by
  classical
  let L := cosetLayerConnection F K hKg kernel hK hKm hzero E hs hE hr
  rw [Scalar.beta_fin L hb]
  have hm (i : ℤ) : L.M v b s i j =
      ∫ z, kernel z*(layD F K E b s i j v z-layD F K E b s j i v z) := by
    simp only [L,Conn.M,cosetLayerConnection,hb,ite_true]
    exact cosetLayer_curvature F K box_compact hK hzero hs v hb s i j
  simp_rw [hm]
  have hi (i : ℤ) : Integrable (fun z => kernel z * (layD F K E b s i j v z-layD F K E b s j i v z)) :=
    integrable_timeWeight_mul box_compact hK hzero
      ((layD_cont F K hb hs s i j v).sub (layD_cont F K hb hs s j i v))
  rw [← integral_finsetSum _ (fun i _ => hi i), ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  dsimp only
  rw [← Finset.mul_sum,Finset.sum_sub_distrib]
  have he (i k : ℤ) : layD F K E b s i k v z = Var.bil F K E b [some i] [some k] v s z := by
    simp only [layD,Var.bil,Var.J_cut F hb hs]
  simp_rw [he]
  rw [Var.bil_sum F K hb hs v s z hb.toFinset (fun i hi => hb.mem_toFinset.mpr hi),
    bil_sum_right F K hb hs v s z]
  simp only [Var.bil,Var.J_time,Var.J_cut F hb hs]
  ring

theorem sampledLayerConnection_beta (F : SmoothField G) (K : F.Lab → F.Lab → ℝ)
    (hKg : ∀ (g : G) i j, K (g • i) (g • j) = K i j)
    {d : ℝ} (hd : 0 < d) (ds : List ℝ) (hds : ∀ e ∈ ds, 0 < e) (hsize : ds.sum+d ≤ 1/4)
    (E : ℝ → ℝ) (hs : ContDiff ℝ ∞ E) {r : ℝ} (hE : Dist E r) (hr : r < 1/8)
    (v : ℤ → ℝ) {b : ℤ → G} (hb : Tame b) (s : ℝ) (j : ℤ) :
    (sampledLayerConnection F K hKg hd ds hds hsize E hs hE hr).beta v b s j =
      ∫ z, sampledTimeWeight d (timeCentreChain (-1/2) ds) z *
        (pair K (tY F E v b (s+z.1)) (dY F E v b j (s+z.2)) -
          pair K (dY F E v b j (s+z.1)) (tY F E v b (s+z.2))) := by
  let σ := timeCentreChain (-1/2) ds
  let : IsProbabilityMeasure σ := timeCentreChain_probability (-1/2) ds hds
  have hσ := ae_timeCentreChain_mem_Icc (-1/2) ds hds
  have hzero (z : ℝ × ℝ) (hz : z ∉ box) : sampledTimeWeight d σ z = 0 := by
    by_contra h
    obtain ⟨ht,hu⟩ := sampledTimeWeight_support hd σ hσ h
    exact hz ⟨⟨by linarith [ht.1],by linarith [ht.2]⟩,⟨by linarith [hu.1],by linarith [hu.2]⟩⟩
  unfold sampledLayerConnection
  exact cosetLayerConnection_beta F K hKg _ (sampledTimeWeight_integrable hd σ hσ).1
    (measurable_sampledTimeWeight hd σ) hzero E hs hE hr v hb s j

theorem sampledLayerConnection_beta_le (F : SmoothField G) (K : F.Lab → F.Lab → ℝ)
    (hKg : ∀ (g : G) i j, K (g • i) (g • j) = K i j) (hK : ∀ i j, |K i j| ≤ 1)
    {d : ℝ} (hd : 0 < d) (ds : List ℝ) (hds : ∀ e ∈ ds, 0 < e) (hsize : ds.sum+d ≤ 1/4)
    (E : ℝ → ℝ) (hs : ContDiff ℝ ∞ E) {r : ℝ} (hE : Dist E r) (hr : r < 1/8)
    (v : ℤ → ℝ) {b : ℤ → G} (hb : Tame b) (s : ℝ) (j : ℤ) {C B M : ℝ}
    (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hkernel : ∀ z, |sampledTimeWeight d (timeCentreChain (-1/2) ds) z| ≤ C)
    (hcut : ∀ S : Finset F.Lab, Integrable (fun t => ∑ o ∈ S, |dY F E v b j (s+t) o|) ∧
      (∫ t, ∑ o ∈ S, |dY F E v b j (s+t) o|) ≤ M)
    (hvelocity : ∀ (S : Finset F.Lab) t, ∑ o ∈ S, |tY F E v b (s+t) o| ≤ B) :
    |(sampledLayerConnection F K hKg hd ds hds hsize E hs hE hr).beta v b s j| ≤ 8*C*B*d*M := by
  classical
  let σ := timeCentreChain (-1/2) ds
  let : IsProbabilityMeasure σ := timeCentreChain_probability (-1/2) ds hds
  let : Fact (0 < d) := ⟨hd⟩
  let k := sampledTimeWeight d σ
  have hσs := ae_timeCentreChain_mem_Icc (-1/2) ds hds
  have hki : Integrable k := (sampledTimeWeight_integrable hd σ hσs).1
  have hzero (z : ℝ × ℝ) (hz : z ∉ box) : k z = 0 := by
    by_contra h
    obtain ⟨ht,hu⟩ := sampledTimeWeight_support hd σ hσs h
    exact hz ⟨⟨by linarith [ht.1],by linarith [ht.2]⟩,⟨by linarith [hu.1],by linarith [hu.2]⟩⟩
  have hstrip (t u : ℝ) (ht : 2*d < |t-u|) : k (t,u) = 0 :=
    connectionTimeKernel_zero_of_far σ (timeSample d) (mo d)
      (fun _ hu => mo_zero hd hu.le) (ae_timeSample_mem_Icc hd) ht
  obtain ⟨S,hS⟩ := Var.J_labels F (E := E) hb
  let D := fun t => ∑ o ∈ S, |dY F E v b j (s+t) o|
  let V := fun t => ∑ o ∈ S, |tY F E v b (s+t) o|
  let p := fun z : ℝ × ℝ => pair K (tY F E v b (s+z.1)) (dY F E v b j (s+z.2))
  let q := fun z : ℝ × ℝ => pair K (dY F E v b j (s+z.1)) (tY F E v b (s+z.2))
  have hD (t : ℝ) : 0 ≤ D t := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hV (t : ℝ) : V t ∈ Icc 0 B := ⟨Finset.sum_nonneg fun _ _ => abs_nonneg _,hvelocity S t⟩
  have hDc : Continuous D := by
    simp only [D,← Var.J_cut F hb hs]
    exact continuous_finsetSum _ fun o _ =>
      (Var.J_smooth F hb hs [some j] (w := fun _ : ℝ => v) (fun _ => contDiff_const)
        (contDiff_const.add contDiff_id) o).continuous.abs
  have hVc : Continuous V := by
    simp only [V,← Var.J_time]
    exact continuous_finsetSum _ fun o _ =>
      (Var.J_smooth F hb hs [none] (w := fun _ : ℝ => v) (fun _ => contDiff_const)
        (contDiff_const.add contDiff_id) o).continuous.abs
  have hp (z : ℝ × ℝ) : |p z| ≤ V z.1 * D z.2 := by
    dsimp only [p,D,V]
    exact pair_abs_fin hK (fun o ho => by rw [← Var.J_time]; exact hS _ _ _ o ho)
      (fun o ho => by rw [← Var.J_cut F hb hs]; exact hS _ _ _ o ho)
  have hq (z : ℝ × ℝ) : |q z| ≤ D z.1 * V z.2 := by
    dsimp only [q,D,V]
    exact pair_abs_fin hK (fun o ho => by rw [← Var.J_cut F hb hs]; exact hS _ _ _ o ho)
      (fun o ho => by rw [← Var.J_time]; exact hS _ _ _ o ho)
  have hpc : Continuous p := by
    simpa only [p,id_eq,id_eq,Var.bil,Var.J_time,Var.J_cut F hb hs] using
      (Var.bil_smooth F K hb hs [none] [some j] (w := fun _ : ℝ × ℝ => v)
        (fun _ => contDiff_const) (s := fun _ => s) contDiff_const contDiff_id).continuous
  have hqc : Continuous q := by
    simpa only [q,id_eq,Var.bil,Var.J_time,Var.J_cut F hb hs] using
      (Var.bil_smooth F K hb hs [some j] [none] (w := fun _ : ℝ × ℝ => v)
        (fun _ => contDiff_const) (s := fun _ => s) contDiff_const contDiff_id).continuous
  have hpI : Integrable (fun z => |k z| * V z.1*D z.2) := by
    simpa only [mul_assoc,Pi.mul_apply,Function.comp_apply] using integrable_timeWeight_mul box_compact hki.abs
      (fun z hz => by rw [hzero z hz,abs_zero])
      ((hVc.comp continuous_fst).mul (hDc.comp continuous_snd))
  have hqI : Integrable (fun z => |k z| * D z.1*V z.2) := by
    simpa only [mul_assoc,Pi.mul_apply,Function.comp_apply] using integrable_timeWeight_mul box_compact hki.abs
      (fun z hz => by rw [hzero z hz,abs_zero])
      ((hDc.comp continuous_fst).mul (hVc.comp continuous_snd))
  have hi : Integrable (fun z => k z*(p z-q z)) :=
    integrable_timeWeight_mul box_compact hki hzero (hpc.sub hqc)
  have hbound (z : ℝ × ℝ) : ‖k z*(p z-q z)‖ ≤ |k z| * V z.1*D z.2+|k z| * D z.1*V z.2 := by
    rw [Real.norm_eq_abs,abs_mul]
    refine (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add (hp z) (hq z))) (abs_nonneg _)).trans_eq ?_
    ring
  rw [sampledLayerConnection_beta F K hKg hd ds hds hsize E hs hE hr v hb s j]
  change ‖∫ z, k z*(p z-q z)‖ ≤ _
  refine (norm_integral_le_integral_norm _).trans ((integral_mono hi.norm (hpI.add hqI) hbound).trans ?_)
  change (∫ z, |k z| * V z.1*D z.2+|k z| * D z.1*V z.2) ≤ _
  rw [integral_add hpI hqI]
  have hp' := integral_strip_product_swap_le k D V (show 0 ≤ 2*d by positivity) hC hB
    hkernel hstrip (hcut S).1 hD hV hpI
  have hq' := integral_strip_product_le k D V (show 0 ≤ 2*d by positivity) hC hB
    hkernel hstrip (hcut S).1 hD hV hqI
  refine (add_le_add hp' hq').trans ?_
  nlinarith [mul_le_mul_of_nonneg_left (hcut S).2 (show 0 ≤ C*B*d by positivity)]

end Bost.LocallyCompact
