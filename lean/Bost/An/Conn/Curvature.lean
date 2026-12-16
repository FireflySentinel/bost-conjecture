import Bost.An.Conn.Raw
import Bost.An.Conn.Layer

/-! # Smoothness and curvature of the full connection -/
open scoped ContDiff
open MeasureTheory Set
noncomputable section
namespace Bost.An.Cn
variable {H : Type} [Group H] {b : ℤ → H}
  {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X]

theorem Hs_smooth (d σ : ℝ) {x y : X → ℝ} (hx : ContDiff ℝ ∞ x) (hy : ContDiff ℝ ∞ y) :
    ContDiff ℝ ∞ (fun t => Hs d σ (x t) (y t)) := by
  let F := fun (a : ℝ) (t : X) (w : ℝ) => psi w * Us d a (w-x t)
  have hf (a : ℝ) (t : X) : Continuous (F a t) :=
    psi_cont.mul ((Us_cont _ _).comp (continuous_id.sub continuous_const))
  have hi (a : ℝ) (t : X) : Integrable (F a t) :=
    (hf a t).integrable_of_hasCompactSupport psi_supp.mul_right
  have hs (a : ℝ) : ContDiff ℝ ∞ (fun t => ∫ w, F a t w) := by
    have he (t : X) : (∫ w, F a t w) = ∫ w in Icc (-1 : ℝ) 0, F a t w := by
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw => ?_).symm
      have h : w ∉ Ioo (-(3/4) : ℝ) (-(1/4)) := fun h => hw ⟨by linarith [h.1], by linarith [h.2]⟩
      simp [F, psi_zero h]
    simp_rw [he]
    exact OAI.ScalarConductivity.contDiff_compact_integral
      (F := fun z : X × ℝ => F a z.1 z.2)
      ((psi_smooth.comp contDiff_snd).mul
        ((Us_smooth d a).comp (contDiff_snd.sub (hx.comp contDiff_fst)))) isCompact_Icc
  have hs' : ContDiff ℝ ∞ (fun t => ∫ w in Icc (0:ℝ) 1, F σ t (y t * w)) := by
    have hw : ContDiff ℝ ∞ fun z : X × ℝ => y z.1 * z.2 := (hy.comp contDiff_fst).mul contDiff_snd
    exact OAI.ScalarConductivity.contDiff_compact_integral
      (F := fun z : X × ℝ => F σ z.1 (y z.1 * z.2))
      ((psi_smooth.comp hw).mul ((Us_smooth d σ).comp (hw.sub (hx.comp contDiff_fst)))) isCompact_Icc
  have he (t : X) : Hs d σ (x t) (y t) =
      y t * (∫ w in Icc (0:ℝ) 1, F σ t (y t * w)) + (∫ w, F σ t w) -
      (σ+1)/2 * (∫ w, F 1 t w) := by
    have h0 : (∫ w in Iic (0:ℝ), F σ t w) = ∫ w, F σ t w := by
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw => ?_
      have h : w ∉ Ioo (-(3/4) : ℝ) (-(1/4)) := fun h => hw (show w ≤ 0 by linarith [h.2])
      simp [F, psi_zero h]
    have h1 := intervalIntegral.smul_integral_comp_mul_left (a := (0:ℝ)) (b := 1) (F σ t) (y t)
    rw [smul_eq_mul, mul_zero, mul_one, intervalIntegral.integral_of_le zero_le_one,
      ← integral_Icc_eq_integral_Ioc] at h1
    rw [h1, ← intervalIntegral.integral_Iic_sub_Iic (hi σ t).integrableOn (hi σ t).integrableOn,
      h0, sub_add_cancel]
    rfl
  simp_rw [he]
  exact ((hy.mul hs').add (hs σ)).sub (contDiff_const.mul (hs 1))

theorem raw_smooth (L : WordLen H) (r d : ℝ) (hb : Tame b)
    {w : X → ℤ → ℝ} (hw : ∀ i, ContDiff ℝ ∞ fun x => w x i)
    {s : X → ℝ} (hs : ContDiff ℝ ∞ s) (i : ℤ) :
    ContDiff ℝ ∞ fun x => raw L r d (w x) b (s x) i := by
  classical
  let T := Set.Finite.toFinset (show {m | b m ≠ b (m+1)}.Finite from hb)
  have he (x : X) : raw L r d (w x) b (s x) i = -(1/2) * psi (w x i - s x) *
      ∑ m ∈ T, K0J L r b i m * Hs d ((m-i).sign : ℝ) (w x i-s x) (w x m-s x) := by
    unfold raw
    rw [finsum_eq_sum_of_support_subset (s := T)]
    intro m hm
    rw [Finset.mem_coe, Set.Finite.mem_toFinset]
    intro he
    exact hm (by simp [K0J, he])
  simp_rw [he]
  exact (contDiff_const.mul (psi_smooth.comp ((hw i).sub hs))).mul
    (ContDiff.sum fun m _ => contDiff_const.mul (Hs_smooth d _ ((hw i).sub hs) ((hw m).sub hs)))

namespace Par.Adm
variable {L : WordLen H} {f : Fix} {p : Par L f} {n : ℕ}

theorem co_smooth (h : p.Adm n) (hb : Tame b)
    {w : X → ℤ → ℝ} (hw : ∀ i, ContDiff ℝ ∞ fun x => w x i)
    {s : X → ℝ} (hs : ContDiff ℝ ∞ s) (i : ℤ) :
    ContDiff ℝ ∞ fun x => p.co n (w x) b (s x) i := by
  simp only [co, hb, ite_true]
  exact ((contDiff_const.mul (raw_smooth L _ _ hb hw hs i)).add
    (contDiff_const.mul (ContDiff.sum fun j _ =>
      lay_smooth _ _ hb (h.E_smooth j) _ hw hs i))).sub
    (contDiff_const.mul (cen_smooth _ hb (h.E_smooth _) hw hs i))

theorem co_curvature (h : p.Adm n) (hb : Tame b) (v : ℤ → ℝ) (s : ℝ) (i j : ℤ) :
    Conn.pd (fun w => p.co n w b s j) i v - Conn.pd (fun w => p.co n w b s i) j v =
      p.coM n v b s i j := by
  let A := fun i w => raw L p.R (p.dl n 0) w b s i
  let D := fun k i w => lay (p.chan k).toSmoothField (p.chan k).K (p.E n k)
    (p.dl n (k+1)) w b s i
  let C := fun i w => cen p.cF (p.E n (p.lev n)) w b s i
  have ha (i : ℤ) : Gr.CD 1 (A i) := fun S w =>
    (raw_smooth L _ _ hb (Gr.contDiff_updateFinset_apply S w) contDiff_const _).of_le (by simp)
  have hd (k : ℕ) (i : ℤ) : Gr.CD 1 (D k i) := fun S w =>
    (lay_smooth _ _ hb (h.E_smooth k) _ (Gr.contDiff_updateFinset_apply S w) contDiff_const _).of_le (by simp)
  have hc (i : ℤ) : Gr.CD 1 (C i) := fun S w =>
    (cen_smooth _ hb (h.E_smooth _) (Gr.contDiff_updateFinset_apply S w) contDiff_const _).of_le (by simp)
  let T := Finset.range (p.lev n)
  have ht (i : ℤ) : Gr.CD 1 (fun w => ∑ k ∈ T, D k i w) :=
    Gr.CD.sum fun k _ => hd k i
  let c := (n : ℝ) ^ (9/8 : ℝ)
  have hp (m k : ℤ) : Conn.pd (fun w => p.co n w b s k) m v =
      n * Gr.pd m (A k) v + n * (∑ l ∈ T, Gr.pd m (D l k) v) - c * Gr.pd m (C k) v := by
    simp only [co, hb, ite_true]
    change Gr.pd m (fun w => n * A k w + n * (∑ l ∈ T, D l k w) - c * C k w) v = _
    rw [Gr.pd_sub (((Gr.CD.const _).mul (ha k)).add ((Gr.CD.const _).mul (ht k)))
      ((Gr.CD.const _).mul (hc k)), Gr.pd_add ((Gr.CD.const _).mul (ha k)) ((Gr.CD.const _).mul (ht k)),
      Gr.pd_mul (Gr.CD.const _) (ha k), Gr.pd_mul (Gr.CD.const _) (ht k),
      Gr.pd_mul (Gr.CD.const _) (hc k), Gr.pd_sum (f := fun l => D l k) (fun l _ => hd l k)]
    simp only [Gr.pd_const, zero_mul, zero_add]
  have hr : Gr.pd i (A j) v - Gr.pd j (A i) v = rawM L p.R (p.dl n 0) v b s i j :=
    raw_curvature L hb _ _ _ _ _ _
  have he : Gr.pd i (C j) v - Gr.pd j (C i) v = cenM p.cF (p.E n (p.lev n)) v b s i j :=
    cen_curvature _ hb (h.E_smooth _) _ _ _ _
  have hl (k : ℕ) : Gr.pd i (D k j) v - Gr.pd j (D k i) v =
      layM (p.chan k).toSmoothField (p.chan k).K (p.E n k) (p.dl n (k+1)) v b s i j :=
    lay_curvature _ _ hb (h.E_smooth _) (p.chan k).K_symm _ _ _ _ _
  rw [hp, hp, coM, ite_eq_left hb, ← hr, ← he]
  simp_rw [← hl, Finset.sum_sub_distrib]
  unfold T c
  ring

end Par.Adm
end Bost.An.Cn
