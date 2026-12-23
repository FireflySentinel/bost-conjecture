module

public import Bost.LocallyCompact.CosetLayerForm
public import Bost.An.Conn.Local

@[expose] public section

noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff Topology Classical

namespace Bost.LocallyCompact

open Bost.An Bost.An.Cn

variable {G : Type*} [Group G]

omit [Group G] in
private theorem avg_agree {b : ℤ → G} (E : ℝ → ℝ) {v v' : ℤ → ℝ} (t : ℝ)
    (h : ∀ j, b j ≠ b (j+1) → v j = v' j) : avg E v b t = avg E v' b t := by
  unfold avg
  congr 1
  refine finsum_congr fun j => ?_
  by_cases hj : b j = b (j+1)
  · rw [jmp_eq_zero hj,smul_zero,smul_zero]
  · rw [h j hj]

theorem coefficient_agree (F : SmoothField G) (K : F.Lab → F.Lab → ℝ)
    (kernel : ℝ × ℝ → ℝ) (E : ℝ → ℝ) {v v' : ℤ → ℝ} {b : ℤ → G} (s : ℝ) (i : ℤ)
    (h : ∀ j, b j ≠ b (j+1) → v j = v' j) :
    cosetLayerCoefficient F K kernel E v b s i = cosetLayerCoefficient F K kernel E v' b s i := by
  by_cases hi : b i = b (i+1)
  · rw [cosetLayerCoefficient_jump F K kernel E v s i hi,
      cosetLayerCoefficient_jump F K kernel E v' s i hi]
  · have he (t : ℝ) : dY F E v b i t = dY F E v' b i t := by
      ext o
      simp only [dY_eq,h i hi,avg_agree E t h]
    simp only [cosetLayerCoefficient,layF,he,fun t => avg_agree E t h]

private theorem deriv_outside_distribution {E : ℝ → ℝ} {r t : ℝ}
    (hE : Dist E r) (ht : t < -r ∨ r < t) : deriv E t = 0 := by
  rcases ht with h | h
  · have he : E =ᶠ[𝓝 t] fun _ => (0:ℝ) := (gt_mem_nhds h).mono fun u hu => hE.zero u hu.le
    rw [he.deriv_eq, deriv_const]
  · have he : E =ᶠ[𝓝 t] fun _ => (1:ℝ) := (lt_mem_nhds h).mono fun u hu => hE.one u hu
    rw [he.deriv_eq, deriv_const]

theorem coefficient_window (F : SmoothField G) (K : F.Lab → F.Lab → ℝ)
    {kernel : ℝ × ℝ → ℝ} (hzero : ∀ z ∉ box, kernel z = 0)
    {E : ℝ → ℝ} {r : ℝ} (hE : Dist E r) (hr : r < 1/8)
    (v : ℤ → ℝ) (b : ℤ → G) (s : ℝ) (i : ℤ) (hi : v i ∉ Ioo (s-7/8) (s-1/8)) :
    cosetLayerCoefficient F K kernel E v b s i = 0 := by
  have he (z : ℝ × ℝ) : kernel z * layF F K E b s i v z = 0 := by
    by_cases hz : z ∈ box
    · have hneg : s+z.1-v i < -r ∨ r < s+z.1-v i := by
        rcases not_and_or.mp hi with hl | hl
        · exact Or.inr (by linarith [hz.1.1,le_of_not_gt hl])
        · exact Or.inl (by linarith [hz.1.2,le_of_not_gt hl])
      have hY : dY F E v b i (s+z.1) = 0 := by
        ext o
        simp [dY_eq,deriv_outside_distribution hE hneg]
      simp [layF,hY,pair_zero_left]
    · simp [hzero z hz]
  simp [cosetLayerCoefficient,he]

theorem coefficient_local (F : SmoothField G) (K : F.Lab → F.Lab → ℝ)
    {kernel : ℝ × ℝ → ℝ} (hzero : ∀ z ∉ box, kernel z = 0)
    {E : ℝ → ℝ} {r : ℝ} (hE : Dist E r) (hr : r < 1/8)
    {v v' : ℤ → ℝ} {b b' : ℤ → G} {s : ℝ} {j₀ j₁ i : ℤ}
    (hb : Tame b) (hb' : Tame b') (hv : Monotone v) (hv' : Monotone v')
    (h₀ : v j₀ ≤ s-7/8) (h₀' : v' j₀ ≤ s-7/8) (h₁ : s-1/8 ≤ v j₁) (h₁' : s-1/8 ≤ v' j₁)
    (hw : ∀ k, j₀ < k → k < j₁ → v k = v' k) (hc : ∀ k, j₀ < k → k ≤ j₁ → b k = b' k)
    (hi₀ : j₀ < i) (hi₁ : i < j₁) :
    cosetLayerCoefficient F K kernel E v b s i = cosetLayerCoefficient F K kernel E v' b' s i := by
  have hj : j₀ < j₁ := hi₀.trans hi₁
  have he (t : ℝ) (ht₀ : s-3/4 ≤ t) (ht₁ : t ≤ s-1/4) : avg E v b t = avg E v' b' t := by
    have hhead {w : ℤ → ℝ} (hw : Monotone w) (h : w j₀ ≤ s-7/8) (k : ℤ) (hk : k ≤ j₀) :
        E (t-w k) = 1 := hE.one _ (by linarith [hw hk])
    have htail {w : ℤ → ℝ} (hw : Monotone w) (h : s-1/8 ≤ w j₁) (k : ℤ) (hk : j₁ ≤ k) :
        E (t-w k) = 0 := hE.zero _ (by linarith [hw hk])
    rw [avg_window hb hj (hhead hv h₀) (htail hv h₁),
      avg_window hb' hj (hhead hv' h₀') (htail hv' h₁'), hc (j₀+1) (by omega) (by omega)]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' := Finset.mem_Ioo.mp hk
    rw [hw k hk'.1 hk'.2]
    simp only [jmp, hc k hk'.1 hk'.2.le, hc (k+1) (by omega) (by omega)]
  have hy (t : ℝ) (ht₀ : s-3/4 ≤ t) (ht₁ : t ≤ s-1/4) : dY F E v b i t = dY F E v' b' i t := by
    ext o
    simp only [dY_eq,hw i hi₀ hi₁,he t ht₀ ht₁,jmp,hc i hi₀ hi₁.le,hc (i+1) (by omega) (by omega)]
  unfold cosetLayerCoefficient
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  dsimp only
  by_cases hz : z ∈ box
  · simp only [layF]
    rw [hy _ (by linarith [hz.1.1]) (by linarith [hz.1.2]),
      he _ (by linarith [hz.2.1]) (by linarith [hz.2.2])]
  · simp [hzero z hz]

def cosetLayerConnection (F : SmoothField G) (K : F.Lab → F.Lab → ℝ)
    (hKg : ∀ (g : G) i j, K (g • i) (g • j) = K i j)
    (kernel : ℝ × ℝ → ℝ) (hK : Integrable kernel) (hKm : Measurable kernel)
    (hzero : ∀ z ∉ box, kernel z = 0) (E : ℝ → ℝ) (hs : ContDiff ℝ ∞ E)
    {r : ℝ} (hE : Dist E r) (hr : r < 1/8) : Conn G where
  a v b s i := if Tame b then cosetLayerCoefficient F K kernel E v b s i else 0
  jump v b s i hi := by by_cases hb : Tame b <;> simp [hb, cosetLayerCoefficient_jump F K kernel E v s i hi]
  irrel v v' b s i h := by by_cases hb : Tame b <;> simp [hb, coefficient_agree F K kernel E s i h]
  smooth b hb T v i := by simp only [hb,ite_true]; exact cosetLayerCoefficient_smooth F K box_compact hK hKm hzero hs hb T v i
  time v b s i c hb := by simp only [hb,ite_true]; exact cosetLayerCoefficient_time F K kernel E v b s c i
  left v b s i g := by
    by_cases hb : Tame b
    · simpa only [tame_mul_iff,hb,ite_true] using cosetLayerCoefficient_left F K hKg kernel E v hb s i g
    · simp [tame_mul_iff,hb]
  shift v b s i m := by
    by_cases hb : Tame b
    · simpa only [tame_shift_iff,hb,ite_true] using cosetLayerCoefficient_shift F K kernel E v hb s i m
    · simp [tame_shift_iff,hb]
  face_lt v b s k c i hb hi := by
    simpa only [hb,hb.ins k c,ite_true,ite_eq_left (show i < k by omega)] using
      cosetLayerCoefficient_away F K kernel E v hb s i k c (Or.inl hi)
  face_eq v b s k c hb := by
    simpa only [hb,hb.ins k c,ite_true] using cosetLayerCoefficient_face F K box_compact hK hzero hs v hb s k c
  face_gt v b s k c i hb hi := by
    simpa only [hb,hb.ins k c,ite_true,ite_eq_right (show ¬ i < k by omega)] using
      cosetLayerCoefficient_away F K kernel E v hb s i k c (Or.inr hi)
  window v b s i hb _ hi := by
    simpa only [hb,ite_true] using coefficient_window F K hzero hE hr v b s i hi
  loc v v' b b' s j₀ j₁ hb hb' hv hv' h₀ h₀' h₁ h₁' hw hc i hi₀ hi₁ := by
    simpa only [hb,hb',ite_true] using coefficient_local F K hzero hE hr hb hb' hv hv' h₀ h₀' h₁ h₁' hw hc hi₀ hi₁

def weightedLayerConnection {I : Type*} [Fintype I] (L : I → Conn G) (w : I → ℝ) : Conn G where
  a v b s i := ∑ j, w j*(L j).a v b s i
  jump v b s i hi := by simp only [fun j => (L j).jump v b s i hi,mul_zero,Finset.sum_const_zero]
  irrel v v' b s i h := Finset.sum_congr rfl fun j _ => by rw [(L j).irrel v v' b s i h]
  smooth b hb T v i := ContDiff.sum fun j _ => contDiff_const.mul ((L j).smooth b hb T v i)
  time v b s i c hb := Finset.sum_congr rfl fun j _ => by rw [(L j).time v b s i c hb]
  left v b s i g := Finset.sum_congr rfl fun j _ => by rw [(L j).left v b s i g]
  shift v b s i m := Finset.sum_congr rfl fun j _ => by rw [(L j).shift v b s i m]
  face_lt v b s k c i hb hi := Finset.sum_congr rfl fun j _ => by rw [(L j).face_lt v b s k c i hb hi]
  face_eq v b s k c hb := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [← mul_add,(L j).face_eq v b s k c hb]
  face_gt v b s k c i hb hi := Finset.sum_congr rfl fun j _ => by rw [(L j).face_gt v b s k c i hb hi]
  window v b s i hb hv hi := by simp only [fun j => (L j).window v b s i hb hv hi,mul_zero,Finset.sum_const_zero]
  loc v v' b b' s j₀ j₁ hb hb' hv hv' h₀ h₀' h₁ h₁' hw hc i hi₀ hi₁ :=
    Finset.sum_congr rfl fun j _ => by
      rw [(L j).loc v v' b b' s j₀ j₁ hb hb' hv hv' h₀ h₀' h₁ h₁' hw hc i hi₀ hi₁]

end Bost.LocallyCompact
