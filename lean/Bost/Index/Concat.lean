module

public import Bost.Index.ConcatIdentity
public import Bost.Index.ConcatCov

@[expose] public section

noncomputable section
open Function Set MeasureTheory MeasureTheory.VectorMeasure

namespace Bost.Index.Concat

open Bost.An Bost.An.Gr Bost.Index Bost.LocallyCompact Bost.LocallyCompact.VectorKernelSampling

section Unit

variable {G : Type*} [Group G] {X : Type*} [MulAction G X]

theorem coef_one {B0 : ℝ} (h0 : 0 ≤ B0) : Coef (X := X) 0 B0 1 where
  lab _ _ _ := rfl
  supp _ w _ h := by simp only [Nat.cast_zero, sub_self] at h; linarith
  cont _ _ := GCD.const _
  bdd J := ⟨1, fun _ _ _ _ => by
    rw [Pi.one_apply, Pi.one_apply, one_apply]
    split_ifs <;> simp⟩

theorem past_one : Past (X := X) 0 1 where
  past _ _ _ _ _ := rfl
  deg _ _ _ J h := by
    obtain ⟨x, hx, _⟩ := h
    rw [Pi.one_apply, Pi.one_apply, one_apply, ite_eq_right (Finset.ne_empty_of_mem hx)]

theorem inv_one : InvCoef (G := G) (1 : Setting.Form X ℝ) := fun _ _ _ => rfl

theorem twist_zero (a : Setting.Form X ℝ) : twist 0 a = a := by
  funext L w
  ext J
  simp only [twist, tw, Gr.mk_apply, zero_mul, pow_zero, one_smul]

theorem twist_one (k : ℕ) : twist k (1 : Setting.Form X ℝ) = 1 := by
  funext L w
  ext J
  simp only [twist, tw, Gr.mk_apply, Pi.one_apply, one_apply]
  split_ifs with h
  · subst h
    simp
  · simp

theorem concat_one_right {m : ℕ} {B0 : ℝ} {a : Setting.Form X ℝ} (ha : Coef m B0 a) :
    concat m a 1 = a := by
  funext L w
  simp only [concat]
  rw [show pull (Reidx.shift m) ((1 : Setting.Form X ℝ) (drop m L)) w = 1 by
    simp only [Pi.one_apply, pull, map_one], mul_one]
  exact congrFun (ha.lab _ _ fun i hi => by simp only [trunc]; rw [min_eq_left hi]) w

end Unit

variable {G : Type*} [Group G] {X : Type*} {Gh 𝒟 : Type*} [MulAction G X] [Monoid Gh]
  [MeasurableSpace Gh] [NormedRing 𝒟] [NormedAlgebra ℝ 𝒟] [CompleteSpace 𝒟]
  (S : Setting G X Gh 𝒟) [Countable X]

theorem T_T (hS : Good S) {m k : ℕ} {B B' B'' B0 B0' : ℝ} (h0 : 0 ≤ B0) (h0' : 0 ≤ B0')
    (hB : B0 ≤ B) (hB' : B0' ≤ B') (hB'' : B0 + B0' ≤ B'') {a a' : Setting.Form X ℝ}
    (ha : Coef m B0 a) (hpa : Past m a) (ha' : Coef k B0' a') (hinv : InvCoef (G := G) a')
    {f : Setting.Form X 𝒟} (hf : Inp f) {b : ℤ → X} (hb : FiniteJumps b) {v : ℤ → ℝ}
    (hv : Adm v) {I : Finset ℤ} (hI : ∀ i ∈ I, i ≤ 0) :
    S.T m B a (S.T k B' a' f) b v I =
      (-1 : ℤ) ^ (k * m) • S.T (m + k) B'' (concat m (twist k a) a') f b v I := by
  obtain ⟨Mθ0, hθ0⟩ := hS.theta
  have hθ : ∀ v b s, Monotone v → Tame b → |S.C.theta v b s| ≤ max Mθ0 0 :=
    fun v b s h1 h2 => (hθ0 v b s h1 h2).trans (le_max_left _ _)
  have hMθ : (0 : ℝ) ≤ max Mθ0 0 := le_max_right _ _
  choose Ma0 hMa0 using ha.bdd
  choose Ma'0 hMa'0 using ha'.bdd
  choose Mf0 hMf0 using hf.bdd
  have hMa : ∀ J L w, FiniteJumps L → MonoTo m w → ‖a L w J‖ ≤ max (Ma0 J) 0 :=
    fun J L w h1 h2 => (hMa0 J L w h1 h2).trans (le_max_left _ _)
  have hMa' : ∀ J L w, FiniteJumps L → MonoTo k w → ‖a' L w J‖ ≤ max (Ma'0 J) 0 :=
    fun J L w h1 h2 => (hMa'0 J L w h1 h2).trans (le_max_left _ _)
  have hMf : ∀ K L w, FiniteJumps L → MonoTo 0 w → ‖f L w K‖ ≤ max (Mf0 K) 0 :=
    fun K L w h1 h2 => (hMf0 K L w h1 h2).trans (le_max_left _ _)
  have hMa0' : ∀ J, 0 ≤ max (Ma0 J) 0 := fun J => le_max_right _ _
  have hMa'0' : ∀ J, 0 ≤ max (Ma'0 J) 0 := fun J => le_max_right _ _
  have hMf0' : ∀ K, 0 ≤ max (Mf0 K) 0 := fun K => le_max_right _ _
  have hU : v 0 ≤ v 0 + B'' := by linarith
  have hD : v 0 + B'' - v 0 ≤ B'' := by linarith
  have hB''0 : 0 ≤ B'' := by linarith
  rw [T_reduce S h0 h0' hB hB' hB'' ha ha' b v hv]
  obtain ⟨G1, hG1⟩ : ∃ G1 : (ℤ → X) × (ℤ → X) → 𝒟,
      G1 = fun y => simplex (v 0 + B'') m (igr S m a (Tin S (v 0 + B'') k a' f) y) v I := ⟨_, rfl⟩
  obtain ⟨Xh, hXh⟩ : ∃ Xh : (ℤ → X) × (ℤ → X) → (ℤ → X) × (ℤ → X) → 𝒟,
      Xh = fun y y' => simplex (v 0 + B'') m
        (igr S m a (fun _ => Phi S (v 0 + B'') k a' f y') y) v I := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : (ℤ → X) × (ℤ → X) → 𝒟,
      R = fun z => simplex (v 0 + B'') (m + k)
        (igr S (m + k) (concat m (twist k a) a') f z) v I := ⟨_, rfl⟩
  have hLHS : (S.W.vint fun g : Fin (m + 1) → Gh => simplex (v 0 + B'') m
      (igr S m a (Tin S (v 0 + B'') k a' f) (lab S b g)) v) I =
      ∫ᵛ g, G1 (lab S b g) ∂[rowMul; S.W.P (m + 1)] := by
    rw [hG1]; rfl
  have hRHS : S.T (m + k) B'' (concat m (twist k a) a') f b v I =
      ∫ᵛ g, R (lab S b g) ∂[rowMul; S.W.P (m + k + 1)] := by
    rw [hR]; rfl
  rw [hLHS, hRHS]
  set MR := Mig ‖(1 : 𝒟)‖ (Real.exp (max Mθ0 0 * B'')) (m + k)
    (fun J1 => ∑ J2 ∈ J1.powerset, max (Ma0 J2) 0 * max (Ma'0 ((J1 \ J2).image (· - (m : ℤ)))) 0)
    (fun K => max (Mf0 K) 0) (iterIns (m + k) I) * B'' ^ (m + k) / (m + k).factorial with hMR
  have hRb : ∀ g : Fin (m + k + 1) → Gh, ‖R (lab S b g)‖ ≤ MR := by
    intro g
    rw [hR]
    refine simplex_norm_le' hU hD (m + k) _ _ (Mig_nonneg (norm_nonneg _) (Real.exp_pos _).le
      (fun J1 => Finset.sum_nonneg fun J2 _ => mul_nonneg (hMa0' _) (hMa'0' _)) hMf0')
      (fun w K hw hwU => ?_) I
    have hmono : MonoTo ((m + k : ℕ) : ℤ) w := Chain.monoTo hw hv.1
    have h0w : w 0 = v 0 := Chain.zero_eq hw
    have hle : v 0 ≤ w ((m + k : ℕ) : ℤ) := chain_zero_le hw
    exact norm_igr_le S (m + k) _ f _ w K (abs_z_le S hθ hMθ hb g hmono
      (by rw [abs_of_nonneg (by linarith)]; linarith))
      (fun J1 => norm_concat_le hMa hMa' (jumps_ext S hb g) hmono J1)
      (fun K' => hMf K' _ _ (jumps_col S hb g) ((hmono.comp_shift _).mono (by simp)))
  set MT : Finset ℤ → ℝ := fun K => Mig ‖(1 : 𝒟)‖ (Real.exp (max Mθ0 0 * B'')) k
    (fun J => max (Ma'0 J) 0) (fun K => max (Mf0 K) 0) (iterIns k K) * B'' ^ k / k.factorial *
      (S.W.P (k + 1)).variation.real univ with hMT
  have hMT0 : ∀ K, 0 ≤ MT K := fun K => by
    have := Mig_nonneg (norm_nonneg (1 : 𝒟)) (Real.exp_pos (max Mθ0 0 * B'')).le (n := k)
      hMa'0' hMf0' (iterIns k K)
    have hvar : 0 ≤ (S.W.P (k + 1)).variation.real univ := measureReal_nonneg
    positivity
  have hG1b : ∀ g : Fin (m + 1) → Gh, ‖G1 (lab S b g)‖ ≤
      Mig ‖(1 : 𝒟)‖ (Real.exp (max Mθ0 0 * B'')) m (fun J => max (Ma0 J) 0) MT (iterIns m I) *
        B'' ^ m / m.factorial := by
    intro g
    rw [hG1]
    refine simplex_norm_le' hU hD m _ _ (Mig_nonneg (norm_nonneg _) (Real.exp_pos _).le hMa0' hMT0)
      (fun w K hw hwU => ?_) I
    have hmono : MonoTo m w := Chain.monoTo hw hv.1
    have h0w : w 0 = v 0 := Chain.zero_eq hw
    have hle : v 0 ≤ w m := chain_zero_le hw
    have hs : (w ∘ Reidx.shift m) 0 = w m := by simp
    exact norm_igr_le S m a _ _ w K (abs_z_le S hθ hMθ hb g hmono
      (by rw [abs_of_nonneg (by linarith)]; linarith))
      (fun J1 => hMa J1 _ w (jumps_ext S hb g) hmono)
      (fun K' => norm_Tin_le S hθ hMθ hMa' hMf hMa'0' hMf0' (jumps_col S hb g)
        ((hmono.comp_shift m).mono (by omega)) (by rw [hs]; exact hwU) (by rw [hs]; linarith) K')
  have hII : ∀ g : Fin (m + 1) → Gh, HasSum (fun y' : range (lab S (S.col b g) (n := k)) =>
      S.W.P (k + 1) (lab S (S.col b g) ⁻¹' {(y' : (ℤ → X) × (ℤ → X))}) * Xh (lab S b g) y')
      (G1 (lab S b g)) := fun g => by
    rw [hXh, hG1]
    exact hasSum_G1 S hS.meas hθ hMθ hMa hMa' hMf hMa0' hMa'0' hMf0' ha.cont ha'.cont hf.cont hv
      hU hD hb g I
  have hIII : ∀ gg : Fin ((m + 1) + (k + 1)) → Gh,
      Xh (lab S b (fstL gg)) (lab S (S.col b (fstL gg)) (sndL gg)) =
        (-1 : ℤ) ^ (k * m) • R (lab S b (mrg m k gg)) := fun gg => by
    rw [hXh, hR]
    exact simplex_mrg S hS.coset ha hpa ha' hinv hf hb hv hU hI gg
  have hL0 := hasSum_vint_label (S.W.P (m + 1)) (lab S b (n := m)) (countable_range_lab S hb m)
    (fun z => meas_lab S hS.meas b id (fun j => ⟨j, fun _ => rfl⟩) z) G1 (hG1b)
  obtain ⟨E2, hE2⟩ : ∃ E2 : ((ℤ → X) × (ℤ → X)) × ((ℤ → X) × (ℤ → X)) →
      Set (Fin ((m + 1) + (k + 1)) → Gh),
      E2 = fun p => joint (lab S b (n := m) ⁻¹' {p.1}) (lab S p.1.2 (n := k) ⁻¹' {p.2}) :=
    ⟨_, rfl⟩
  have hmem : ∀ p gg, gg ∈ E2 p ↔
      (lab S b (fstL gg) = p.1 ∧ lab S p.1.2 (sndL gg) = p.2) := fun p gg => by
    rw [hE2]; exact Iff.rfl
  have hmfst : Measurable fun gg : Fin ((m + 1) + (k + 1)) → Gh => fstL gg :=
    measurable_pi_iff.mpr fun i => measurable_pi_apply _
  have hmsnd : Measurable fun gg : Fin ((m + 1) + (k + 1)) → Gh => sndL gg :=
    measurable_pi_iff.mpr fun i => measurable_pi_apply _
  have hE2m : ∀ p, MeasurableSet (E2 p) := fun p => by
    rw [hE2]
    exact ((meas_lab S hS.meas b id (fun j => ⟨j, fun _ => rfl⟩) p.1).preimage hmfst).inter
      ((meas_lab S hS.meas p.1.2 id (fun j => ⟨j, fun _ => rfl⟩) p.2).preimage hmsnd)
  have hJ := hasSum_vint_part (S.W.P ((m + 1) + (k + 1))) E2 hE2m
    (fun p q hpq => Set.disjoint_left.2 fun gg hp hq => hpq (by
      obtain ⟨hp1, hp2⟩ := (hmem p gg).1 hp
      obtain ⟨hq1, hq2⟩ := (hmem q gg).1 hq
      have e1 : p.1 = q.1 := hp1.symm.trans hq1
      exact Prod.ext e1 (hp2.symm.trans (by rw [e1]; exact hq2))))
    (fun gg => ⟨(lab S b (fstL gg), lab S (S.col b (fstL gg)) (sndL gg)), (hmem _ gg).2 ⟨rfl, rfl⟩⟩)
    (((countable_range_lab S hb m).biUnion fun y hy =>
      (countable_singleton y).prod (countable_range_lab S (b := y.2) (by
        obtain ⟨g, rfl⟩ := hy
        exact jumps_col S hb g) k)).mono (by
      rintro ⟨y, y'⟩ ⟨gg, hgg⟩
      obtain ⟨h1, h2⟩ := (hmem _ gg).1 hgg
      simp only [mem_iUnion]
      exact ⟨y, ⟨fstL gg, h1⟩, rfl, ⟨sndL gg, h2⟩⟩))
    (fun p => Xh p.1 p.2) (M := MR)
    (fun p ⟨gg, hgg⟩ => by
      obtain ⟨h1, h2⟩ := (hmem _ gg).1 hgg
      rw [← h2, ← h1]
      show ‖Xh (lab S b (fstL gg)) (lab S (S.col b (fstL gg)) (sndL gg))‖ ≤ MR
      rw [hIII, norm_zsmul_neg_one_pow]
      exact hRb _)
    (fun gg => Xh (lab S b (fstL gg)) (lab S (S.col b (fstL gg)) (sndL gg)))
    (fun p gg hgg => by
      obtain ⟨h1, h2⟩ := (hmem _ gg).1 hgg
      rw [← h2, ← h1]
      rfl)
  have eprod : ∀ p, S.W.P ((m + 1) + (k + 1)) (E2 p) =
      S.W.P (m + 1) (lab S b (n := m) ⁻¹' {p.1}) * S.W.P (k + 1) (lab S p.1.2 (n := k) ⁻¹' {p.2}) :=
    fun p => by
      rw [hE2]
      exact S.W.prod (m + 1) (k + 1) _ _
        (meas_lab S hS.meas b id (fun j => ⟨j, fun _ => rfl⟩) p.1)
        (meas_lab S hS.meas p.1.2 id (fun j => ⟨j, fun _ => rfl⟩) p.2)
  simp only [eprod] at hJ
  have hfib : ∀ y : (ℤ → X) × (ℤ → X), HasSum (fun y' => S.W.P (m + 1) (lab S b (n := m) ⁻¹' {y}) *
      S.W.P (k + 1) (lab S y.2 (n := k) ⁻¹' {y'}) * Xh y y')
      (S.W.P (m + 1) (lab S b (n := m) ⁻¹' {y}) * G1 y) := by
    intro y
    by_cases hy : y ∈ range (lab S b (n := m))
    · obtain ⟨g, rfl⟩ := hy
      have h1 := (hasSum_subtype_iff_of_support_subset
        (f := fun y' => S.W.P (k + 1) (lab S (S.col b g) (n := k) ⁻¹' {y'}) * Xh (lab S b g) y')
        (s := range (lab S (S.col b g) (n := k))) (fun y' hy' => by
          by_contra hn
          apply hy'
          have he : lab S (S.col b g) (n := k) ⁻¹' {y'} = ∅ := by
            ext g'
            simp only [mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false]
            exact fun h => hn ⟨g', h⟩
          simp only [he, VectorMeasure.empty, zero_mul])).1 (hII g)
      show HasSum (fun y' => S.W.P (m + 1) (lab S b (n := m) ⁻¹' {lab S b g}) *
        S.W.P (k + 1) (lab S (S.col b g) (n := k) ⁻¹' {y'}) * Xh (lab S b g) y') _
      simp only [mul_assoc]
      exact h1.mul_left _
    · have he : lab S b (n := m) ⁻¹' {y} = ∅ := by
        ext g
        simp only [mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false]
        exact fun h => hy ⟨g, h⟩
      simp only [he, VectorMeasure.empty, zero_mul]
      exact hasSum_zero
  have hLJ := hL0.unique (hJ.prod_fiberwise hfib)
  have hR0 := hasSum_vint_label (S.W.P (m + k + 1)) (lab S b (n := m + k))
    (countable_range_lab S hb (m + k))
    (fun z => meas_lab S hS.meas b id (fun j => ⟨j, fun _ => rfl⟩) z) R hRb
  have hJR := hasSum_vint_label (S.W.P ((m + 1) + (k + 1))) (fun gg => lab S b (mrg m k gg))
    ((countable_range_lab S hb (m + k)).mono (by rintro _ ⟨gg, rfl⟩; exact ⟨mrg m k gg, rfl⟩))
    (fun z => meas_lab S hS.meas b (mrg m k)
      (fun j => ⟨if j ≤ m then j else j + 1, fun gg => pre_mrg S.W m k gg j⟩) z)
    (fun z => (-1 : ℤ) ^ (k * m) • R z) (M := MR)
    (fun gg => by rw [norm_zsmul_neg_one_pow]; exact hRb _)
  have e2 : ∀ z, S.W.P ((m + 1) + (k + 1)) ((fun gg => lab S b (mrg m k gg)) ⁻¹' {z}) *
      ((-1 : ℤ) ^ (k * m) • R z) =
      (-1 : ℤ) ^ (k * m) • (S.W.P (m + k + 1) (lab S b (n := m + k) ⁻¹' {z}) * R z) := fun z => by
    rw [show (fun gg => lab S b (mrg m k gg)) ⁻¹' {z} = mrg m k ⁻¹' (lab S b ⁻¹' {z}) from rfl,
      P_mrg S m k (lab S b ⁻¹' {z}) (meas_lab S hS.meas b id (fun j => ⟨j, fun _ => rfl⟩) z),
      mul_smul_comm]
  simp only [e2] at hJR
  have hJR' := hJR.unique (hR0.const_smul ((-1 : ℤ) ^ (k * m)))
  rw [hLJ, ← hJR']
  congr 1
  funext gg
  exact hIII gg


theorem P_P (hS : Good S) {f : Setting.Form X 𝒟} (hf : Inp f) {b : ℤ → X} (hb : FiniteJumps b)
    {v : ℤ → ℝ} (hv : Adm v) {I : Finset ℤ} (hI : ∀ i ∈ I, i ≤ 0) :
    S.P (S.P f) b v I = S.P f b v I := by
  have h := T_T S hS (m := 0) (k := 0) (B := 0) (B' := 0) (B'' := 0) le_rfl le_rfl le_rfl le_rfl
    (by norm_num) (coef_one le_rfl) past_one (coef_one le_rfl) inv_one hf hb hv hI
  have hc : concat 0 (twist 0 (1 : Setting.Form X ℝ)) 1 = 1 := by
    rw [twist_zero]
    exact concat_one _
  rw [hc, mul_zero, pow_zero, one_smul] at h
  exact h

theorem T_P (hS : Good S) {m : ℕ} {B B0 : ℝ} (h0 : 0 ≤ B0) (hB : B0 ≤ B) {a : Setting.Form X ℝ}
    (ha : Coef m B0 a) (hpa : Past m a) {f : Setting.Form X 𝒟} (hf : Inp f) {b : ℤ → X}
    (hb : FiniteJumps b) {v : ℤ → ℝ} (hv : Adm v) {I : Finset ℤ} (hI : ∀ i ∈ I, i ≤ 0) :
    S.T m B a (S.P f) b v I = S.T m B a f b v I := by
  have h := T_T S hS (k := 0) (B' := 0) (B'' := B) h0 le_rfl hB le_rfl (by linarith) ha hpa
    (coef_one le_rfl) inv_one hf hb hv hI
  rw [twist_zero, concat_one_right ha, zero_mul, pow_zero, one_smul, Nat.add_zero] at h
  exact h

theorem P_T (hS : Good S) {k : ℕ} {B' B0' : ℝ} (h0' : 0 ≤ B0') (hB' : B0' ≤ B')
    {a' : Setting.Form X ℝ} (ha' : Coef k B0' a') (hinv : InvCoef (G := G) a')
    {f : Setting.Form X 𝒟} (hf : Inp f) {b : ℤ → X} (hb : FiniteJumps b) {v : ℤ → ℝ}
    (hv : Adm v) {I : Finset ℤ} (hI : ∀ i ∈ I, i ≤ 0) :
    S.P (S.T k B' a' f) b v I = S.T k B' a' f b v I := by
  have h := T_T S hS (m := 0) (B := 0) (B'' := B') le_rfl h0' le_rfl hB' (by linarith)
    (coef_one le_rfl) past_one ha' hinv hf hb hv hI
  have hc : concat 0 (twist k (1 : Setting.Form X ℝ)) a' = a' := by
    rw [twist_one]
    exact concat_one a'
  rw [hc, mul_zero, pow_zero, one_smul, Nat.zero_add] at h
  exact h

end Bost.Index.Concat
