module

public import Bost.Index.ConcatTransport
public import Bost.Index.ConcatPartition

@[expose] public section

noncomputable section
open Function Set MeasureTheory MeasureTheory.VectorMeasure
open scoped Interval

namespace Bost.Index.Concat

open Bost.An Bost.An.Gr Bost.Index Bost.LocallyCompact Bost.LocallyCompact.VectorKernelSampling

section Bound

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

def iterIns : ℕ → Finset ℤ → Finset ℤ
  | 0, J => J
  | n + 1, J => insert ((n + 1 : ℕ) : ℤ) (iterIns n J)

theorem simplexRaw_norm_le' {U : ℝ} {v : ℤ → ℝ} (hv : v 0 ≤ U) (n : ℕ) :
    ∀ (F : (ℤ → ℝ) → Gr A) (j : ℕ) (M : Finset ℤ → ℝ), (∀ K, 0 ≤ M K) →
      (∀ w K, Chain n v w → w n ≤ U → ‖F w K‖ ≤ M K * (U - w n) ^ j / j.factorial) →
      ∀ J, ‖simplexRaw U n F v J‖ ≤ M (iterIns n J) * (U - v 0) ^ (j + n) / (j + n).factorial := by
  induction n with
  | zero =>
    intro F j M _ hF J
    show ‖F v J‖ ≤ M J * (U - v 0) ^ j / j.factorial
    simpa using hF v J ⟨fun _ _ => rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩ (by simpa using hv)
  | succ n ih =>
    intro F j M hM hF J
    have hG : ∀ w (K : Finset ℤ), Chain n v w → w n ≤ U →
        ‖step U n F w K‖ ≤ M (insert ((n + 1 : ℕ) : ℤ) K) * (U - w n) ^ (j + 1) /
          (j + 1).factorial := by
      intro w K hw hwU
      simp only [step, Gr.mk_apply]
      rw [← integral_pow_sub U (w n) (M (insert ((n + 1 : ℕ) : ℤ) K)) j]
      refine intervalIntegral.norm_integral_le_of_norm_le hwU (ae_of_all _ fun t ht => ?_)
        ((continuous_const.mul ((continuous_const.sub continuous_id).pow j)).intervalIntegrable _ _)
      have h := hF (update w ((n + 1 : ℕ) : ℤ) t) (insert ((n + 1 : ℕ) : ℤ) K)
        (hw.update ht.1.le) (by rw [update_self]; exact ht.2)
      rw [update_self] at h
      exact h.trans_eq (by ring)
    have h := ih (step U n F) (j + 1) (fun K => M (insert ((n + 1 : ℕ) : ℤ) K)) (fun K => hM _) hG J
    rw [show j + (n + 1) = j + 1 + n by omega]
    exact h

theorem simplex_norm_le' {U D : ℝ} {v : ℤ → ℝ} (hv : v 0 ≤ U) (hD : U - v 0 ≤ D) (n : ℕ)
    (F : (ℤ → ℝ) → Gr A) (M : Finset ℤ → ℝ) (hM : ∀ K, 0 ≤ M K)
    (hF : ∀ w K, Chain n v w → w n ≤ U → ‖F w K‖ ≤ M K) (J : Finset ℤ) :
    ‖simplex U n F v J‖ ≤ M (iterIns n J) * D ^ n / n.factorial := by
  rw [simplex, Gr.mk_apply, norm_zsmul_neg_one_pow]
  have h := simplexRaw_norm_le' hv n F 0 M hM (fun w K hw hwU => by simpa using hF w K hw hwU) J
  rw [zero_add] at h
  exact h.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by linarith) hD n) (hM _)) (by positivity))

omit [NormedAlgebra ℝ A] in
theorem norm_tw (k : ℕ) (X : Gr A) (J : Finset ℤ) : ‖tw k X J‖ = ‖X J‖ := by
  simp only [tw, Gr.mk_apply, norm_zsmul_neg_one_pow]

theorem gcd_simplexRaw (U : ℝ) : ∀ (n : ℕ) {F : (ℤ → ℝ) → Gr A}, GCD 0 F →
    GCD 0 (simplexRaw U n F)
  | 0, _, hF => hF
  | n + 1, _, hF => gcd_simplexRaw U n (gcd_step hF U n)

theorem gcd_simplex (U : ℝ) (n : ℕ) {F : (ℤ → ℝ) → Gr A} (hF : GCD 0 F) :
    GCD 0 (simplex U n F) := fun I => (gcd_simplexRaw U n hF I).zsmul _

theorem gcd_tw (k : ℕ) {F : (ℤ → ℝ) → Gr A} (hF : GCD 0 F) : GCD 0 fun w => tw k (F w) :=
  fun I => (hF I).zsmul _

theorem gcd_const_smul (c : A) {F : (ℤ → ℝ) → Gr A} (hF : GCD 0 F) : GCD 0 fun w => c • F w :=
  fun I => (CD.const c).mul (hF I)

end Bound

section Defs

variable {G : Type*} [Group G] {X : Type*} {Gh 𝒟 : Type*} [MulAction G X] [Monoid Gh]
  [MeasurableSpace Gh] [NormedRing 𝒟] [NormedAlgebra ℝ 𝒟] [CompleteSpace 𝒟]
  (S : Setting G X Gh 𝒟)

def lab (b : ℤ → X) {n : ℕ} (g : Fin (n + 1) → Gh) : (ℤ → X) × (ℤ → X) := (S.ext b g, S.col b g)

def igr (n : ℕ) (a : Setting.Form X ℝ) (f : Setting.Form X 𝒟) (y : (ℤ → X) × (ℤ → X))
    (w : ℤ → ℝ) : Gr 𝒟 :=
  mapHom (algebraMap ℝ 𝒟) (S.C.z (S.lift y.1) 0 n w • a y.1 w) * pull (Reidx.shift n) (f y.2) w

theorem integrand_eq (n : ℕ) (a : Setting.Form X ℝ) (f : Setting.Form X 𝒟) (b : ℤ → X)
    (g : Fin (n + 1) → Gh) : S.integrand n a f b g = igr S n a f (lab S b g) := rfl

def Phi (U : ℝ) (k : ℕ) (a' : Setting.Form X ℝ) (f : Setting.Form X 𝒟)
    (y' : (ℤ → X) × (ℤ → X)) : (ℤ → ℝ) → Gr 𝒟 :=
  simplex U k (igr S k a' f y')

def Tin (U : ℝ) (k : ℕ) (a' : Setting.Form X ℝ) (f : Setting.Form X 𝒟) : Setting.Form X 𝒟 :=
  fun c w' => S.W.vint fun g' : Fin (k + 1) → Gh => Phi S U k a' f (lab S c g') w'

def twist (k : ℕ) (a : Setting.Form X ℝ) : Setting.Form X ℝ := fun L w => tw k (a L w)

structure Coef (n : ℕ) (B0 : ℝ) (a : Setting.Form X ℝ) : Prop where
  lab : ∀ L L' : ℤ → X, (∀ i ≤ (n : ℤ), L i = L' i) → a L = a L'
  supp : ∀ L w, MonoTo n w → B0 < w n - w 0 → a L w = 0
  cont : ∀ L, FiniteJumps L → GCD 0 (a L)
  bdd : ∀ J, ∃ M, ∀ L w, FiniteJumps L → MonoTo n w → ‖a L w J‖ ≤ M

structure Past (n : ℕ) (a : Setting.Form X ℝ) : Prop where
  past : ∀ L, FiniteJumps L → ∀ w w', (∀ i ≤ (n : ℤ), w i = w' i) → a L w = a L w'
  deg : ∀ L, FiniteJumps L → ∀ w J, (∃ x ∈ J, (n : ℤ) < x) → a L w J = 0

def InvCoef (a : Setting.Form X ℝ) : Prop := ∀ L, FiniteJumps L → ∀ (γ : G), a (fun i => γ • L i) = a L

structure Inp (f : Setting.Form X 𝒟) : Prop where
  lab : ∀ L L' : ℤ → X, (∀ i ≤ (0 : ℤ), L i = L' i) → f L = f L'
  cont : ∀ L, FiniteJumps L → GCD 0 (f L)
  bdd : ∀ K, ∃ M, ∀ L w, FiniteJumps L → MonoTo 0 w → ‖f L w K‖ ≤ M

structure Good : Prop where
  meas : ∀ x y : X, MeasurableSet {h : Gh | S.W.bar h • x = y}
  coset : S.C.RespectsCosetLabels S.o
  theta : ∃ M, ∀ v b s, Monotone v → Tame b → |S.C.theta v b s| ≤ M

end Defs

section Labels

variable {X : Type*}

theorem jumps_trunc {L : ℤ → X} (h : FiniteJumps L) (m : ℕ) : FiniteJumps (trunc m L) := by
  have h' : {i | L i ≠ L (i + 1)}.Finite := h
  refine h'.subset fun i hi => ?_
  simp only [mem_ofPred_eq, trunc] at hi ⊢
  by_cases him : i < m
  · rwa [min_eq_left him.le, min_eq_left (by omega)] at hi
  · rw [min_eq_right (by omega), min_eq_right (by omega)] at hi
    exact absurd rfl hi

theorem jumps_drop {L : ℤ → X} (h : FiniteJumps L) (m : ℕ) : FiniteJumps (drop m L) := by
  have h' : {i | L i ≠ L (i + 1)}.Finite := h
  refine (h'.image fun j : ℤ => j - (m : ℤ)).subset fun i hi => ?_
  refine ⟨i + m, ?_, by ring⟩
  simp only [mem_ofPred_eq, drop] at hi ⊢
  rwa [show i + m + 1 = i + 1 + m by ring]

end Labels

section Norms

variable {G : Type*} [Group G] {X : Type*} {Gh 𝒟 : Type*} [MulAction G X] [Monoid Gh]
  [MeasurableSpace Gh] [NormedRing 𝒟] [NormedAlgebra ℝ 𝒟] [CompleteSpace 𝒟]
  (S : Setting G X Gh 𝒟)

def Mig (c1 Z : ℝ) (n : ℕ) (Ma Mf : Finset ℤ → ℝ) (J : Finset ℤ) : ℝ :=
  ∑ J1 ∈ J.powerset, c1 * (Z * Ma J1) * Mf ((J \ J1).image (· - (n : ℤ)))

theorem Mig_nonneg {c1 Z : ℝ} (hc1 : 0 ≤ c1) (hZ : 0 ≤ Z) {n : ℕ} {Ma Mf : Finset ℤ → ℝ}
    (hMa : ∀ J, 0 ≤ Ma J) (hMf : ∀ J, 0 ≤ Mf J) (J : Finset ℤ) : 0 ≤ Mig c1 Z n Ma Mf J :=
  Finset.sum_nonneg fun J1 _ => mul_nonneg (mul_nonneg hc1 (mul_nonneg hZ (hMa J1))) (hMf _)

theorem norm_igr_le (n : ℕ) (a : Setting.Form X ℝ) (f : Setting.Form X 𝒟)
    (y : (ℤ → X) × (ℤ → X)) (w : ℤ → ℝ) (J : Finset ℤ) {Z : ℝ}
    (hZ : |S.C.z (S.lift y.1) 0 n w| ≤ Z) {Ma Mf : Finset ℤ → ℝ}
    (hMa : ∀ J1, ‖a y.1 w J1‖ ≤ Ma J1) (hMf : ∀ K, ‖f y.2 (w ∘ Reidx.shift n) K‖ ≤ Mf K) :
    ‖igr S n a f y w J‖ ≤ Mig ‖(1 : 𝒟)‖ Z n Ma Mf J := by
  refine (norm_mul_apply_le _ _ J).trans (Finset.sum_le_sum fun J1 _ => ?_)
  rw [mapHom_apply, Gr.smul_apply, pull, push_shift_apply, smul_eq_mul, norm_algebraMap,
    norm_mul, Real.norm_eq_abs]
  have hZ0 : 0 ≤ Z := (abs_nonneg _).trans hZ
  have h1 : |S.C.z (S.lift y.1) 0 n w| * ‖a y.1 w J1‖ ≤ Z * Ma J1 :=
    mul_le_mul hZ (hMa J1) (norm_nonneg _) hZ0
  calc |S.C.z (S.lift y.1) 0 n w| * ‖a y.1 w J1‖ * ‖(1 : 𝒟)‖ *
        ‖f y.2 (w ∘ Reidx.shift n) ((J \ J1).image (· - (n : ℤ)))‖
      = ‖(1 : 𝒟)‖ * (|S.C.z (S.lift y.1) 0 n w| * ‖a y.1 w J1‖) *
        ‖f y.2 (w ∘ Reidx.shift n) ((J \ J1).image (· - (n : ℤ)))‖ := by ring
    _ ≤ ‖(1 : 𝒟)‖ * (Z * Ma J1) * Mf ((J \ J1).image (· - (n : ℤ))) := by
      gcongr
      · exact mul_nonneg (norm_nonneg _) (mul_nonneg hZ0 ((norm_nonneg _).trans (hMa J1)))
      · exact hMf _

theorem abs_z_le {Mθ : ℝ} (hθ : ∀ v b s, Monotone v → Tame b → |S.C.theta v b s| ≤ Mθ)
    (hMθ : 0 ≤ Mθ) {b : ℤ → X} (hb : FiniteJumps b) {n : ℕ} (g : Fin (n + 1) → Gh)
    {w : ℤ → ℝ} (hw : MonoTo n w) {D : ℝ} (hD : |w n - w 0| ≤ D) :
    |S.C.z (S.lift (S.ext b g)) 0 n w| ≤ Real.exp (Mθ * D) := by
  rw [abs_of_pos (show 0 < S.C.z (S.lift (S.ext b g)) 0 n w from Real.exp_pos _)]
  exact (z_le S hθ hb g hw).trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hD hMθ))

theorem gcd_igr (n : ℕ) {a : Setting.Form X ℝ} {f : Setting.Form X 𝒟} {y : (ℤ → X) × (ℤ → X)}
    (hy : FiniteJumps y.1) (ha : GCD 0 (a y.1)) (hf : GCD 0 (f y.2)) : GCD 0 (igr S n a f y) :=
  ((GCD.smul ((S.C.cd_z (tame_lift S hy) 0 n).of_le (by simp)) ha).mapHom _
    (continuous_algebraMap ℝ 𝒟)).mul (hf.pull _)

variable {Mθ : ℝ} (hθ : ∀ v b s, Monotone v → Tame b → |S.C.theta v b s| ≤ Mθ) (hMθ : 0 ≤ Mθ)
  {k : ℕ} {a' : Setting.Form X ℝ} {f : Setting.Form X 𝒟} {Ma' Mf : Finset ℤ → ℝ}
  (hMa' : ∀ J L w, FiniteJumps L → MonoTo k w → ‖a' L w J‖ ≤ Ma' J)
  (hMf : ∀ K L w, FiniteJumps L → MonoTo 0 w → ‖f L w K‖ ≤ Mf K)
  (hMa'0 : ∀ J, 0 ≤ Ma' J) (hMf0 : ∀ K, 0 ≤ Mf K)
include hθ hMθ hMa' hMf hMa'0 hMf0

theorem norm_Phi_le {U D : ℝ} {c : ℤ → X} (hc : FiniteJumps c) (g' : Fin (k + 1) → Gh)
    {w' : ℤ → ℝ} (hw' : MonoTo 0 w') (hU : w' 0 ≤ U) (hD : U - w' 0 ≤ D) (K : Finset ℤ) :
    ‖Phi S U k a' f (lab S c g') w' K‖ ≤
      Mig ‖(1 : 𝒟)‖ (Real.exp (Mθ * D)) k Ma' Mf (iterIns k K) * D ^ k / k.factorial := by
  refine simplex_norm_le' hU hD k _ _
    (Mig_nonneg (norm_nonneg _) (Real.exp_pos _).le hMa'0 hMf0) (fun w K' hch hle => ?_) K
  have hmono : MonoTo k w := Chain.monoTo hch hw'
  have h0 : w 0 = w' 0 := Chain.zero_eq hch
  have hk0 : w' 0 ≤ w k := by have := chain_zero_le hch; exact this
  refine norm_igr_le S k a' f _ w K' (abs_z_le S hθ hMθ hc g' hmono ?_) (fun J1 => ?_) (fun K'' => ?_)
  · rw [abs_of_nonneg (by linarith)]; linarith
  · exact hMa' J1 _ w (jumps_ext S hc g') hmono
  · exact hMf K'' _ _ (jumps_col S hc g') ((hmono.comp_shift k).mono (by omega))

theorem norm_Tin_le {U D : ℝ} {c : ℤ → X} (hc : FiniteJumps c) {w' : ℤ → ℝ} (hw' : MonoTo 0 w')
    (hU : w' 0 ≤ U) (hD : U - w' 0 ≤ D) (K : Finset ℤ) :
    ‖Tin S U k a' f c w' K‖ ≤
      Mig ‖(1 : 𝒟)‖ (Real.exp (Mθ * D)) k Ma' Mf (iterIns k K) * D ^ k / k.factorial *
        (S.W.P (k + 1)).variation.real univ := by
  have hD0 : 0 ≤ D := (sub_nonneg.2 hU).trans hD
  refine S.W.vint_norm_le (by
      have := Mig_nonneg (norm_nonneg (1 : 𝒟)) (Real.exp_pos (Mθ * D)).le (n := k) hMa'0 hMf0
        (iterIns k K)
      positivity) K fun g' => ?_
  exact norm_Phi_le S hθ hMθ hMa' hMf hMa'0 hMf0 hc g' hw' hU hD K

end Norms

end Bost.Index.Concat
