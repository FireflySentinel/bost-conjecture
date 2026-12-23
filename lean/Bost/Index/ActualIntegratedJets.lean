module

public import Bost.Index.ActualProjectionIdentities
public import Bost.Index.RowLocality

@[expose] public section

noncomputable section
open Set Function Filter MeasureTheory
open scoped Classical ContDiff

namespace Bost.Index.Setting

open Bost.An Bost.An.Gr Bost.An.Ops Bost.An.Kernel Bost.Index.Concat Bost.LocallyCompact

variable {G X Gh D : Type*} [Group G] [MulAction G X] [Monoid Gh] [MeasurableSpace Gh]
  [NormedRing D] [NormedAlgebra ℝ D] [CompleteSpace D] (S : Setting G X Gh D) [Countable X]

omit [Countable X] in
theorem T_lab (m : ℕ) (B : ℝ) (a : Form X ℝ) (f : Form X D) (b b' : ℤ → X)
    (h : ∀ i ≤ (0:ℤ), b i = b' i) : S.T m B a f b = S.T m B a f b' := by
  have he (g : Fin (m+1) → Gh) : S.ext b g = S.ext b' g := by
    funext i
    unfold Setting.ext extLabels
    split_ifs with hi
    · exact h i hi
    · rfl
  have hl (g : Fin (m+1) → Gh) : S.col b g = S.col b' g :=
    congrArg (fun L : ℤ → X => fun i => (S.W.total g)⁻¹ • L (i+(m:ℤ))) (he g)
  funext v
  unfold Setting.T
  congr 1
  funext g
  apply congrArg (fun F => simplex (v 0+B) m F v)
  funext w
  unfold Setting.integrand
  rw [he g,hl g]

theorem P_formJetBound (hS : Good S) (hC : S.C.FinitePatterns) {f : Form X D} (hF : S.FormSmooth f)
    {q : ℕ} {A E : ℝ} (hA : 1 ≤ A) (hE : 0 ≤ E)
    (hf : ∀ b v, FiniteJumps b → MonoTo 0 v → VectorFormJetBounds v q A E (f b))
    {b : ℤ → X} (hb : FiniteJumps b) {v : ℤ → ℝ} (hv : MonoTo 0 v) :
    VectorFormJetBounds v q A (E*(S.W.P 1).variation.real univ) (S.P f b) := by
  refine ⟨FormSmooth.gcd S (FormSmooth.P S hS hC hF) hb,hA,by positivity,fun L I hL => ?_⟩
  rw [FormSmooth.clockJet_P S hS hC hF hb v I L]
  have h := S.W.vint_norm_le (M := E * degreeBase A I.card ^ I.card) (by unfold degreeBase; positivity)
    I (F := fun g : Fin 1 → Gh => ⟨fun J => clockJet L (fun w => f (S.col b g) w J) v⟩)
    (fun g => (hf _ _ (jumps_col S hb g) hv).2.2.2 L I hL)
  exact h.trans_eq (by ring)

theorem D_formJetBound (hS : Good S) (hCp : S.C.FinitePatterns) {f : Form X D} (hF : S.FormSmooth f)
    {q : ℕ} {A E M : ℝ} (hC : ConnJointBound S.C q M) (hM : 0 ≤ M) (hA : 1 ≤ A) (hE : 0 ≤ E)
    (hf : ∀ b v, FiniteJumps b → MonoTo 0 v → VectorFormJetBounds v (q+1) A E (f b))
    {b : ℤ → X} (hb : FiniteJumps b) {v : ℤ → ℝ} (hv : MonoTo 0 v) :
    VectorFormJetBounds v q (2*A) ((E+(2:ℝ)^q*((2*((2:ℝ)^q*M))*E))*(S.W.P 1).variation.real univ) (S.D f b) := by
  rw [S.D_eq_P_covPast]
  exact S.P_formJetBound hS hCp (FormSmooth.covPast S hCp hF) (by linarith) (by positivity)
    (fun b v hb hv => S.covPast_jetBound hC hM hb hv (hf b v hb hv)) hb hv

theorem T_Wpart_summable_jets (hS : Good S) (hCp : S.C.FinitePatterns) {f : Form X D} (hF : S.FormSmooth f)
    {q : ℕ} {M A E : ℝ} (hC : ConnJointBound S.C (q+1) M) (hM : 0 ≤ M) (hA : 1 ≤ A) (hE : 0 ≤ E)
    (hf : ∀ b v, FiniteJumps b → MonoTo 0 v → VectorFormJetBounds v q A E (f b))
    {K : ℝ} (hK : 1 ≤ K) (hP : ∀ m : ℕ, (S.W.P (m+1)).variation.real univ ≤ K^(m+1)) (I : Finset ℤ) :
    ∃ u : ℕ → ℝ, Summable u ∧ (∀ m, 0 ≤ u m) ∧
      ∀ m b v (L : List ℤ), FiniteJumps b → MonoTo 0 v → L.length ≤ q →
        ‖clockJet L (fun w => S.T m 9 (Wpart S m) f b w I) v‖ ≤ u m := by
  obtain ⟨U,hU,hcut⟩ := cut_clockJet_bound q
  obtain ⟨Z,hZ,hz⟩ := S.transport_clockJet_bound hC hM
  let B := 2*max (kernelJetScale q M) A
  let L := 2*((2:ℝ)^q)^3*Z*U*E*K
  have hB : 1 ≤ B := by unfold B; linarith [hA.trans (le_max_right (kernelJetScale q M) A)]
  have hL : 0 ≤ L := by unfold L; positivity
  let u m := L * timeJetMajorant B 9 (8*K) I.card (2*q) m
  refine ⟨u,(summable_timeJetMajorant hB (by norm_num) (by positivity) I.card (2*q)).mul_left L,
    fun m => mul_nonneg hL (timeJetMajorant_nonneg (zero_le_one.trans hB) (by norm_num) (by positivity) _ _ _),fun m b v J hb hv hJ => ?_⟩
  rw [FormSmooth.clockJet_T S hS hCp (S.Wpart_smooth hCp m) hF m 9 hb v I J]
  let V := 2*((2:ℝ)^q)^3*Z*U*E * timeJetMajorant B 9 8 I.card (2*q) m
  have hV : 0 ≤ V := mul_nonneg (by positivity) (timeJetMajorant_nonneg (zero_le_one.trans hB) (by norm_num) (by norm_num) _ _ _)
  have hvint := S.W.vint_norm_le hV I (F := fun g => ⟨fun I => clockJet J (fun w => simplex (w 0+9) m (S.integrand m (Wpart S m) f b g) w I) v⟩)
    (fun g => S.simplex_Wpart_jetBound hC hM hU hcut hA hE hf hZ
      (fun m b g v L hb hv ht hL => hz m b g v L hb hv ht (by omega)) m hb hv g I J hJ)
  exact (hvint.trans (mul_le_mul_of_nonneg_left (hP m) hV)).trans_eq (by unfold V u L timeJetMajorant; rw [mul_pow,pow_succ K]; ring)

theorem T_summable_jets_of_coeff (hS : Good S) (hCp : S.C.FinitePatterns) {f : Form X D} (hF : S.FormSmooth f)
    {q r : ℕ} {M A E C V : ℝ} (hC : ConnJointBound S.C q M) (hM : 0 ≤ M) (hA : 1 ≤ A) (hE : 0 ≤ E)
    (hf : ∀ b v, FiniteJumps b → MonoTo 0 v → VectorFormJetBounds v q A E (f b))
    (a : ℕ → Form X ℝ) (hAs : ∀ m, S.FormSmooth (a m)) (hV : 0 ≤ V)
    (ha : ∀ (m : ℕ) b v, FiniteJumps b → MonoTo m v → FormJetBounds v q C (V*8^m*(m+1:ℝ)^r) (a m b))
    {K : ℝ} (hK : 1 ≤ K) (hP : ∀ m : ℕ, (S.W.P (m+1)).variation.real univ ≤ K^(m+1)) (I : Finset ℤ) :
    ∃ u : ℕ → ℝ, Summable u ∧ (∀ m, 0 ≤ u m) ∧
      ∀ m b v (L : List ℤ), FiniteJumps b → MonoTo 0 v → L.length ≤ q →
        ‖clockJet L (fun w => S.T m 9 (a m) f b w I) v‖ ≤ u m := by
  obtain ⟨Z,hZ,hz⟩ := S.transport_clockJet_bound hC hM
  let B := 2*max C A
  let L := ((2:ℝ)^q)^2*Z*V*E*K
  have hB : 1 ≤ B := by unfold B; linarith [hA.trans (le_max_right C A)]
  have hL : 0 ≤ L := by unfold L; positivity
  let u m := L * timeJetMajorant B 9 (8*K) I.card (q+r) m
  refine ⟨u,(summable_timeJetMajorant hB (by norm_num) (by positivity) I.card (q+r)).mul_left L,
    fun m => mul_nonneg hL (timeJetMajorant_nonneg (zero_le_one.trans hB) (by norm_num) (by positivity) _ _ _),fun m b v J hb hv hJ => ?_⟩
  rw [FormSmooth.clockJet_T S hS hCp (hAs m) hF m 9 hb v I J]
  let V₁ := ((2:ℝ)^q)^2*Z*V*E * timeJetMajorant B 9 8 I.card (q+r) m
  have hV₁ : 0 ≤ V₁ := mul_nonneg (by positivity) (timeJetMajorant_nonneg (zero_le_one.trans hB) (by norm_num) (by norm_num) _ _ _)
  have hvint := S.W.vint_norm_le hV₁ I
    (F := fun g => ⟨fun I => clockJet J (fun w => simplex (w 0+9) m (S.integrand m (a m) f b g) w I) v⟩) (fun g => by
      let N := ((2:ℝ)^q)^2*(Z*(V*8^m*(m+1:ℝ)^r)*E)
      have hN : 0 ≤ N := by unfold N; positivity
      have hG : GCD ∞ (S.integrand m (a m) f b g) :=
        (((ha m _ 0 (jumps_ext S hb g) (fun _ _ _ _ => le_rfl)).1.smul
          (S.C.cd_z (tame_lift S (jumps_ext S hb g)) 0 m)).mapHom _
          (continuous_algebraMap ℝ D)).mul ((hf _ 0 (jumps_col S hb g) (fun _ _ _ _ => le_rfl)).1.pull _)
      have hbound := simplex_jetBound_fixed m (by norm_num : (0:ℝ) ≤ 9) I J hJ hG hB hN (fun w hw ht => by
        have hwmono := Chain.monoTo hw hv
        have hw' : MonoTo 0 (w ∘ Reidx.shift m) := by simpa using hwmono.comp_shift m
        exact S.integrand_formJetBound m hb g w (ha m _ _ (jumps_ext S hb g) hwmono)
          (hf _ _ (jumps_col S hb g) hw') hZ (fun L hL => hz m b g w L hb hwmono (by rw [Chain.zero_eq hw]; linarith) hL))
      exact hbound.trans_eq (by unfold N V₁ timeJetMajorant; rw [pow_add]; ring))
  exact (hvint.trans (mul_le_mul_of_nonneg_left (hP m) hV₁)).trans_eq (by unfold V₁ u L timeJetMajorant; rw [mul_pow,pow_succ K]; ring)

end Bost.Index.Setting
