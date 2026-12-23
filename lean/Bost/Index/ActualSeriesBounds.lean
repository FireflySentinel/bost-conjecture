module

public import Bost.Index.ActualCoeffJets
public import Bost.Index.TransportJetBounds

@[expose] public section

noncomputable section
open Set Function Filter MeasureTheory
open scoped Classical ContDiff

namespace Bost.Index.Setting

open Bost.An Bost.An.Gr Bost.An.Ops Bost.An.Kernel Bost.Index.Concat Bost.LocallyCompact

variable {G X Gh D : Type*} [Group G] [MulAction G X] [Monoid Gh] [MeasurableSpace Gh]
  [NormedRing D] [NormedAlgebra ℝ D] [CompleteSpace D] (S : Setting G X Gh D)

theorem simplex_Wpart_jetBound {q : ℕ} {M U A E Z : ℝ} (hC : ConnJointBound S.C (q+1) M) (hM : 0 ≤ M)
    (hU : 1 ≤ U) (hcut : ∀ v i n (L : List ℤ), L.length ≤ q →
      |clockJet L (fun w => Kernel.cut (len w i n)) v| ≤ U ∧ |clockJet L (fun w => deriv Kernel.cut (len w i n)) v| ≤ U)
    {f : Form X D} (hA : 1 ≤ A) (hE : 0 ≤ E)
    (hf : ∀ b v, FiniteJumps b → MonoTo 0 v → VectorFormJetBounds v q A E (f b))
    (hZ : 0 ≤ Z) (hz : ∀ m (b : ℤ → X) (g : Fin (m+1) → Gh) (v : ℤ → ℝ) (L : List ℤ),
      FiniteJumps b → MonoTo m v → v m-v 0 ≤ 9 → L.length ≤ q → |clockJet L (S.transport (S.ext b g) m) v| ≤ Z)
    (m : ℕ) {b : ℤ → X} (hb : FiniteJumps b) {v : ℤ → ℝ} (hv : MonoTo 0 v) (g : Fin (m+1) → Gh)
    (I : Finset ℤ) (L : List ℤ) (hL : L.length ≤ q) :
    ‖clockJet L (fun w => simplex (w 0+9) m (S.integrand m (Wpart S m) f b g) w I) v‖ ≤
      (2*((2:ℝ)^q)^3*Z*U*E) * timeJetMajorant (2*max (kernelJetScale q M) A) 9 8 I.card (2*q) m := by
  let B := 2*max (kernelJetScale q M) A
  let Dm := ((2:ℝ)^q)^2*(Z*((2:ℝ)^q*U*kernelJetCost q m)*E)
  have hB : 1 ≤ B := by unfold B; linarith [hA.trans (le_max_right (kernelJetScale q M) A)]
  have hDm : 0 ≤ Dm := by unfold Dm kernelJetCost; positivity
  have hG : GCD ∞ (S.integrand m (Wpart S m) f b g) :=
    (((S.Wpart_gcd m (jumps_ext S hb g)).smul (S.C.cd_z (tame_lift S (jumps_ext S hb g)) 0 m)).mapHom _
      (continuous_algebraMap ℝ D)).mul ((hf _ 0 (jumps_col S hb g) (fun _ _ _ _ => le_rfl)).1.pull _)
  have hbound := simplex_jetBound_fixed m (by norm_num : (0:ℝ) ≤ 9) I L hL hG hB hDm (fun w hw ht => by
    have hwmono := Chain.monoTo hw hv
    have hw' : MonoTo 0 (w ∘ Reidx.shift m) := by simpa using hwmono.comp_shift m
    exact S.integrand_formJetBound m hb g w (S.Wpart_formJetBound hC hM hU hcut m (jumps_ext S hb g) hwmono)
      (hf _ _ (jumps_col S hb g) hw') hZ (fun L hL => hz m b g w L hb hwmono (by rw [Chain.zero_eq hw]; linarith) hL))
  refine hbound.trans_eq ?_
  unfold Dm kernelJetCost timeJetMajorant B
  rw [two_mul,pow_add]
  ring

theorem T_Wpart_summable_bound {M A E : ℝ} (hC : ConnJointBound S.C 1 M) (hM : 0 ≤ M)
    {f : Form X D} (hA : 1 ≤ A) (hE : 0 ≤ E)
    (hf : ∀ b v, FiniteJumps b → MonoTo 0 v → VectorFormJetBounds v 0 A E (f b))
    {K : ℝ} (hK : 1 ≤ K) (hP : ∀ m : ℕ, (S.W.P (m+1)).variation.real univ ≤ K^(m+1)) (I : Finset ℤ) :
    ∃ u : ℕ → ℝ, Summable u ∧ (∀ m, 0 ≤ u m) ∧
      ∀ m b v, FiniteJumps b → MonoTo 0 v → ‖S.T m 9 (Wpart S m) f b v I‖ ≤ u m := by
  obtain ⟨U,hU,hcut⟩ := cut_clockJet_bound 0
  obtain ⟨Z,hZ,hz⟩ := S.transport_clockJet_bound (q := 1) hC hM
  let B := 2*max (kernelJetScale 0 M) A
  let L := 2*Z*U*E*K
  have hB : 1 ≤ B := by unfold B; linarith [hA.trans (le_max_right (kernelJetScale 0 M) A)]
  have hL : 0 ≤ L := by unfold L; positivity
  let u m := L * timeJetMajorant B 9 (8*K) I.card 0 m
  refine ⟨u,(summable_timeJetMajorant hB (by norm_num) (by positivity) I.card 0).mul_left L,
    fun m => mul_nonneg hL (timeJetMajorant_nonneg (zero_le_one.trans hB) (by norm_num) (by positivity) _ _ _),fun m b v hb hv => ?_⟩
  let V := 2*Z*U*E * timeJetMajorant B 9 8 I.card 0 m
  have hV : 0 ≤ V := mul_nonneg (by positivity) (timeJetMajorant_nonneg (zero_le_one.trans hB) (by norm_num) (by norm_num) _ _ _)
  have hvint := S.W.vint_norm_le hV I (F := fun g => simplex (v 0+9) m (S.integrand m (Wpart S m) f b g) v) (fun g => by
    have h := S.simplex_Wpart_jetBound (q := 0) hC hM hU hcut hA hE hf hZ
      (fun m b g v L hb hv ht hL => hz m b g v L hb hv ht (by omega)) m hb hv g I [] (by simp)
    simpa only [clockJet,pow_zero,one_pow,mul_one,Nat.mul_zero,V,B] using h)
  exact (hvint.trans (mul_le_mul_of_nonneg_left (hP m) hV)).trans_eq (by unfold V u L timeJetMajorant; rw [mul_pow,pow_succ K]; ring)

end Bost.Index.Setting
