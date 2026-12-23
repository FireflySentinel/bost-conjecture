module

public import Bost.Index.ActualCoeffJets
public import Bost.Index.ResidualOperator

@[expose] public section

noncomputable section
open Set Function Filter Topology
open scoped Classical ContDiff

namespace Bost.Index.Setting

open Bost.An Bost.An.Gr Bost.An.Ops Bost.An.Kernel Bost.Index.Concat Bost.LocallyCompact

variable {G X Gh D : Type*} [Group G] [MulAction G X] [Monoid Gh] [MeasurableSpace Gh]
  [NormedRing D] [NormedAlgebra ℝ D] [CompleteSpace D] (S : Setting G X Gh D)

theorem coeffC_gcd (m : ℕ) {b : ℤ → X} (hb : FiniteJumps b) : GCD ∞ (S.coeffC Kernel.cut m b) := by
  have hEv (j : ℕ) {b : ℤ → X} (hb : FiniteJumps b) : GCD ∞ (S.coeffW j b) := S.gcd_ev _ _ (tame_lift S hb)
  have hχ (i j : ℤ) : CD ∞ (fun w => Kernel.cut (w i-w j)) := CD.comp cut_smooth ((CD.coord _).sub (CD.coord _))
  have hdχ : GCD ∞ (dchiT Kernel.cut m) := GCD.smul (CD.comp cut_smooth.deriv' ((CD.coord _).sub (CD.coord _))) (GCD.const _)
  refine GCD.add ((hdχ.mul (hEv m hb)).zsmul _) (GCD.sum fun i _ => ?_)
  have hcoef : CD ∞ (fun w => Kernel.cut (w i-w 0)*Kernel.cut (w m-w i)-chiT Kernel.cut m w) :=
    ((hχ i 0).mul (hχ m i)).sub (hχ m 0)
  exact (GCD.smul hcoef ((hEv i (jumps_trunc hb i)).mul ((hEv (m-i) (jumps_drop hb i)).pull _))).zsmul _

theorem Rpart_clockJet_eq_monotone (m : ℕ) (b : ℤ → X) {v : ℤ → ℝ} (hv : Monotone v)
    (hb : FiniteJumps b) (I : Finset ℤ) (L : List ℤ) :
    clockJet L (fun w => S.Rpart m b w I) v = clockJet L (fun w => Kernel.R S.C (S.lift b) w m 0 I) v := by
  have h₁ := ((S.coeffC_clockFinite Kernel.cut m b (tame_lift S hb)).map (fun f => -f)).map (fun f : Gr ℝ => f I)
  exact clockJet_eq_monotone h₁ ((kernelR_clockFinite S.C (tame_lift S hb) m 0).map (fun f => f I))
    ((S.coeffC_gcd m hb).neg I) (cd_R S.C (tame_lift S hb) m 0 I)
    (fun w hw => congrArg (fun f : Gr ℝ => f I) (S.Rpart_eq m b hb hw)) L hv

theorem Rpart_formJetBound {q : ℕ} {M U : ℝ} (hC : ConnJointBound S.C (q+1) M) (hM : 0 ≤ M)
    (hU : 1 ≤ U) (hcut : ∀ v i n (L : List ℤ), L.length ≤ q → |clockJet L (fun w => Kernel.cut (len w i n)) v| ≤ U ∧
      |clockJet L (fun w => deriv Kernel.cut (len w i n)) v| ≤ U) (m : ℕ) {b : ℤ → X} (hb : FiniteJumps b)
    {v : ℤ → ℝ} (hv : MonoTo m v) :
    FormJetBounds v q (2*kernelJetScale q M) (residualRCost q U m) (S.Rpart m b) := by
  have hA := kernelJetScale_one q M
  have hD : 0 ≤ residualRCost q U m := by unfold residualRCost; positivity
  refine ⟨(S.coeffC_gcd m hb).neg,by linarith,hD,fun L I hL => ?_⟩
  let w := fun i : ℤ => v (min i m)
  have hw := hv.monotone_clamp
  have hp : ClockPast (m:ℤ) (fun w => S.Rpart m b w I) := by
    intro v w he
    exact congrArg (fun f : Gr ℝ => f I) ((S.Rpart_past m).past b hb v w he)
  rw [hp.clamp L v]
  by_cases hlen : v m-v 0 ≤ 6
  · rw [S.Rpart_clockJet_eq_monotone m b hw hb I L]
    exact (kernelR_formJetBound hC hM (tame_lift S hb) w hw 0 m (by simp [w,len]; linarith) hU hcut).2.2.2 L I hL
  · have he : ∀ w : ℤ → ℝ, OpenCuts w ∧ (6:ℝ)<w m-w 0 → S.Rpart m b w I=0 := by
      intro w hw
      have hh : ∀ i ∈ Finset.Ioo 0 m, w 0 ≤ w i ∧ w i ≤ w m := fun i hi =>
        ⟨hw.1.strict.monotone (by positivity),hw.1.strict.monotone (by exact_mod_cast (Finset.mem_Ioo.mp hi).2.le)⟩
      simp [Rpart,S.coeffC_eq_zero cutoff_cut m b hh (.inr hw.2)]
    have hs (s : ℤ → ℝ) (hs : OpenCuts s ∧ (6:ℝ)<s m-s 0) (j : ℤ) :
        ∀ᶠ t in 𝓝 (s j), OpenCuts (update s j t) ∧ (6:ℝ)<update s j t m-update s j t 0 :=
      (hs.1.perturb j).and (length_gt_region m 6 s hs.2 j)
    have hmel : 6 < w m-w 0 := by simpa [w] using lt_of_not_ge hlen
    obtain ⟨T,hT⟩ := (S.coeffC_clockFinite Kernel.cut m b (tame_lift S hb)).map (fun f : Gr ℝ => -f I)
    have hcont := (hT.jet L).line_continuous ((clockJet_cd L ((S.coeffC_gcd m hb).neg I)).of_le (by simp)) w
    have hz (t : ℝ) (ht : t ∈ Ioi (0:ℝ)) : clockJet L (fun z => S.Rpart m b z I) (fun i => w i+t*(i:ℝ)) = 0 := by
      have h := clockJet_region_eq hs (g := fun _ => (0:ℝ)) he L
        ⟨perturbLine_open hw ht,by
          change (6:ℝ) < w m+t*((m:ℤ):ℝ)-(w 0+t*((0:ℤ):ℝ))
          push_cast
          nlinarith [mul_nonneg ht.le (Nat.cast_nonneg (α := ℝ) m)]⟩
      exact abs_eq_zero.mp (le_antisymm ((congrArg abs h).le.trans ((clockJet_const_bound L 0 _).trans_eq abs_zero)) (abs_nonneg _))
    have hmem : (0:ℝ) ∈ closure (Ioi 0) := by rw [closure_Ioi]; exact le_rfl
    have hzero := Set.EqOn.closure (s := Ioi (0:ℝ)) (f := fun t : ℝ => clockJet L (fun z => S.Rpart m b z I) (fun i => w i+t*(i:ℝ)))
      (g := fun _ => (0:ℝ)) hz hcont continuous_const hmem
    have hzero' : clockJet L (fun z => S.Rpart m b z I) w = 0 := by simpa using hzero
    rw [hzero',abs_zero]
    exact mul_nonneg hD (by unfold degreeBase; positivity)

theorem Rpart_bdd {M : ℝ} (hC : ConnJointBound S.C 1 M) (hM : 0 ≤ M) (m : ℕ) (I : Finset ℤ) :
    ∃ A, ∀ b v, FiniteJumps b → MonoTo m v → ‖S.Rpart m b v I‖ ≤ A := by
  obtain ⟨U,hU,hcut⟩ := cut_clockJet_bound 0
  refine ⟨residualRCost 0 U m*(degreeBase (2*kernelJetScale 0 M) I.card)^I.card,fun b v hb hv => ?_⟩
  exact (S.Rpart_formJetBound hC hM hU hcut m hb hv).2.2.2 [] I (by simp)

end Bost.Index.Setting
