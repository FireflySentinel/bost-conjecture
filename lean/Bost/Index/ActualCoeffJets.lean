module

public import Bost.Index.ClockSupport
public import Bost.Index.RowOperatorIdentities
public import Bost.Index.SeriesJetMajorant

@[expose] public section

noncomputable section
open Set Function Filter Topology
open scoped Classical ContDiff

namespace Bost.Index

open Bost.An Bost.An.Gr Bost.An.Ops Bost.An.Kernel Bost.Index.Concat Bost.LocallyCompact

namespace Setting
variable {G X Gh D : Type*} [Group G] [MulAction G X] [Monoid Gh] [MeasurableSpace Gh]
  [NormedRing D] [NormedAlgebra ℝ D] [CompleteSpace D] (S : Setting G X Gh D)

theorem Wpart_gcd (m : ℕ) {b : ℤ → X} (hb : FiniteJumps b) : GCD ∞ (Wpart S m b) :=
  (S.gcd_ev _ b (tame_lift S hb)).smul (by change CD ∞ (fun w : ℤ → ℝ => Kernel.cut (w m-w 0)); simpa [len] using cd_cut 0 m)

theorem Wpart_formJetBound {q : ℕ} {M U : ℝ} (hC : ConnJointBound S.C (q+1) M) (hM : 0 ≤ M)
    (hU : 1 ≤ U) (hcut : ∀ v i n (L : List ℤ), L.length ≤ q → |clockJet L (fun w => Kernel.cut (len w i n)) v| ≤ U ∧
      |clockJet L (fun w => deriv Kernel.cut (len w i n)) v| ≤ U) (m : ℕ) {b : ℤ → X} (hb : FiniteJumps b)
    {v : ℤ → ℝ} (hv : MonoTo m v) :
    FormJetBounds v q (kernelJetScale q M) ((2:ℝ)^q*U*kernelJetCost q m) (Wpart S m b) := by
  have hA := kernelJetScale_one q M
  have hD : 0 ≤ (2:ℝ)^q*U*kernelJetCost q m := by unfold kernelJetCost; positivity
  refine ⟨S.Wpart_gcd m hb,hA,hD,fun L I hL => ?_⟩
  by_cases hlen : v m-v 0 ≤ 3
  · let w := fun i : ℤ => v (min i m)
    have hw := hv.monotone_clamp
    have hl : len w 0 m = v m-v 0 := by simp [w,len]
    have h₁ : FormJetBounds w q (kernelJetScale q M) (kernelJetCost q m) (S.coeffW m b) := by
      refine ⟨S.gcd_ev _ _ (tame_lift S hb),hA,by unfold kernelJetCost; positivity,fun K J hK => ?_⟩
      rw [S.coeffW_clockJet_eq_monotone m b hw (tame_lift S hb) J K]
      exact (kernelW_formJetBound hC hM (tame_lift S hb) w hw 0 m (by rw [hl]; linarith)).2.2.2 K J hK
    have h₂ := h₁.smul (cd_cut 0 m) (zero_le_one.trans hU) (fun K hK => (hcut w 0 m K hK).1)
    have hp : ClockPast (m:ℤ) (fun w => Wpart S m b w I) := by
      intro v w he
      exact congrArg (fun f : Gr ℝ => f I) ((cut_ev_past S Kernel.cut (Setting.w_homog m)).past b hb v w he)
    rw [hp.clamp L v]
    have he : Wpart S m b = fun w => Kernel.cut (len w 0 m) • S.coeffW m b w := by
      funext w
      simp [Wpart,Bost.Index.cut,chiT,len]
    rw [he]
    simpa only [mul_assoc] using h₂.2.2.2 L I hL
  · have he : ∀ w : ℤ → ℝ, (3:ℝ)<w m-w 0 → Wpart S m b w I = 0 := by
      intro w hw
      simp [Wpart,Bost.Index.cut,chiT,Kernel.cut_zero hw.le]
    have hh := clockJet_region_eq (length_gt_region m 3) (g := fun _ => (0:ℝ)) he L (lt_of_not_ge hlen)
    rw [hh]
    have hh₀ : |clockJet L (fun _ => (0:ℝ)) v| ≤ 0 := by simpa using clockJet_const_bound L 0 v
    exact hh₀.trans (mul_nonneg hD (by unfold degreeBase; positivity))

theorem Wpart_bdd {M : ℝ} (hC : ConnJointBound S.C 1 M) (hM : 0 ≤ M) (m : ℕ) (I : Finset ℤ) :
    ∃ A, ∀ b v, FiniteJumps b → MonoTo m v → ‖Wpart S m b v I‖ ≤ A := by
  obtain ⟨U,hU,hcut⟩ := cut_clockJet_bound 0
  refine ⟨(2:ℝ)^0*U*kernelJetCost 0 m*(degreeBase (kernelJetScale 0 M) I.card)^I.card,fun b v hb hv => ?_⟩
  exact (S.Wpart_formJetBound hC hM hU hcut m hb hv).2.2.2 [] I (by simp)
end Setting
end Bost.Index
