module

public import Bost.Index.ClockSupport
public import Bost.Index.VectorJetBounds
public import Bost.Index.CovPast
public import Bost.Index.TestForms

@[expose] public section

noncomputable section
open Set Function Filter Topology
open scoped Classical ContDiff

namespace Bost.Index

open Bost.An Bost.An.Gr Bost.An.Ops Bost.An.Kernel Bost.Index.Concat Bost.LocallyCompact

variable {G X D : Type*} [Group G] [NormedRing D] [NormedAlgebra ℝ D]

theorem clockJet_const_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (L : List ℤ) :
    clockJet L (fun _ => (0:E)) = fun _ => 0 := by
  induction L with
  | nil => rfl
  | cons i l ih => simp only [clockJet,ih]; funext w; exact pd_const _ _ _

namespace Setting
variable {X Gh : Type*} [MulAction G X] [Monoid Gh] [MeasurableSpace Gh] [CompleteSpace D]
  (S : Setting G X Gh D)

theorem pastConnForm_jetBound {q : ℕ} {M B : ℝ} (hC : ConnJointBound S.C q M) (hM : 0 ≤ M)
    (hB : 1 ≤ B) {b : ℤ → X} (hb : FiniteJumps b) {v : ℤ → ℝ} (hv : MonoTo 0 v) :
    FormJetBounds v q B (2*((2:ℝ)^q*M)) (S.C.form (S.lift (trunc 0 b)) 0) := by
  let c := S.lift (trunc 0 b)
  have hc : Tame c := tame_lift S (jumps_trunc hb 0)
  refine FormJetBounds.of_bound (S.C.gcd_form hc 0) hB (by positivity) (fun L I hL => ?_)
  have hp : ClockPast 0 (fun w => S.C.form c 0 w I) := by
    intro v w he
    have ha (s : ℝ) (i : ℤ) : S.C.a v c s i = S.C.a w c s i := S.C.irrel v w c s i fun j hj => he j (by
      by_contra h
      exact hj (by simp [c,Setting.lift,trunc,min_eq_right (show 0 ≤ j by omega),min_eq_right (show 0 ≤ j+1 by omega)]))
    have hform : S.C.form c 0 v = S.C.form c 0 w := by
      unfold Conn.form
      congr 1
      funext i
      simp only [Conn.endpoint,he 0 le_rfl,ha,Conn.theta]
    exact congrArg (fun f : Gr ℝ => f I) hform
  rw [hp.clamp L v]
  exact ConnJointBound.form hC hM c _ 0 I L hc hv.monotone_clamp hL

theorem covPast_jetBound {q : ℕ} {M B E : ℝ} (hC : ConnJointBound S.C q M) (hM : 0 ≤ M)
    {f : Setting.Form X D} {b : ℤ → X} (hb : FiniteJumps b) {v : ℤ → ℝ} (hv : MonoTo 0 v)
    (hf : VectorFormJetBounds v (q+1) B E (f b)) :
    VectorFormJetBounds v q (2*B) (E+(2:ℝ)^q*((2*((2:ℝ)^q*M))*E)) (S.covPast f b) := by
  have ha := S.pastConnForm_jetBound hC hM hf.2.1 hb hv
  have hg := (hf.mono (Nat.le_succ q) le_rfl le_rfl)
  exact hf.d.add (VectorFormJetBounds.scalar_mul ha hg)

theorem covPast_gcd {f : Setting.Form X D} (hf : ∀ b, FiniteJumps b → GCD ∞ (f b)) {b : ℤ → X} (hb : FiniteJumps b) :
    GCD ∞ (S.covPast f b) := by
  unfold covPast cov
  exact ((hf b hb).d (by simp)).add ((S.C.lift_cd (tame_lift S (jumps_trunc hb 0)) 0).mul (hf b hb))

theorem covPast_lab {f : Setting.Form X D} (hf : ∀ b b' : ℤ → X, (∀ i ≤ (0:ℤ), b i = b' i) → f b = f b')
    (b b' : ℤ → X) (h : ∀ i ≤ (0:ℤ), b i = b' i) : S.covPast f b = S.covPast f b' := by
  have ht : trunc 0 b = trunc 0 b' := funext fun i => h _ (min_le_right _ _)
  simp only [covPast,ht,hf _ _ h]

theorem covPast_inp {q : ℕ} {M B E : ℝ} (hC : ConnJointBound S.C q M) (hM : 0 ≤ M)
    {f : Setting.Form X D} (hf : ∀ b b' : ℤ → X, (∀ i ≤ (0:ℤ), b i = b' i) → f b = f b')
    (h : ∀ b v, FiniteJumps b → MonoTo 0 v → VectorFormJetBounds v (q+1) B E (f b)) : Inp (S.covPast f) where
  lab := S.covPast_lab hf
  cont b hb := ((S.covPast_jetBound hC hM hb (v := 0) (fun _ _ _ _ => le_rfl) (h b 0 hb (fun _ _ _ _ => le_rfl))).1).of_le (by simp)
  bdd I := ⟨(E+(2:ℝ)^q*((2*((2:ℝ)^q*M))*E))*(degreeBase (2*B) I.card)^I.card,fun b v hb hv =>
    (S.covPast_jetBound hC hM hb hv (h b v hb hv)).2.2.2 [] I (by simp)⟩
end Setting
end Bost.Index
