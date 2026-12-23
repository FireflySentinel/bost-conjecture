module

public import Bost.Index.ActualResidualJets
public import Bost.Index.ActualSeriesDerivatives
public import Bost.Index.ActualCompositionBounds

@[expose] public section

noncomputable section
open Set Function Filter MeasureTheory Metric Topology
open scoped Classical ContDiff

namespace Bost.Index.Setting

open Bost.An Bost.An.Gr Bost.An.Ops Bost.An.Kernel Bost.Index.Concat Bost.LocallyCompact Bost.An.Rows

variable {G X Gh D : Type*} [Group G] [MulAction G X] [Monoid Gh] [MeasurableSpace Gh]
  [NormedRing D] [NormedAlgebra ℝ D] [CompleteSpace D] (S : Setting G X Gh D) [Countable X]

theorem T_Rpart_summable_jets (hS : Good S) (hCp : S.C.FinitePatterns)
    {q : ℕ} {M A E : ℝ} (hC : ConnJointBound S.C (q+1) M) (hM : 0 ≤ M)
    {f : Form X D} (hF : S.FormSmooth f) (hA : 1 ≤ A) (hE : 0 ≤ E)
    (hf : ∀ b v, FiniteJumps b → MonoTo 0 v → VectorFormJetBounds v q A E (f b))
    {K : ℝ} (hK : 1 ≤ K) (hP : ∀ m : ℕ, (S.W.P (m+1)).variation.real univ ≤ K^(m+1)) (I : Finset ℤ) :
    ∃ u : ℕ → ℝ, Summable u ∧ (∀ m, 0 ≤ u m) ∧
      ∀ m b v (L : List ℤ), FiniteJumps b → MonoTo 0 v → L.length ≤ q →
        ‖clockJet L (fun w => S.T m 9 (S.Rpart m) f b w I) v‖ ≤ u m := by
  obtain ⟨U,hU,hcut⟩ := cut_clockJet_bound q
  have hCq : ConnJointBound S.C q M := fun b v s L hb hv hL => hC b v s L hb hv (by omega)
  exact S.T_summable_jets_of_coeff hS hCp hF hCq hM hA hE hf (S.Rpart) (S.Rpart_smooth hCp)
    (C := 2*kernelJetScale q M) (V := residualRBase q U) (r := 2*q+1)
    (by unfold residualRBase; positivity)
    (fun m b v hb hv => S.Rpart_formJetBound hC hM hU hcut m hb hv) hK hP I

theorem T_odd_compose_of_jets (hS : Good S) (hCp : S.C.FinitePatterns)
    (hC : ∀ q, ∃ M : ℝ, 0 ≤ M ∧ ConnJointBound S.C q M)
    {f : Form X D} (hF : S.FormSmooth f) (hInp : Inp f) (hLocal : S.TerminalClockLocal f) {A E : ℝ} (hA : 1 ≤ A) (hE : 0 ≤ E)
    (hf : ∀ b v, FiniteJumps b → MonoTo 0 v → VectorFormJetBounds v 1 A E (f b))
    {K : ℝ} (hK : 1 ≤ K) (hP : ∀ m : ℕ, (S.W.P (m+1)).variation.real univ ≤ K^(m+1))
    (m : ℕ) {b : ℤ → X} (hb : FiniteJumps b) {v : ℤ → ℝ} (hv : OpenCuts v) (hgap : v 0+9 ≤ v 1)
    {I : Finset ℤ} (hI : ∀ i ∈ I, i < 0) :
    S.T m 9 (residualCoeffForm S .odd m) f b v I =
      S.D (S.T m 9 (S.Rpart m) f) b v I +
      ∑ i ∈ Finset.Ioo 0 m, S.T i 9 (Wpart S i) (S.T (m-i) 9 (S.Rpart (m-i)) f) b v I := by
  obtain ⟨M₁,hM₁,hC₁⟩ := hC 1
  obtain ⟨M₂,hM₂,hC₂⟩ := hC 2
  choose u hu hu₀ hBd using fun J => S.T_Rpart_summable_jets hS hCp hC₂ hM₂ hF hA hE hf hK hP J
  have hTsm (m : ℕ) : S.FormSmooth (S.T m 9 (S.Rpart m) f) := FormSmooth.T S hS hCp (S.Rpart_smooth hCp m) hF m 9
  have hTinp (m : ℕ) : Inp (S.T m 9 (S.Rpart m) f) :=
    ⟨S.T_lab m 9 (S.Rpart m) f,fun L hL => (FormSmooth.gcd S (hTsm m) hL).of_le (by simp),
      fun J => ⟨u J m,fun L w hL hw => hBd J m L w [] hL hw (by simp)⟩⟩
  refine S.T_odd_compose hS hb m hInp hLocal (fun L hL => (FormSmooth.gcd S hF hL).of_le (by simp))
    (S.Wpart_bdd hC₁ hM₁) (S.Rpart_bdd hC₁ hM₁) (hTinp m) (fun L hL => (FormSmooth.gcd S (hTsm m) hL).of_le (by simp))
    (fun J i => ⟨u J m,fun L w hL hw => hBd J m L w [i] hL hw (by simp)⟩) hv (hgap.trans (hv.strict.monotone (by omega))) hI ?_ ?_
  · intro J i
    let s := S.simplex_const_integrand_smooth hCp (S.Rpart_smooth hCp m) hF m (v 0+9) hb J
    obtain ⟨A,hA⟩ := s.local_bound v i
    obtain ⟨B,hB⟩ := (s.pd i).local_bound v i
    obtain ⟨ε,hε,hεb⟩ := Metric.eventually_nhds_iff_ball.1 (hA.and hB)
    exact ⟨ε,hε,max A B,fun g t ht => ⟨((hεb t ht).1 g).trans (le_max_left _ _),((hεb t ht).2 g).trans (le_max_right _ _)⟩⟩
  · intro j _
    exact (S.simplex_const_integrand_smooth hCp (S.oddPiece_smooth hCp m j) hF m (v 0+9) hb I).bound v

end Bost.Index.Setting
