module

public import Bost.Index.ActualWsumLinearity
public import Bost.Index.ActualInteriorBounds

@[expose] public section

noncomputable section
open Set Function Filter MeasureTheory Metric Topology
open scoped Classical ContDiff

namespace Bost.Index.Setting

open Bost.An Bost.An.Gr Bost.An.Ops Bost.An.Kernel Bost.Index.Concat Bost.LocallyCompact Bost.An.Rows

variable {G X Gh D : Type*} [Group G] [MulAction G X] [Monoid Gh] [MeasurableSpace Gh]
  [NormedRing D] [NormedAlgebra ℝ D] [CompleteSpace D] (S : Setting G X Gh D) [Countable X]

theorem Q_square_of_jets (hS : Good S) (hCp : S.C.FinitePatterns)
    (hC : ∀ q, ∃ M : ℝ, 0 ≤ M ∧ ConnJointBound S.C q M)
    {f : Form X D} (hF : S.FormSmooth f) (hInp : InputForm 2 f) {A E : ℝ} (hA : 1 ≤ A) (hE : 0 ≤ E)
    (hf : ∀ b v, FiniteJumps b → MonoTo 0 v → VectorFormJetBounds v 2 A E (f b))
    {K : ℝ} (hK : 1 ≤ K) (hP : ∀ m : ℕ, (S.W.P (m+1)).variation.real univ ≤ K^(m+1))
    {b : ℤ → X} (hb : FiniteJumps b) {v : ℤ → ℝ} (hv : OpenCuts v) (hgap : v 0+9 ≤ v 1)
    {I : Finset ℤ} (hI : ∀ i ∈ I, i ≤ 0) : S.Q (S.Q f) b v I = S.P f b v I - S.R f b v I := by
  obtain ⟨M₀,hM₀,hC₀⟩ := hC 0
  obtain ⟨M₁,hM₁,hC₁⟩ := hC 1
  obtain ⟨M₂,hM₂,hC₂⟩ := hC 2
  have hv₀ := (adm_of_openCuts hv).1
  have hf₀ L w hL hw := (hf L w hL hw).mono (q' := 0) (by norm_num) le_rfl le_rfl
  have hf₁ L w hL hw := (hf L w hL hw).mono (q' := 1) (by norm_num) le_rfl le_rfl
  have hCov L w hL hw := S.covPast_jetBound hC₁ hM₁ hL hw (hf L w hL hw)
  have hD (L : ℤ → X) (w : ℤ → ℝ) (hL : FiniteJumps L) (hw : MonoTo 0 w) :=
    S.D_formJetBound hS hCp hF hC₁ hM₁ hA hE hf hL hw
  have hD₀ L w hL hw := (hD L w hL hw).mono (q' := 0) (by norm_num) le_rfl le_rfl
  have hD₀' := hD₀ b v hb hv₀
  have hDinp := inp_of_jetBound (S.T_lab 0 0 1 (S.covPast f)) hD
  have hfInp := inp_of_jetBound hInp.lab hf
  have hTsm (m : ℕ) : S.FormSmooth (S.T m 9 (Wpart S m) f) := FormSmooth.T S hS hCp (S.Wpart_smooth hCp m) hF m 9
  have hCgcd : S.FormSmooth (S.covPast f) := FormSmooth.covPast S hCp hF
  choose u hu hu₀ hU using fun J => S.T_Wpart_summable_jets hS hCp hF hC₂ hM₂ hA hE hf₁ hK hP J
  have hTinp (m : ℕ) : Inp (S.T m 9 (Wpart S m) f) :=
    ⟨S.T_lab m 9 (Wpart S m) f,fun L hL => (FormSmooth.gcd S (hTsm m) hL).of_le (by simp),
      fun J => ⟨u J m,fun L w hL hw => hU J m L w [] hL hw (by simp)⟩⟩
  have hDs : S.FormSmooth (S.D f) := FormSmooth.d S hS hCp hF
  obtain ⟨U,hUt,_,hbD⟩ := S.T_Wpart_summable_bound hC₁ hM₁ hD₀'.2.1 hD₀'.2.2.1 hD₀ hK hP I
  refine Q_square S hS hInp (S.covPast_inp hC₁ hM₁ hInp.lab hf)
    (fun L hL => (FormSmooth.gcd S hCgcd hL).of_le (by simp))
    (fun J i => ⟨_,fun L w hL hw => (hCov L w hL hw).2.2.2 [i] J (by simp)⟩) hDinp
    (fun L hL => (FormSmooth.gcd S hDs hL).of_le (by simp))
    (fun J i => ⟨_,fun L w hL hw => (hD L w hL hw).2.2.2 [i] J (by simp)⟩)
    (S.Wpart_bdd hC₁ hM₁) hTinp (fun m L hL => (FormSmooth.gcd S (hTsm m) hL).of_le (by simp))
    (fun m J i => ⟨u J m,fun L w hL hw => hU J m L w [i] hL hw (by simp)⟩) hb hv hgap hI ?_ ?_ ?_ ?_ ?_ ?_
    (S.D_Wsum_hasSum hS hCp hC hF hA hE hf₁ hK hP hb hv I)
    (hUt.of_norm_bounded (fun m => hbD m b v hb hv₀))
    (S.T_interior_Wpart_summable hC₂ hM₂ hA hE hf₀ hK hP hb hv₀ I)
    (S.Wsum_comp_hasSum hS hCp hC₁ hM₁ hF hfInp hA hE hf₀ hK hP hb hv hgap hI)
    (S.D_Q_add hS hCp hC hF hA hE hf hK hP hb hv I)
    (S.Wsum_Q_add hS hCp hC hF hfInp hA hE hf₁ hK hP hb hv hgap hI)
  · refine ⟨(4*(2*M₁)*E)*degreeBase (2*A) I.card^I.card,fun g => ?_⟩
    let a := S.lift (S.col b g)
    have ha := tame_lift S (jumps_col S hb g)
    have hω : FormJetBounds v 0 A (4*(2*M₁)) (S.C.omega a 0) := by
      refine FormJetBounds.of_bound ((S.C.gcd_form ha 0).d (by simp)) hA (by positivity) fun L I hL => ?_
      simpa only [Nat.zero_add,pow_one] using ConnJointBound.omega (q := 0) hC₁ hM₁ a v 0 I L ha hv.strict.monotone hL
    simpa only [clockJet,pow_zero,one_mul] using
      (VectorFormJetBounds.scalar_mul hω (hf₀ _ _ (jumps_col S hb g) hv₀)).2.2.2 [] I (by simp)
  · intro m J i
    let s := S.simplex_const_integrand_smooth hCp (S.Wpart_smooth hCp (m+1)) hF (m+1) (v 0+9) hb J
    obtain ⟨A,hA⟩ := s.local_bound v i
    obtain ⟨B,hB⟩ := (s.pd i).local_bound v i
    obtain ⟨ε,hε,hεb⟩ := Metric.eventually_nhds_iff_ball.1 (hA.and hB)
    exact ⟨ε,hε,max A B,fun g t ht => ⟨((hεb t ht).1 g).trans (le_max_left _ _),((hεb t ht).2 g).trans (le_max_right _ _)⟩⟩
  · intro m
    exact (S.simplex_const_integrand_smooth hCp (S.Wpart_smooth hCp (m+1)) hCgcd (m+1) (v 0+9) hb I).bound v
  · intro m
    exact (S.simplex_const_integrand_smooth hCp (S.interior_smooth hCp (m+1) (S.Wpart_smooth hCp (m+1))) hF (m+1) (v 0+9) hb I).bound v
  · intro m k
    exact (S.simplex_const_integrand_smooth hCp (S.cut_smooth Kernel.cut_smooth m (S.faceE_smooth hCp (k+1) (Ser.w (m+1))))
      hF m (v 0+9) hb I).bound v
  · intro m j _
    exact (S.simplex_const_integrand_smooth hCp (S.cutIdentityCoeff_smooth hCp Kernel.cut_smooth m j) hF m (v 0+9) hb I).bound v

end Bost.Index.Setting
