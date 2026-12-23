module

public import Bost.Index.ActualSeriesBounds

@[expose] public section

noncomputable section
open Set Function Filter MeasureTheory
open scoped Classical ContDiff

namespace Bost.Index.Setting

open Bost.An Bost.An.Gr Bost.An.Ops Bost.An.Kernel Bost.Index.Concat Bost.LocallyCompact

variable {G X Gh D : Type*} [Group G] [MulAction G X] [Monoid Gh] [MeasurableSpace Gh]
  [NormedRing D] [NormedAlgebra ℝ D] [CompleteSpace D] (S : Setting G X Gh D)

omit [CompleteSpace D] in
theorem inp_of_jetBound {q : ℕ} {A E : ℝ} {f : Form X D}
    (hLab : ∀ b b' : ℤ → X, (∀ i ≤ (0:ℤ), b i = b' i) → f b = f b')
    (hf : ∀ b v, FiniteJumps b → MonoTo 0 v → VectorFormJetBounds v q A E (f b)) : Inp f where
  lab := hLab
  cont b hb := (hf b 0 hb (fun _ _ _ _ => le_rfl)).1.of_le (by simp)
  bdd I := ⟨E*(degreeBase A I.card)^I.card,fun b v hb hv => (hf b v hb hv).2.2.2 [] I (by simp)⟩

theorem D_norm_bound (hC : ∀ q, ∃ M : ℝ, 0 ≤ M ∧ ConnJointBound S.C q M)
    {f : Form X D} {A E : ℝ} (hf : ∀ b v, FiniteJumps b → MonoTo 0 v → VectorFormJetBounds v 1 A E (f b))
    (I : Finset ℤ) : ∃ U : ℝ, ∀ b v, FiniteJumps b → MonoTo 0 v → ‖S.D f b v I‖ ≤ U := by
  obtain ⟨M,hM,hC⟩ := hC 0
  let U := (E+(2:ℝ)^0*((2*((2:ℝ)^0*M))*E))*(degreeBase (2*A) I.card)^I.card
  refine ⟨U*(S.W.P 1).variation.real univ,fun b v hb hv => ?_⟩
  have hU : 0 ≤ U := (norm_nonneg (S.covPast f b v I)).trans
    ((S.covPast_jetBound hC hM hb hv (hf b v hb hv)).2.2.2 [] I (by simp))
  rw [S.D_eq_P_covPast]
  have he : S.P (S.covPast f) b v I = (S.W.vint (fun g : Fin 1 → Gh => S.covPast f (S.col b g) v)) I := P_apply S _ _ _ _
  rw [he]
  exact S.W.vint_norm_le hU I (fun g => (S.covPast_jetBound hC hM (jumps_col S hb g) hv
    (hf _ _ (jumps_col S hb g) hv)).2.2.2 [] I (by simp))

variable [Countable X]

theorem Q_P_of_jets (hS : Good S) (hC : ∀ q, ∃ M : ℝ, 0 ≤ M ∧ ConnJointBound S.C q M)
    {f : Form X D} {A E : ℝ} (hLab : ∀ b b' : ℤ → X, (∀ i ≤ (0:ℤ), b i = b' i) → f b = f b')
    (hf : ∀ b v, FiniteJumps b → MonoTo 0 v → VectorFormJetBounds v 1 A E (f b))
    {b : ℤ → X} (hb : FiniteJumps b) {v : ℤ → ℝ} (hv : OpenCuts v) {I : Finset ℤ} (hI : ∀ i ∈ I, i ≤ 0) :
    S.Q (S.P f) b v I = S.Q f b v I := by
  obtain ⟨M₀,hM₀,hC₀⟩ := hC 0
  obtain ⟨M₁,hM₁,hC₁⟩ := hC 1
  exact Q_P S hS (inp_of_jetBound hLab hf) (fun L hL => (hf L 0 hL (fun _ _ _ _ => le_rfl)).1.of_le (by simp))
    (fun K i => ⟨E*(degreeBase A K.card)^K.card,fun L w hL hw => (hf L w hL hw).2.2.2 [i] K (by simp)⟩)
    (S.covPast_inp hC₀ hM₀ hLab hf) (S.Wpart_bdd hC₁ hM₁) hb hv hI

theorem P_Q_of_jets (hS : Good S) (hC : ∀ q, ∃ M : ℝ, 0 ≤ M ∧ ConnJointBound S.C q M)
    {f : Form X D} {A E : ℝ} (hLab : ∀ b b' : ℤ → X, (∀ i ≤ (0:ℤ), b i = b' i) → f b = f b')
    (hf : ∀ b v, FiniteJumps b → MonoTo 0 v → VectorFormJetBounds v 1 A E (f b))
    {K : ℝ} (hK : 1 ≤ K) (hP : ∀ m : ℕ, (S.W.P (m+1)).variation.real univ ≤ K^(m+1))
    {b : ℤ → X} (hb : FiniteJumps b) {v : ℤ → ℝ} (hv : Adm v) {I : Finset ℤ} (hI : ∀ i ∈ I, i ≤ 0) :
    S.P (S.Q f) b v I = S.Q f b v I := by
  obtain ⟨M₀,hM₀,hC₀⟩ := hC 0
  obtain ⟨M₁,hM₁,hC₁⟩ := hC 1
  have he := hf b v hb hv.1
  obtain ⟨u,hu,hu₀,hbd⟩ := S.T_Wpart_summable_bound hC₁ hM₁ he.2.1 he.2.2.1
    (fun L w hL hw => (hf L w hL hw).mono (by norm_num) le_rfl le_rfl) hK hP I
  obtain ⟨U,hU⟩ := S.D_norm_bound hC hf I
  refine P_Q S hS (inp_of_jetBound hLab hf) (S.covPast_inp hC₀ hM₀ hLab hf)
    (S.Wpart_bdd hC₁ hM₁) hb hv hI ⟨max U (∑' m, u m),fun g => ⟨?_,?_⟩⟩ u hu
    (fun m g => hbd m _ _ (jumps_col S hb g) hv.1)
  · exact (hU _ _ (jumps_col S hb g) hv.1).trans (le_max_left _ _)
  · change ‖∑' m, S.T m 9 (Wpart S m) f (S.col b g) v I‖ ≤ _
    have h := hu.of_norm_bounded (f := fun m => ‖S.T m 9 (Wpart S m) f (S.col b g) v I‖) (fun m => by
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact hbd m _ _ (jumps_col S hb g) hv.1)
    exact ((norm_tsum_le_tsum_norm h).trans (h.tsum_le_tsum (fun m => hbd m _ _ (jumps_col S hb g) hv.1) hu)).trans (le_max_right _ _)

end Bost.Index.Setting
