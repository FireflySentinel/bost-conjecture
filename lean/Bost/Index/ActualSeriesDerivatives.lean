module

public import Bost.Index.ActualIntegratedJets

@[expose] public section

noncomputable section
open Set Function Filter MeasureTheory Metric Topology
open scoped Classical ContDiff

namespace Bost.Index.Setting

open Bost.An Bost.An.Gr Bost.An.Ops Bost.An.Kernel Bost.Index.Concat Bost.LocallyCompact

variable {G X Gh D : Type*} [Group G] [MulAction G X] [Monoid Gh] [MeasurableSpace Gh]
  [NormedRing D] [NormedAlgebra ℝ D] [CompleteSpace D] (S : Setting G X Gh D) [Countable X]

theorem D_series_hasSum (hS : Good S) {M : ℝ} (hC : ConnJointBound S.C 0 M) (hM : 0 ≤ M)
    {ι : Type*} [Countable ι] (F : ι → Form X D) (Fsum : Form X D)
    (hSmooth : ∀ m L, FiniteJumps L → GCD 2 (F m L))
    (hMajorant : ∀ I : Finset ℤ, ∃ u : ι → ℝ, Summable u ∧
      ∀ m L w (J : List ℤ), FiniteJumps L → MonoTo 0 w → J.length ≤ 1 →
      ‖clockJet J (fun w => F m L w I) w‖ ≤ u m)
    (hSum : ∀ L w, FiniteJumps L → MonoTo 0 w → ∀ J, HasSum (fun m => F m L w J) (Fsum L w J))
    {b : ℤ → X} (hb : FiniteJumps b) {v : ℤ → ℝ} (hv : OpenCuts v) (I : Finset ℤ) :
    HasSum (fun m => S.D (F m) b v I) (S.D Fsum b v I) := by
  choose u hu hBd using hMajorant
  have hω (L : ℤ → X) (hL : FiniteJumps L) (J : Finset ℤ) :
      ‖S.C.liftForm D (S.lift (trunc 0 L)) 0 v J‖ ≤ 2*M*‖(1:D)‖ := by
    let c := S.lift (trunc 0 L)
    have hc := tame_lift S (jumps_trunc hL 0)
    simp only [Conn.liftForm,mapHom_apply,norm_algebraMap,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (show |S.C.form c 0 v J| ≤ 2*M from by
      simpa only [clockJet,pow_zero,one_mul] using ConnJointBound.form (q := 0) hC hM c v 0 J [] hc hv.strict.monotone (by simp)) (norm_nonneg _)
  let V J m := (∑ j ∈ J, u (J.erase j) m) + (∑ H ∈ J.powerset, (2*M*‖(1:D)‖)*u (J \ H) m)
  have hV (J : Finset ℤ) : Summable (V J) :=
    ((hasSum_sum (s := J) fun j _ => (hu (J.erase j)).hasSum).summable).add
      ((hasSum_sum (s := J.powerset) fun H _ => ((hu (J \ H)).mul_left (2*M*‖(1:D)‖)).hasSum).summable)
  refine D_hasSum_of_bounds S hS F Fsum hSmooth hb v
    (fun g J => hSum _ _ (jumps_col S hb g) (adm_of_openCuts hv).1 J) ?_ V hV ?_ I
  · intro g J i
    obtain ⟨ε,hε,hball⟩ := Metric.eventually_nhds_iff_ball.1 (hv.perturb i)
    refine ⟨ε,hε,u J,hu J,fun m t ht => ?_,fun t ht => hSum _ _ (jumps_col S hb g) (adm_of_openCuts (hball t ht)).1 J⟩
    exact hBd J m _ _ [i] (jumps_col S hb g) (adm_of_openCuts (hball t ht)).1 (by simp)
  · intro m g J
    have hL := jumps_col S hb g
    have hm := (adm_of_openCuts hv).1
    rw [cov,Gr.add_apply]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [d_apply]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
      rw [norm_zsmul_neg_one_pow]
      exact hBd (J.erase j) m _ _ [j] hL hm (by simp)
    · refine (norm_mul_apply_le _ _ J).trans (Finset.sum_le_sum fun H hH => ?_)
      exact mul_le_mul (hω _ hL H) (hBd (J \ H) m _ _ [] hL hm (by simp)) (norm_nonneg _) (by positivity)

theorem D_Wsum_hasSum (hS : Good S) (hCp : S.C.FinitePatterns)
    (hC : ∀ q, ∃ M : ℝ, 0 ≤ M ∧ ConnJointBound S.C q M)
    {f : Form X D} (hF : S.FormSmooth f) {A E : ℝ} (hA : 1 ≤ A) (hE : 0 ≤ E)
    (hf : ∀ b v, FiniteJumps b → MonoTo 0 v → VectorFormJetBounds v 1 A E (f b))
    {K : ℝ} (hK : 1 ≤ K) (hP : ∀ m : ℕ, (S.W.P (m+1)).variation.real univ ≤ K^(m+1))
    {b : ℤ → X} (hb : FiniteJumps b) {v : ℤ → ℝ} (hv : OpenCuts v) (I : Finset ℤ) :
    HasSum (fun m => S.D (S.T m 9 (Wpart S m) f) b v I) (S.D (Wsum S f) b v I) := by
  obtain ⟨M₀,hM₀,hC₀⟩ := hC 0
  obtain ⟨M,hM,hC⟩ := hC 2
  choose u hu hu₀ hBd using fun I => S.T_Wpart_summable_jets hS hCp hF hC hM hA hE hf hK hP I
  exact S.D_series_hasSum hS hC₀ hM₀ (fun m => S.T m 9 (Wpart S m) f) (Wsum S f)
    (fun m L hL => (FormSmooth.gcd S (FormSmooth.T S hS hCp (S.Wpart_smooth hCp m) hF m 9) hL).of_le (by norm_num))
    (fun I => ⟨u I,hu I,hBd I⟩)
    (fun L w hL hw J => ((hu J).of_norm_bounded (fun m => hBd J m L w [] hL hw (by simp))).hasSum) hb hv I

theorem series_cons_hasSum {V : Type*} [NormedAddCommGroup V]
    (a : V) {f : ℕ → V} {b : V} (h : HasSum f b) : HasSum (Nat.rec a (fun n _ => f n)) (a+b) := by
  apply (hasSum_nat_add_iff' 1).mp
  rw [Finset.sum_range_one]
  change HasSum f ((a+b)-a)
  simpa only [add_sub_cancel_left] using h

theorem D_Q_add (hS : Good S) (hCp : S.C.FinitePatterns)
    (hC : ∀ q, ∃ M : ℝ, 0 ≤ M ∧ ConnJointBound S.C q M)
    {f : Form X D} (hF : S.FormSmooth f) {A E : ℝ} (hA : 1 ≤ A) (hE : 0 ≤ E)
    (hf : ∀ b v, FiniteJumps b → MonoTo 0 v → VectorFormJetBounds v 2 A E (f b))
    {K : ℝ} (hK : 1 ≤ K) (hP : ∀ m : ℕ, (S.W.P (m+1)).variation.real univ ≤ K^(m+1))
    {b : ℤ → X} (hb : FiniteJumps b) {v : ℤ → ℝ} (hv : OpenCuts v) (I : Finset ℤ) :
    S.D (S.Q f) b v I = S.D (S.D f) b v I + S.D (Wsum S f) b v I := by
  obtain ⟨M₀,hM₀,hC₀⟩ := hC 0
  obtain ⟨M₁,hM₁,hC₁⟩ := hC 1
  obtain ⟨M₂,hM₂,hC₂⟩ := hC 2
  have hf₁ L w hL hw := (hf L w hL hw).mono (q' := 1) (by norm_num) le_rfl le_rfl
  choose u hu hu₀ hBd using fun I => S.T_Wpart_summable_jets hS hCp hF hC₂ hM₂ hA hE hf₁ hK hP I
  let F : ℕ → Form X D := Nat.rec (S.D f) (fun m _ => S.T m 9 (Wpart S m) f)
  have hd (L : ℤ → X) (w : ℤ → ℝ) (hL : FiniteJumps L) (hw : MonoTo 0 w) :=
    S.D_formJetBound hS hCp hF hC₁ hM₁ hA hE hf hL hw
  have hSmooth (m : ℕ) : S.FormSmooth (F m) := by
    cases m with
    | zero => exact FormSmooth.d S hS hCp hF
    | succ m => exact FormSmooth.T S hS hCp (S.Wpart_smooth hCp m) hF m 9
  have hMaj (J : Finset ℤ) : ∃ a : ℕ → ℝ, Summable a ∧
      ∀ m L w (G : List ℤ), FiniteJumps L → MonoTo 0 w → G.length ≤ 1 →
        ‖clockJet G (fun w => F m L w J) w‖ ≤ a m := by
    let V := (E+(2:ℝ)^1*((2*((2:ℝ)^1*M₁))*E))*(S.W.P 1).variation.real univ*(degreeBase (2*A) J.card)^J.card
    refine ⟨Nat.rec V (fun m _ => u J m),(series_cons_hasSum V (hu J).hasSum).summable,?_⟩
    intro m L w l hL hw hl
    cases m with
    | zero => exact (hd L w hL hw).2.2.2 l J hl
    | succ m => exact hBd J m L w l hL hw hl
  have hSum (L : ℤ → X) (w : ℤ → ℝ) (hL : FiniteJumps L) (hw : MonoTo 0 w) (J : Finset ℤ) :
      HasSum (fun m => F m L w J) (S.Q f L w J) := by
    convert series_cons_hasSum (S.D f L w J) ((hu J).of_norm_bounded
      (fun m => hBd J m L w [] hL hw (by simp))).hasSum using 1
    · funext m
      cases m <;> rfl
    · rfl
  have hl := S.D_series_hasSum hS hC₀ hM₀ F (S.Q f)
    (fun m L hL => (FormSmooth.gcd S (hSmooth m) hL).of_le (by norm_num)) hMaj hSum hb hv I
  have hr := series_cons_hasSum (S.D (S.D f) b v I) (S.D_Wsum_hasSum hS hCp hC hF hA hE hf₁ hK hP hb hv I)
  have he : (fun m => S.D (F m) b v I) = Nat.rec (S.D (S.D f) b v I)
      (fun m _ => S.D (S.T m 9 (Wpart S m) f) b v I) := by
    funext m
    cases m <;> rfl
  rw [he] at hl
  exact hl.unique hr

end Bost.Index.Setting
