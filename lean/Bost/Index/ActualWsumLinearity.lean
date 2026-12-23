module

public import Bost.Index.ActualCompositionBounds
public import Bost.Index.ActualSeriesDerivatives

@[expose] public section

noncomputable section
open Set Function Filter MeasureTheory
open scoped Classical ContDiff

namespace Bost.Index.Setting

open Bost.An Bost.An.Gr Bost.An.Ops Bost.An.Kernel Bost.Index.Concat Bost.LocallyCompact

variable {G X Gh D : Type*} [Group G] [MulAction G X] [Monoid Gh] [MeasurableSpace Gh]
  [NormedRing D] [NormedAlgebra ℝ D] [CompleteSpace D] (S : Setting G X Gh D) [Countable X]

theorem Wsum_Q_add (hS : Good S) (hCp : S.C.FinitePatterns)
    (hC : ∀ q, ∃ M : ℝ, 0 ≤ M ∧ ConnJointBound S.C q M)
    {f : Form X D} (hF : S.FormSmooth f) (hInp : Inp f) {A E : ℝ} (hA : 1 ≤ A) (hE : 0 ≤ E)
    (hf : ∀ b v, FiniteJumps b → MonoTo 0 v → VectorFormJetBounds v 1 A E (f b))
    {K : ℝ} (hK : 1 ≤ K) (hP : ∀ m : ℕ, (S.W.P (m+1)).variation.real univ ≤ K^(m+1))
    {b : ℤ → X} (hb : FiniteJumps b) {v : ℤ → ℝ} (hv : OpenCuts v) (hgap : v 0+9 ≤ v 1)
    {I : Finset ℤ} (hI : ∀ i ∈ I, i ≤ 0) :
    Wsum S (S.Q f) b v I = Wsum S (S.D f) b v I + Wsum S (Wsum S f) b v I := by
  obtain ⟨M₀,hM₀,hC₀⟩ := hC 0
  obtain ⟨M₁,hM₁,hC₁⟩ := hC 1
  have hv₀ := (adm_of_openCuts hv).1
  have hf₀ L w hL hw := (hf L w hL hw).mono (q' := 0) (by norm_num) le_rfl le_rfl
  have hDj (L : ℤ → X) (w : ℤ → ℝ) (hL : FiniteJumps L) (hw : MonoTo 0 w) :=
    S.D_formJetBound hS hCp hF hC₀ hM₀ hA hE hf hL hw
  have hDsm : S.FormSmooth (S.D f) := FormSmooth.d S hS hCp hF
  let T m := S.T m 9 (Wpart S m) f
  let F : ℕ → Form X D := Nat.rec (S.D f) (fun m _ => T m)
  have hTsm (m : ℕ) : S.FormSmooth (T m) := FormSmooth.T S hS hCp (S.Wpart_smooth hCp m) hF m 9
  have hFsm (m : ℕ) : S.FormSmooth (F m) := by cases m with | zero => exact hDsm | succ m => exact hTsm m
  choose u hu hu₀ hBd using fun J => S.T_Wpart_summable_bound hC₁ hM₁ hA hE hf₀ hK hP J
  have hBD (J : Finset ℤ) := S.D_norm_bound hC hf J
  have hDmaj (J : Finset ℤ) : ∃ V, 0 ≤ V ∧ ∀ b w, FiniteJumps b → MonoTo 0 w → ‖S.D f b w J‖ ≤ V := by
    obtain ⟨V,hV⟩ := hBD J
    exact ⟨max 0 V,le_max_left _ _,fun b w hb hw => (hV b w hb hw).trans (le_max_right _ _)⟩
  have hFmaj (J : Finset ℤ) : ∃ U : ℕ → ℝ, Summable U ∧ (∀ i, 0 ≤ U i) ∧
      ∀ i b w, FiniteJumps b → MonoTo 0 w → ‖F i b w J‖ ≤ U i := by
    obtain ⟨V,hV,hDv⟩ := hDmaj J
    refine ⟨Nat.rec V (fun m _ => u J m),(series_cons_hasSum V (hu J).hasSum).summable,
      fun i => by cases i with | zero => exact hV | succ m => exact hu₀ J m,?_⟩
    intro i b w hb hw
    cases i with | zero => exact hDv b w hb hw | succ m => exact hBd J m b w hb hw
  have hTsum (L : ℤ → X) (w : ℤ → ℝ) (hL : FiniteJumps L) (hw : MonoTo 0 w) (J : Finset ℤ) :
      HasSum (fun m => T m L w J) (Wsum S f L w J) := ((hu J).of_norm_bounded (fun m => hBd J m L w hL hw)).hasSum
  have hFsum (L : ℤ → X) (w : ℤ → ℝ) (hL : FiniteJumps L) (hw : MonoTo 0 w) (J : Finset ℤ) :
      HasSum (fun m => F m L w J) (S.Q f L w J) := by
    convert series_cons_hasSum (S.D f L w J) (hTsum L w hL hw J) using 1
    · funext m
      cases m <;> rfl
    · rfl
  have hTswap (m : ℕ) : HasSum (fun j => S.T m 9 (Wpart S m) (T j) b v I) (S.T m 9 (Wpart S m) (Wsum S f) b v I) := by
    choose U hU hU₀ hUb using fun J => S.Wpart_comp_input_majorants hC₁ hM₁ (fun J => ⟨u J,hu J,hu₀ J,hBd J⟩) hb hv₀ m J
    refine T_hasSum_input S hS m (by norm_num) (Wpart S m) (fun L hL => (S.Wpart_gcd m hL).of_le (by simp))
      T (Wsum S f) (fun j L hL => (FormSmooth.gcd S (hTsm j) hL).of_le (by simp)) hb v U hU hU₀
      (fun j g w J hw ht => hUb J j g w hw ht) (fun g w J hw _ =>
      hTsum _ _ (jumps_col S hb g) (by simpa using (Chain.monoTo hw hv₀).comp_shift m) J) I
  have hFswap (m : ℕ) : HasSum (fun j => S.T m 9 (Wpart S m) (F j) b v I) (S.T m 9 (Wpart S m) (S.Q f) b v I) := by
    choose U hU hU₀ hUb using fun J => S.Wpart_comp_input_majorants hC₁ hM₁ hFmaj hb hv₀ m J
    refine T_hasSum_input S hS m (by norm_num) (Wpart S m) (fun L hL => (S.Wpart_gcd m hL).of_le (by simp))
      F (S.Q f) (fun j L hL => (FormSmooth.gcd S (hFsm j) hL).of_le (by simp)) hb v U hU hU₀
      (fun j g w J hw ht => hUb J j g w hw ht) (fun g w J hw _ =>
      hFsum _ _ (jumps_col S hb g) (by simpa using (Chain.monoTo hw hv₀).comp_shift m) J) I
  have he (m : ℕ) : S.T m 9 (Wpart S m) (S.Q f) b v I =
      S.T m 9 (Wpart S m) (S.D f) b v I + S.T m 9 (Wpart S m) (Wsum S f) b v I := by
    refine (hFswap m).unique ?_
    convert series_cons_hasSum (S.T m 9 (Wpart S m) (S.D f) b v I) (hTswap m) using 1
    funext j
    cases j <;> rfl
  have hpair := S.Wpart_pair_summable hS hC₁ hM₁ hInp hA hE hf₀ hK hP hb hv hgap hI
  have hW := (hpair.hasSum.prod_fiberwise hTswap).summable
  obtain ⟨U,hU,_,hUb⟩ := S.T_Wpart_summable_bound hC₁ hM₁ (hDj b v hb hv₀).2.1 (hDj b v hb hv₀).2.2.1 hDj hK hP I
  have hD := hU.of_norm_bounded (fun m => hUb m b v hb hv₀)
  change (∑' m, S.T m 9 (Wpart S m) (S.Q f) b v I) = _
  simp_rw [he]
  exact hD.tsum_add hW

end Bost.Index.Setting
