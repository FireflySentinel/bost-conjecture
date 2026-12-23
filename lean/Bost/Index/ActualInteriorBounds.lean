module

public import Bost.Index.ActualCompositionBounds

@[expose] public section

noncomputable section
open Set Function Filter MeasureTheory
open scoped Classical ContDiff

namespace Bost.Index.Setting

open Bost.An Bost.An.Gr Bost.An.Ops Bost.An.Kernel Bost.Index.Concat Bost.LocallyCompact

variable {G X Gh D : Type*} [Group G] [MulAction G X] [Monoid Gh] [MeasurableSpace Gh]
  [NormedRing D] [NormedAlgebra ℝ D] [CompleteSpace D] (S : Setting G X Gh D)

theorem ConnJointBound.lower_order {q r : ℕ} {M : ℝ} (hM : ConnJointBound S.C q M) (hr : r ≤ q) : ConnJointBound S.C r M :=
  fun b v s l hb hv hL => hM b v s l hb hv (hL.trans hr)

theorem extLift_jumps_le (m : ℕ) (b : ℤ → X) (g : Fin (m+1) → Gh) (i : ℤ)
    (hi : S.lift (S.ext b g) i ≠ S.lift (S.ext b g) (i+1)) : i ≤ m := by
  by_contra h
  have hp : (0:ℤ) < i := lt_of_le_of_lt (by positivity : (0:ℤ) ≤ m) (lt_of_not_ge h)
  exact hi (by simp [Setting.lift,Setting.ext,extLabels,not_le.mpr hp,show ¬ i+1 ≤ 0 by omega,
    min_eq_right (by omega : (m:ℤ) ≤ i),min_eq_right (by omega : (m:ℤ) ≤ i+1)])

theorem interior_Wpart_bound {M U : ℝ} (hC : ConnJointBound S.C 2 M) (hM : 0 ≤ M) (hU : 1 ≤ U)
    (hcut : ∀ v i n (L : List ℤ), L.length ≤ 1 → |clockJet L (fun w => Kernel.cut (len w i n)) v| ≤ U ∧
      |clockJet L (fun w => deriv Kernel.cut (len w i n)) v| ≤ U)
    (m : ℕ) {b : ℤ → X} (hb : FiniteJumps b) (g : Fin (m+1) → Gh) {v : ℤ → ℝ} (hv : MonoTo m v) (ht : v m-v 0 ≤ 9) :
    FormJetBounds v 0 (2*kernelJetScale 1 M) ((1+9*M)*(2*U*kernelJetCost 1 m))
      (S.interior m (Wpart S m) (S.ext b g)) := by
  let B := kernelJetScale 1 M
  let N := 2*U*kernelJetCost 1 m
  let c := S.ext b g
  let a := S.lift c
  have hB : 1 ≤ B := kernelJetScale_one 1 M
  have ha : Tame a := tame_lift S (jumps_ext S hb g)
  have hW : FormJetBounds v 1 B N (Wpart S m c) := by
    simpa only [pow_one,N,B,c] using S.Wpart_formJetBound hC hM hU hcut m (jumps_ext S hb g) hv
  have hy : FormJetBounds v 0 B (9*M) (S.C.y a 0 m) := by
    refine FormJetBounds.of_bound (Kernel.cd_y S.C ha _ _) hB (by positivity) fun L I hL => ?_
    have he : L = [] := List.length_eq_zero_iff.mp (by omega)
    subst L
    let w := fun i : ℤ => v (min i m)
    have hs : S.C.y a 0 m v = S.C.y a 0 m w :=
      y_time_past S.C (S.extLift_jumps_le m b g) ha (fun i hi => by simp [w,min_eq_left hi]) (by positivity) le_rfl
    change |S.C.y a 0 m v I| ≤ _
    rw [hs]
    have hlength : |w m-w 0| ≤ 9 := by
      rw [abs_of_nonneg (sub_nonneg.mpr (hv.monotone_clamp (by positivity : (0:ℤ) ≤ m)))]
      simpa [w] using ht
    have hh := ConnJointBound.y (C := S.C) (q := 0) (ConnJointBound.lower_order S hC (by norm_num)) hM
      a w 0 m I [] ha hv.monotone_clamp hlength (by simp)
    simpa only [clockJet,pow_zero,one_mul] using hh
  refine ((hW.d.sub (hy.mul (hW.mono (by norm_num) le_rfl le_rfl))).sign _).mono le_rfl le_rfl ?_
  simp only [pow_zero,one_mul]
  unfold N
  ring_nf
  exact le_rfl

theorem T_interior_Wpart_summable {M A E K : ℝ} (hC : ConnJointBound S.C 2 M) (hM : 0 ≤ M)
    {f : Form X D} (hA : 1 ≤ A) (hE : 0 ≤ E)
    (hf : ∀ b v, FiniteJumps b → MonoTo 0 v → VectorFormJetBounds v 0 A E (f b))
    (hK : 1 ≤ K) (hP : ∀ m : ℕ, (S.W.P (m+1)).variation.real univ ≤ K^(m+1))
    {b : ℤ → X} (hb : FiniteJumps b) {v : ℤ → ℝ} (hv : MonoTo 0 v) (I : Finset ℤ) :
    Summable fun m => S.T m 9 (S.interior m (Wpart S m)) f b v I := by
  obtain ⟨U,hU,hcut⟩ := cut_clockJet_bound 1
  obtain ⟨Z,hZ,hz⟩ := S.transport_clockJet_bound hC hM
  let B := 2*max (2*kernelJetScale 1 M) A
  have hB : 1 ≤ B := by unfold B; linarith [hA.trans (le_max_right (2*kernelJetScale 1 M) A)]
  let L := Z*((1+9*M)*(4*U))*E*K
  have hL : 0 ≤ L := by unfold L; positivity
  refine ((summable_timeJetMajorant hB (by norm_num : (0:ℝ) ≤ 9) (by positivity : 0 ≤ 8*K) I.card 1).mul_left L).of_norm_bounded fun m => ?_
  have hh := S.norm_T_of_formJetBound m (a := S.interior m (Wpart S m))
    (show 1 ≤ 2*kernelJetScale 1 M by linarith [kernelJetScale_one 1 M])
    (E := (1+9*M)*(2*U*kernelJetCost 1 m)) (by unfold kernelJetCost; positivity) hE hZ
    (fun c g w hc hw ht => S.interior_Wpart_bound hC hM hU hcut m hc g hw ht) hf
    (fun c g w hc hw ht => hz m c g w [] hc hw ht (by simp)) hb hv I
  exact hh.trans ((mul_le_mul_of_nonneg_left (hP m) (by unfold timeJetMajorant degreeBase kernelJetCost; positivity)).trans_eq (by
    dsimp only [B, L, timeJetMajorant, kernelJetCost]
    rw [mul_pow,pow_succ K]
    simp only [one_pow,pow_zero,pow_one,one_mul,mul_one]
    ring))

end Bost.Index.Setting
