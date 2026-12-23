module

public import Bost.Index.ActualInputJets
public import Bost.Index.SimplexJetBounds
public import Bost.Index.SeriesJetMajorant

@[expose] public section

noncomputable section
open Set Function Filter MeasureTheory
open scoped Classical ContDiff

namespace Bost.Index

open Bost.An Bost.An.Gr Bost.An.Ops Bost.An.Kernel Bost.Index.Concat Bost.LocallyCompact

theorem putCuts_chain {m : ℕ} {v : ℤ → ℝ} {B : ℝ} {t : Fin m → ℝ} (ht : t ∈ orderedTimeSimplex m B) : Chain m v (putCuts v t) := by
  refine ⟨?_,?_⟩
  · intro i hi
    simp [putCuts,show ¬ (0 < i ∧ i ≤ m) by rcases hi with hi|hi <;> omega]
  · intro i hi
    have hr : 0 < (((i+1:ℕ):ℤ)) ∧ (((i+1:ℕ):ℤ)) ≤ m := by omega
    have hridx : (⟨((((i+1:ℕ):ℤ))-1).toNat,by omega⟩ : Fin m) = ⟨i,hi⟩ := by
      apply Fin.ext; change (((i+1:ℕ):ℤ)-1).toNat = i; omega
    by_cases hz : i=0
    · subst i
      rw [Nat.cast_zero,putCuts_zero,putCuts,dite_eq_left hr,hridx]
      linarith [(ht.2 ⟨0,hi⟩).1]
    · have hl : 0 < (i:ℤ) ∧ (i:ℤ) ≤ m := by omega
      have hidx : (⟨((i:ℤ)-1).toNat,by omega⟩ : Fin m) ≤ ⟨i,hi⟩ := by change ((i:ℤ)-1).toNat ≤ i; omega
      rw [putCuts,dite_eq_left hl,putCuts,dite_eq_left hr,hridx]
      exact add_le_add_right (ht.1 hidx) _

theorem putCuts_length_le {m : ℕ} {B : ℝ} (hB : 0 ≤ B) {v : ℤ → ℝ} {t : Fin m → ℝ}
    (ht : t ∈ orderedTimeSimplex m B) : putCuts v t m ≤ v 0+B := by
  rw [putCuts_last]
  apply add_le_add_right
  by_cases hm : 0 < m
  · simpa [lastAbsolute,hm] using (ht.2 (⟨m-1,by omega⟩ : Fin m)).2
  · simpa [lastAbsolute,hm] using hB

namespace Setting
variable {G X Gh D : Type*} [Group G] [MulAction G X] [Monoid Gh] [MeasurableSpace Gh]
  [NormedRing D] [NormedAlgebra ℝ D] [CompleteSpace D] (S : Setting G X Gh D)

theorem transport_clockPast (m : ℕ) (b : ℤ → X) (g : Fin (m+1) → Gh) :
    ClockPast m (S.transport (S.ext b g) m) := by
  intro v w he
  apply z_congr_jumps
  · intro i hi
    apply he
    by_contra h
    have hp : (0:ℤ) < i := lt_of_le_of_lt (by positivity : (0:ℤ) ≤ m) (lt_of_not_ge h)
    apply hi
    simp [Setting.lift,Setting.ext,extLabels,not_le.mpr hp,show ¬ i+1 ≤ 0 by omega,
      min_eq_right (by omega : (m:ℤ) ≤ i),min_eq_right (by omega : (m:ℤ) ≤ i+1)]
  · exact he 0 (by positivity)
  · exact he m le_rfl

theorem transport_clockJet_bound {q : ℕ} {M : ℝ} (hC : ConnJointBound S.C q M) (hM : 0 ≤ M) :
    ∃ Z : ℝ, 0 ≤ Z ∧ ∀ m (b : ℤ → X) (g : Fin (m+1) → Gh) (v : ℤ → ℝ) (L : List ℤ),
      FiniteJumps b → MonoTo m v → v m - v 0 ≤ 9 → L.length ≤ q →
        |clockJet L (S.transport (S.ext b g) m) v| ≤ Z := by
  obtain ⟨Z,hZ,hz⟩ := ConnJointBound.z hC hM
  refine ⟨Z,hZ,fun m b g v L hb hv ht hL => ?_⟩
  have hh : |v m-v 0| ≤ 9 := by
    rw [abs_of_nonneg (sub_nonneg.mpr (hv _ _ (by positivity) le_rfl))]
    exact ht
  rw [(S.transport_clockPast m b g).clamp]
  refine hz (S.lift (S.ext b g)) (fun i => v (min i m)) 0 m L (tame_lift S (jumps_ext S hb g))
    hv.monotone_clamp ?_ hL
  simpa [min_eq_left (show (0:ℤ) ≤ (m:ℤ) by positivity)] using hh

theorem integrand_formJetBound {q : ℕ} {A B U V Z : ℝ}
    (m : ℕ) {a : Form X ℝ} {f : Form X D} {b : ℤ → X} (hb : FiniteJumps b)
    (g : Fin (m+1) → Gh) (v : ℤ → ℝ)
    (ha : FormJetBounds v q A U (a (S.ext b g)))
    (hf : VectorFormJetBounds (v ∘ Reidx.shift m) q B V (f (S.col b g))) (hZ : 0 ≤ Z)
    (hz : ∀ L : List ℤ, L.length ≤ q → |clockJet L (S.transport (S.ext b g) m) v| ≤ Z) :
    VectorFormJetBounds v q (2*max A B) (((2:ℝ)^q)^2*(Z*U*V)) (S.integrand m a f b g) := by
  have ha' := (ha.mono le_rfl (le_max_left A B) le_rfl).smul (S.C.cd_z (tame_lift S (jumps_ext S hb g)) 0 m) hZ hz
  have hf' := (hf.mono le_rfl (le_max_right A B) le_rfl).pull_shift
  exact (VectorFormJetBounds.scalar_mul ha' hf').mono le_rfl le_rfl (le_of_eq (by ring))

theorem simplex_jetBound_fixed {q : ℕ} {A U B : ℝ} (m : ℕ) (hB : 0 ≤ B)
    {F : (ℤ → ℝ) → Gr D} {v : ℤ → ℝ} (I : Finset ℤ) (L : List ℤ) (hL : L.length ≤ q)
    (hg : GCD ∞ F) (hA : 1 ≤ A) (hU : 0 ≤ U)
    (hF : ∀ w, Chain m v w → w m ≤ v 0+B → VectorFormJetBounds w q A U F) :
    ‖clockJet L (fun w => simplex (w 0+B) m F w I) v‖ ≤
      (m+1:ℝ)^q * U * (degreeBase A (I.card+m))^(I.card+m) * B^m/m.factorial := by
  have he : (fun w => simplex (w 0+B) m F w I) =
      fun w => (-1:ℤ)^(m*I.card) • ∫ t in orderedTimeSimplex m B, F (putCuts w t) (I ∪ future m) := by
    funext w
    simp only [simplex,Gr.mk_apply]
    rw [simplexRaw_integral _ _ (by linarith) m F (hg.of_le (by simp)),add_sub_cancel_left]
  rw [he,clockJet_sign_vector L _ (cd_integral_putCuts (hg _) B) v]
  let J := I ∪ future m
  have hj : J.card ≤ I.card+m := (Finset.card_union_le _ _).trans_eq (by rw [future_card])
  let M := U * (degreeBase A (I.card+m))^(I.card+m)
  have hM : 0 ≤ M := by unfold M degreeBase; positivity
  refine (clockJet_integral_putCuts_bound (hg J) B L v hM (fun t ht K hK => ?_)).trans ?_
  · exact ((hF (putCuts v t) (putCuts_chain ht) (putCuts_length_le hB ht)).2.2.2 K J (hK.trans hL)).trans
      (mul_le_mul_of_nonneg_left (degreeBase_pow_mono hA hj) hU)
  · have hm : 1 ≤ (m+1:ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) m]
    calc
      _ ≤ (m+1:ℝ)^q*M*(B^m/m.factorial) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hm hL) hM)
          (orderedTimeSimplex_volume_le m hB) measureReal_nonneg (by positivity)
      _ = _ := by unfold M; ring
end Setting
end Bost.Index
