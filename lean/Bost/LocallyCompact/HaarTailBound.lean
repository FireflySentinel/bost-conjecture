module

public import Bost.An.Remainder.Tail
public import Bost.An.Scalar.Kernel

@[expose] public section

noncomputable section

namespace Bost.An.Scalar.Frame

open Ops Gr Kernel

variable {H : Type*} [Group H] {F : Frame H} {l : ℤ} {m : ℕ}

theorem atMost_tailTerm (P : TailTerm) (C : Conn H) (b : ℤ → H) (v : ℤ → ℝ)
    (hb : Tame b) (m : ℕ) (l : ℤ) : AtMost (m+4) (P.form C b v m l) := by
  cases P with
  | r => exact (AtMost.of_deg (degree_R C hb v m l)).mono (by omega)
  | kr =>
    rw [TailTerm.form]
    apply AtMost.sum
    intro i hi
    have hj := Finset.mem_range.mp hi
    exact (AtMost.smul _ ((AtMost.smul _ (AtMost.of_deg (degree_K C hb v i l))).mul
      (AtMost.of_deg (degree_R C hb v (m-i) (l+i))))).mono (by omega)
  | cross =>
    rw [TailTerm.form]
    refine AtMost.sub (AtMost.sum fun i hi => ?_) ?_
    · have hj := Finset.mem_range.mp hi
      refine AtMost.sub ?_ ?_
      · exact (AtMost.smul _ (AtMost.smul _ ((AtMost.of_deg (degree_K C hb v i l)).mul
          (AtMost.of_deg (degree_W C hb v (m-i) (l+i)))))).mono (by omega)
      · exact (AtMost.smul _ (AtMost.smul _ ((AtMost.of_deg (degree_W C hb v i l)).mul
          (AtMost.of_deg (degree_K C hb v (m-i) (l+i)))))).mono (by omega)
    · exact (AtMost.smul _ ((AtMost.of_deg (degree_dcut v l m)).mul
        (AtMost.of_deg (degree_K C hb v m l)))).mono (by omega)

private theorem cost_tailTerm {D : ℝ} (hD : 0 ≤ D) (m : ℕ) :
    (4*(m+1:ℝ)+1)*(64:ℝ)^(m+2)*D^3 ≤ (32768:ℝ)^(m+1)*D^3 := by
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have hm : 4*(m+1:ℝ)+1 ≤ 5*2^m := by
    have := card_exp m
    linarith [show (1:ℝ) ≤ 2^m by exact one_le_pow₀ (by norm_num)]
  calc
    _ ≤ (5*2^m)*64^(m+2) := mul_le_mul_of_nonneg_right hm (by positivity)
    _ = 20480*(128:ℝ)^m := by
      rw [pow_add,show (128:ℝ) = 2*64 by norm_num,mul_pow]
      ring
    _ ≤ (32768:ℝ)^(m+1) := by
      have hm : (128:ℝ)^m ≤ 32768^m := pow_le_pow_left₀ (by norm_num) (by norm_num) _
      rw [pow_succ']
      refine (mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℝ) ≤ 20480)).trans ?_
      exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

theorem bound_tailTerm (P : TailTerm) (hF : F.Auxiliary) (h : F.Within l m) :
    F.Bound 64 (32768^(m+1)*F.loss^3) (P.form F.C F.b F.v m l) := by
  let D := F.loss
  let B : ℝ := 64^(m+2)*D^3
  have hD : 0 ≤ D := F.loss_nn
  have hD₁ : 1 ≤ D := F.loss_ge
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hgeom (i : ℕ) (hi : i ≤ m) : (64:ℝ)^(i+1)*64^(m-i+1) = 64^(m+2) := by
    rw [← pow_add,show i+1+(m-i+1) = m+2 by omega]
  have hgeomD (i : ℕ) (hi : i ≤ m) : (64^(i+1)*D)*(64^(m-i+1)*D^2) = B := by
    unfold B
    rw [← hgeom i hi]
    ring
  have hK (l' : ℤ) (i : ℕ) (h' : F.Within l' i) :
      F.Bound 32 (64^(i+1)*D) (K F.C F.b F.v i l') :=
    (jet_K hF h').bound.mono (by norm_num)
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (by norm_num) _) hD)
  have hW (l' : ℤ) (i : ℕ) (h' : F.Within l' i) :
      F.Bound 32 (64^(i+1)*D^2) (W F.C F.b F.v i l') := by
    apply (jet_W hF h').bound.mono (by norm_num)
    have hp : (16:ℝ)^i ≤ 64^(i+1) :=
      (pow_le_pow_left₀ (by norm_num) (by norm_num) _).trans (pow_le_pow_right₀ (by norm_num) (by omega))
    exact mul_le_mul hp (le_self_pow₀ hD₁ (by norm_num)) hD (by positivity)
  have hW' (l' : ℤ) (i : ℕ) (h' : F.Within l' i) :
      F.Bound 32 (64^(i+1)*D) (W F.C F.b F.v i l') := by
    apply (jet_W hF h').bound.mono (by norm_num)
    exact mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (by norm_num) (by norm_num) _).trans
      (pow_le_pow_right₀ (by norm_num) (by omega))) hD
  have hK' (l' : ℤ) (i : ℕ) (h' : F.Within l' i) :
      F.Bound 32 (64^(i+1)*D^2) (K F.C F.b F.v i l') :=
    (hK l' i h').cost (mul_le_mul_of_nonneg_left (le_self_pow₀ hD₁ (by norm_num)) (by positivity))
  have hr (l' : ℤ) (i : ℕ) (h' : F.Within l' i) :
      F.Bound 32 (64^(i+1)*D^2) (Kernel.R F.C F.b F.v i l') := (jet_R hF h').bound
  have hsum (f : ℕ → Gr ℝ) (hf : ∀ i ≤ m, F.Bound 64 (4*B) (f i)) :
      F.Bound 64 ((m+1:ℝ)*(4*B)) (∑ i ∈ Finset.range (m+1), f i) := by
    have hSum := Bound.sum (I := Finset.range (m+1)) (a := f) (d := fun _ => 4*B)
      (by norm_num : (1:ℝ) ≤ 64) (fun i hi => hf i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))
    simpa only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_succ] using hSum
  have hCost : ((m+1:ℝ)*(4*B))+B ≤ 32768^(m+1)*D^3 := by
    calc
      _ = (4*(m+1:ℝ)+1) * 64^(m+2)*D^3 := by dsimp only [B]; ring
      _ ≤ _ := cost_tailTerm hD m
  cases P with
  | r =>
    exact (bound_R hF h).cost (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (by positivity))
  | kr =>
    rw [TailTerm.form]
    refine (hsum _ (fun i hi => ?_)).cost ((le_add_of_nonneg_right hB).trans hCost)
    have h₁ := (hK l i (h.sub le_rfl (by omega))).smul (abs_cut (len F.v l i))
    rw [one_mul] at h₁
    have h₂ := hr (l+i) (m-i) (h.sub (by omega) (by omega))
    have ht := (h₁.mul h₂).sign ((m-i)*2)
    rw [hgeomD i hi] at ht
    exact (ht.raise (by norm_num)).cost (by linarith)
  | cross =>
    rw [TailTerm.form]
    have hd := (((jet_dcut hF l m).bound.raise (by norm_num : (16:ℝ) ≤ 32)).mul
      (hK' l m h)).sign (m+2)
    have hd' : D*(64^(m+1)*D^2) ≤ B := by
      calc
        _ = 64^(m+1)*D^3 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)
    refine ((hsum _ (fun i hi => ?_)).sub ((hd.raise (by norm_num)).cost hd')).cost hCost
    have h₁ := (hK l i (h.sub le_rfl (by omega))).mul (hW (l+i) (m-i) (h.sub (by omega) (by omega)))
    have h₂ := (hW' l i (h.sub le_rfl (by omega))).mul (hK' (l+i) (m-i) (h.sub (by omega) (by omega)))
    have ht : |TailTerm.gap F.v l i (m-i)| ≤ 2 := abs_cut₂ _ _ _
    rw [hgeomD i hi] at h₁ h₂
    exact ((((h₁.smul ht).sign ((m-i)*2)).sub ((h₂.smul ht).sign ((m-i)*1))).raise
      (by norm_num)).cost (by linarith)

end Bost.An.Scalar.Frame
