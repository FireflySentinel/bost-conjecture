module

public import Bost.An.Scalar.Product

@[expose] public section

noncomputable section
namespace Bost.An.Scalar
open Gr
variable {H : Type*} [Group H]

structure Frame (H : Type*) [Group H] where
  C : Conn H
  b : ℤ → H
  v : ℤ → ℝ
  tame : Tame b
  mono : Monotone v
  degreeWeight : ℕ → ℝ
  cutWeight : Finset ℤ → ℝ
  B : ℝ
  P : ℝ
  E : ℝ
  start : ℝ
  degree_nonneg : ∀ k, 0 ≤ degreeWeight k
  degree_mono : Monotone degreeWeight
  degree_one : 1 ≤ degreeWeight 1
  cut_one : ∀ I, 1 ≤ cutWeight I
  cut_empty : cutWeight ∅ = 1
  cut_mul : ∀ {I J}, J ⊆ I → cutWeight J * cutWeight (I \ J) ≤ cutWeight I
  hB : 0 ≤ B
  hP : 1 ≤ P
  hE : 1 ≤ E
  short : ∀ k : ℕ, 1 ≤ k →
    (9 * B / Real.sqrt k)^k ≤ E * (degreeWeight k)^k
  pulse : ∀ k : ℕ, 1 ≤ k →
    (B * Real.sqrt k)^k ≤ (degreeWeight (2*k))^(2*k)
  beta : ∀ s i, |C.beta v b s i| ≤ B
  curv : ∀ (ss : List ℝ) (I : Finset ℤ), (∀ s ∈ ss, s ∈ Set.Icc start (start+9)) →
    I.card = 2*ss.length →
    |(ss.map fun s => twoForm (C.M v b s)).prod I| ≤ (degreeWeight I.card)^I.card * cutWeight I

namespace Frame
variable (F : Frame H)

def w (c : ℝ) (I : Finset ℤ) := (c * F.degreeWeight I.card)^I.card * F.cutWeight I

theorem Ppos : 0 < F.P := zero_lt_one.trans_le F.hP
theorem Epos : 0 < F.E := zero_lt_one.trans_le F.hE

theorem w_scale (c : ℝ) (I : Finset ℤ) : F.w c I = c^I.card * F.w 1 I := by
  simp only [w,one_mul,mul_assoc,mul_pow]

theorem w_two (c : ℝ) (I : Finset ℤ) : F.w (2*c) I = 2^I.card * F.w c I := by
  rw [F.w_scale (2*c),mul_pow,mul_assoc,← F.w_scale]

theorem w_one (I : Finset ℤ) : 1 ≤ F.w 1 I := by
  unfold w
  rw [one_mul]
  apply one_le_mul_of_one_le_of_one_le _ (F.cut_one I)
  by_cases h : I.card = 0
  · simp [h]
  exact one_le_pow₀ (F.degree_one.trans (F.degree_mono (Nat.one_le_iff_ne_zero.mpr h)))

theorem w_mono {c d : ℝ} (hc : 1 ≤ c) (hd : c ≤ d) (I : Finset ℤ) : F.w c I ≤ F.w d I := by
  rw [F.w_scale c,F.w_scale d]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (zero_le_one.trans hc) hd I.card)
    (zero_le_one.trans (F.w_one I))

theorem w_ge {c : ℝ} (hc : 1 ≤ c) (I : Finset ℤ) : 1 ≤ F.w c I :=
  (F.w_one I).trans (F.w_mono le_rfl hc I)

theorem w_nonneg {c : ℝ} (hc : 1 ≤ c) (I : Finset ℤ) : 0 ≤ F.w c I :=
  zero_le_one.trans (F.w_ge hc I)

theorem w_split {c : ℝ} (hc : 1 ≤ c) {I J : Finset ℤ} (h : J ⊆ I) :
    F.w c J * F.w c (I \ J) ≤ F.w c I := by
  have hcard : J.card+(I \ J).card = I.card := by rw [add_comm,Finset.card_sdiff_add_card_eq_card h]
  have hc' := zero_le_one.trans hc
  have key (S : Finset ℤ) (hS : S ⊆ I) :
      (c*F.degreeWeight S.card)^S.card ≤ (c*F.degreeWeight I.card)^S.card :=
    pow_le_pow_left₀ (mul_nonneg hc' (F.degree_nonneg _))
      (mul_le_mul_of_nonneg_left (F.degree_mono (Finset.card_le_card hS)) hc') _
  have hw (S : Finset ℤ) := zero_le_one.trans (F.cut_one S)
  unfold w
  calc
    _ = ((c*F.degreeWeight J.card)^J.card * (c*F.degreeWeight (I \ J).card)^(I \ J).card) *
        (F.cutWeight J*F.cutWeight (I \ J)) := by ring
    _ ≤ ((c*F.degreeWeight I.card)^J.card * (c*F.degreeWeight I.card)^(I \ J).card) * F.cutWeight I := by
      have hpow (r : ℕ) := pow_nonneg (mul_nonneg hc' (F.degree_nonneg I.card)) r
      apply mul_le_mul _ (F.cut_mul h) (mul_nonneg (hw _) (hw _)) (mul_nonneg (hpow _) (hpow _))
      exact mul_le_mul (key J h) (key _ Finset.sdiff_subset)
        (pow_nonneg (mul_nonneg hc' (F.degree_nonneg _)) _) (pow_nonneg (mul_nonneg hc' (F.degree_nonneg _)) _)
    _ = _ := by rw [← pow_add,hcard]

theorem w_subset {c : ℝ} (hc : 1 ≤ c) {I J : Finset ℤ} (h : J ⊆ I) :
    F.w c J ≤ F.w c I :=
  (le_mul_of_one_le_right (F.w_nonneg hc J) (F.w_ge hc (I \ J))).trans (F.w_split hc h)

structure Bound (c D : ℝ) (u : Gr ℝ) : Prop where
  scale : 1 ≤ c
  nn : 0 ≤ D
  le : ∀ I, |u I| ≤ D * F.w c I

namespace Bound
variable {F} {c d D D' : ℝ} {u u' : Gr ℝ}

theorem of_le (hD : 0 ≤ D) (h : ∀ I, |u I| ≤ D) : F.Bound 1 D u :=
  ⟨le_rfl,hD,fun I => (h I).trans (le_mul_of_one_le_right hD (F.w_one I))⟩

theorem zero (F : Frame H) (hc : 1 ≤ c) (hD : 0 ≤ D) : F.Bound c D 0 :=
  ⟨hc,hD,fun I => by simpa using mul_nonneg hD (F.w_nonneg hc I)⟩

theorem mono (h : F.Bound c D u) (hd : c ≤ d) (hD : D ≤ D') : F.Bound d D' u :=
  ⟨h.scale.trans hd,h.nn.trans hD,fun I => (h.le I).trans
    (mul_le_mul hD (F.w_mono h.scale hd I) (F.w_nonneg h.scale I) (h.nn.trans hD))⟩

theorem raise (h : F.Bound c D u) (hd : c ≤ d) : F.Bound d D u := h.mono hd le_rfl

theorem cost (h : F.Bound c D u) (hD : D ≤ D') : F.Bound c D' u := h.mono le_rfl hD

theorem neg (h : F.Bound c D u) : F.Bound c D (-u) :=
  ⟨h.scale,h.nn,fun I => by simpa using h.le I⟩

theorem add (h : F.Bound c D u) (k : F.Bound c D' u') : F.Bound c (D+D') (u+u') := by
  refine ⟨h.scale,add_nonneg h.nn k.nn,fun I => ?_⟩
  rw [Gr.add_apply,add_mul]
  exact (abs_add_le _ _).trans (add_le_add (h.le _) (k.le _))

theorem sub (h : F.Bound c D u) (k : F.Bound c D' u') : F.Bound c (D+D') (u-u') := by
  rw [sub_eq_add_neg]
  exact h.add k.neg

theorem mul (h : F.Bound c D u) (k : F.Bound c D' u') : F.Bound (2*c) (D*D') (u*u') := by
  refine ⟨by linarith [h.scale],mul_nonneg h.nn k.nn,fun I => ?_⟩
  refine (abs_mul_apply_le u u' I).trans ((Finset.sum_le_sum (g := fun _ => (D*D')*F.w c I) ?_).trans_eq ?_)
  · intro J hJ
    have hj := Finset.mem_powerset.mp hJ
    calc
      |u J| * |u' (I \ J)| ≤ (D*F.w c J) * (D'*F.w c (I \ J)) :=
        mul_le_mul (h.le J) (k.le _) (abs_nonneg _) (mul_nonneg h.nn (F.w_nonneg h.scale J))
      _ = (D*D')*(F.w c J*F.w c (I \ J)) := by ring
      _ ≤ (D*D')*F.w c I := mul_le_mul_of_nonneg_left (F.w_split h.scale hj) (mul_nonneg h.nn k.nn)
  · rw [Finset.sum_const,Finset.card_powerset,nsmul_eq_mul,F.w_two]
    push_cast
    ring

theorem smul (h : F.Bound c D u) {r B : ℝ} (hr : |r| ≤ B) : F.Bound c (B*D) (r • u) := by
  have hb := (abs_nonneg _).trans hr
  refine ⟨h.scale,mul_nonneg hb h.nn,fun I => ?_⟩
  rw [Gr.smul_apply,smul_eq_mul,abs_mul,mul_assoc]
  exact mul_le_mul hr (h.le I) (abs_nonneg _) hb

theorem sign (h : F.Bound c D u) (k : ℕ) : F.Bound c D ((-1:ℤ)^k • u) :=
  ⟨h.scale,h.nn,fun I => by rw [Gr.smul_apply,zsmul_eq_mul]; simpa [abs_mul] using h.le I⟩

theorem sum {α : Type*} {I : Finset α} {a : α → Gr ℝ} {d : α → ℝ}
    (hc : 1 ≤ c) (h : ∀ i ∈ I, F.Bound c (d i) (a i)) :
    F.Bound c (∑ i ∈ I, d i) (∑ i ∈ I, a i) := by
  refine ⟨hc,Finset.sum_nonneg fun i hi => (h i hi).nn,fun J => ?_⟩
  rw [Gr.sum_apply,Finset.sum_mul]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => (h i hi).le J)

end Bound
end Frame
end Bost.An.Scalar
