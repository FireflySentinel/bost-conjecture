import Bost.An.Scalar.Recurrence

/-!
# Uniform estimates for a form and its old-coordinate derivatives
-/

noncomputable section
namespace Bost.An.Scalar.Frame
open Gr Kernel
open scoped ContDiff

variable {H : Type} [Group H] (F : Frame H)

structure Jet (l : ℤ) (c D : ℝ) (f : (ℤ → ℝ) → Gr ℝ) : Prop where
  cd : GCD 1 f
  bound : F.Bound c D (f F.v)
  pd : ∀ i < l, F.Bound c D (gpd i f F.v)

namespace Jet
variable {F} {l l' : ℤ} {c D D' : ℝ} {f g : (ℤ → ℝ) → Gr ℝ}

theorem cost (h : F.Jet l c D f) (hd : D ≤ D') : F.Jet l c D' f :=
  ⟨h.cd,h.bound.cost hd,fun i hi => (h.pd i hi).cost hd⟩

theorem restrict (h : F.Jet l c D f) (hl : l' ≤ l) : F.Jet l' c D f :=
  ⟨h.cd,h.bound,fun i hi => h.pd i (hi.trans_le hl)⟩

theorem neg (h : F.Jet l c D f) : F.Jet l c D (fun w => -f w) := by
  refine ⟨h.cd.neg,h.bound.neg,fun i hi => ?_⟩
  have he : gpd i (fun w => -f w) F.v = -gpd i f F.v := by
    ext J; exact pd_neg (fun w => f w J) i F.v
  rw [he]; exact (h.pd i hi).neg

theorem add (h : F.Jet l c D f) (h' : F.Jet l c D' g) :
    F.Jet l c (D+D') (fun w => f w + g w) := by
  refine ⟨h.cd.add h'.cd,h.bound.add h'.bound,fun i hi => ?_⟩
  have he : gpd i (fun w => f w + g w) F.v = gpd i f F.v + gpd i g F.v := by
    ext J; exact pd_add (h.cd J) (h'.cd J) i F.v
  rw [he]; exact (h.pd i hi).add (h'.pd i hi)

theorem mul (h : F.Jet l c D f) (h' : F.Jet l c D' g) :
    F.Jet l (2*c) (2*(D*D')) (fun w => f w * g w) := by
  refine ⟨h.cd.mul h'.cd,(h.bound.mul h'.bound).cost
    (le_mul_of_one_le_left (mul_nonneg h.bound.nn h'.bound.nn) (by norm_num)),fun i hi => ?_⟩
  rw [gpd_mul h.cd h'.cd,two_mul (D*D')]
  exact ((h.pd i hi).mul h'.bound).add (h.bound.mul (h'.pd i hi))

theorem sign (h : F.Jet l c D f) (k : ℕ) :
    F.Jet l c D (fun w => (-1:ℤ)^k • f w) := by
  refine ⟨h.cd.zsmul _,h.bound.sign k,fun i hi => ?_⟩
  have he : gpd i (fun w => (-1:ℤ)^k • f w) F.v = (-1:ℤ)^k • gpd i f F.v := by
    ext J; exact pd_zsmul _ (h.cd J) i F.v
  rw [he]; exact (h.pd i hi).sign k

theorem smul {u : (ℤ → ℝ) → ℝ} {B : ℝ} (h : F.Jet l c D f)
    (hu : CD 1 u) (hi : ∀ i < l, ∀ t, u (Function.update F.v i t) = u F.v)
    (hb : |u F.v| ≤ B) :
    F.Jet l c (B*D) (fun w => u w • f w) := by
  refine ⟨h.cd.smul hu,h.bound.smul hb,fun i hil => ?_⟩
  have he : gpd i (fun w => u w • f w) F.v = u F.v • gpd i f F.v := by
    ext J
    simp only [gpd_apply,Gr.smul_apply]
    rw [pd_smul hu (h.cd J)]
    have he' : Gr.pd i u F.v = 0 := by
      unfold Gr.pd; simp_rw [hi i hil]; simp
    simp [he']
  rw [he]; exact (h.pd i hil).smul hb

theorem sum {α : Type*} {I : Finset α} {u : α → (ℤ → ℝ) → Gr ℝ}
    (hc : 1 ≤ c) (h : ∀ a ∈ I, F.Jet l c D (u a)) :
    F.Jet l c (I.card * D) (fun v => ∑ a ∈ I, u a v) := by
  have he : (I.card:ℝ) * D = ∑ _a ∈ I, D := by simp
  rw [he]
  refine ⟨GCD.sum fun a ha => (h a ha).cd, Bound.sum hc (fun a ha => (h a ha).bound),?_⟩
  intro i hi
  have he' : gpd i (fun v => ∑ a ∈ I, u a v) F.v = ∑ a ∈ I, gpd i (u a) F.v := by
    ext J
    simp only [gpd_apply,Gr.sum_apply]
    exact pd_sum (fun a ha => (h a ha).cd J) _ _
  rw [he']
  exact Bound.sum hc fun a ha => (h a ha).pd i hi

theorem of_fixed (hf : GCD 1 f) (h : F.Bound c D (f F.v))
    (hi : ∀ i < l, ∀ t, f (Function.update F.v i t) = f F.v) : F.Jet l c D f := by
  refine ⟨hf,h,fun i hil => ?_⟩
  have he : gpd i f F.v = 0 := by
    ext J
    simp only [gpd_apply,Gr.pd,hi i hil,deriv_const,Gr.zero_apply]
  rw [he]
  exact Bound.zero _ h.scale h.nn

end Jet

def loss := F.E * F.P * F.E

theorem loss_ge : 1 ≤ F.loss :=
  one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le F.hE F.hP) F.hE

theorem loss_P : F.P ≤ F.loss :=
  (le_mul_of_one_le_left F.Ppos.le F.hE).trans
    (le_mul_of_one_le_right (mul_nonneg F.Epos.le F.Ppos.le) F.hE)

theorem loss_E : F.E ≤ F.loss :=
  le_mul_of_one_le_left F.Epos.le (one_le_mul_of_one_le_of_one_le F.hE F.hP)

theorem loss_nn : 0 ≤ F.loss := zero_le_one.trans F.loss_ge

theorem jet_K {F : Frame H} (hF : F.Auxiliary) {l : ℤ} {m : ℕ} (hl : F.Within l m) :
    F.Jet l 16 (16^(m+1) * F.loss) (fun w => K F.C F.b w m l) := by
  have ha (i) (hi : i < l) := first_K hF m hi hl
  have hm : (terms m : ℝ) * F.loss ≤ 16^(m+1) * F.loss :=
    mul_le_mul_of_nonneg_right (terms_le _) F.loss_nn
  refine ⟨(cd_K F.C F.tame _ _).of_le (by simp),?_,fun i hi => ?_⟩
  · have he := (ha (l-1) (by omega)).value
    exact (he.bound (by norm_num : (1:ℝ) ≤ 16) F.loss_nn
      (fun f h => (h.bound hl.le).mono (by norm_num) F.loss_E)).cost hm
  · have he := (ha i hi).deriv
    exact (he.bound (by norm_num : (1:ℝ) ≤ 16) F.loss_nn
      (fun f h => h.bound hl.le)).cost hm

theorem jet_W {F : Frame H} (hF : F.Auxiliary) {l : ℤ} {m : ℕ} (hl : F.Within l m) :
    F.Jet l 16 (16^m * F.loss) (fun w => W F.C F.b w m l) := by
  cases m with
  | zero =>
    simp only [W,pow_zero,one_mul]
    exact Jet.of_fixed (GCD.const _) (Bound.zero F (by norm_num) F.loss_nn) (by intros; rfl)
  | succ m =>
    simp only [W]
    exact ((jet_K hF (l := l+1) (m := m) (hl.sub (by omega) (by omega))).sign m).restrict
      (by omega)

theorem len_fixed {i l : ℤ} (hi : i < l) (m : ℕ) (v : ℤ → ℝ) (t : ℝ) :
    len (Function.update v i t) l m = len v l m := by
  simp only [len,Function.update_of_ne hi.ne',Function.update_of_ne (show l + (m:ℤ) ≠ i by omega)]

theorem jet_dcut {F : Frame H} (hF : F.Auxiliary) (l : ℤ) (m : ℕ) :
    F.Jet l 16 F.loss (fun w => dcut w l m) := by
  refine Jet.of_fixed ((cd_dcut l m).of_le (by simp)) ?_ ?_
  · refine (Bound.of_le F.Ppos.le ?_).mono (by norm_num) F.loss_P
    intro I
    unfold dcut
    rw [Gr.smul_apply,smul_eq_mul,abs_mul,Gr.sub_apply]
    have hd (j : ℤ) : |(dv j : Gr ℝ) I| ≤ 1 := by
      rw [dv_apply]; split_ifs <;> norm_num
    apply le_trans _ (hF.cutoff (len F.v l m))
    rw [mul_comm 2]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    exact (abs_sub _ _).trans (by linarith [hd (l+m),hd l])
  · intro i hi t
    rw [dcut,len_fixed hi]
    rfl

theorem abs_cut (t : ℝ) : |cut t| ≤ 1 := by
  unfold cut
  rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
  exact Real.smoothTransition.le_one _

theorem abs_cut₂ (a b c : ℝ) : |cut a * cut b - cut c| ≤ 2 := by
  refine (abs_sub _ _).trans ?_
  rw [abs_mul]
  have := mul_le_mul (abs_cut a) (abs_cut b) (abs_nonneg _) zero_le_one
  linarith [abs_cut c]

end Bost.An.Scalar.Frame
