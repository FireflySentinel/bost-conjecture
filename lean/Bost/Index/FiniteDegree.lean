module

public import Bost.Index.DerivativeTermCompat

@[expose] public section

noncomputable section
open Set Function Filter MeasureTheory
open scoped Classical ContDiff

namespace Bost.Index

open Bost.An Bost.An.Gr Bost.An.Ops Bost.An.Kernel Bost.Index.Concat
open Bost.LocallyCompact Bost.LocallyCompact.VectorKernelSampling Bost.LocallyCompact.HaarWords

def MaxDegree {A : Type*} (n : ℕ) (x : Gr A) [Zero A] : Prop :=
  ∀ I : Finset ℤ, n < I.card → x I = 0

namespace MaxDegree

variable {A : Type*} [Ring A] {n m : ℕ} {x y : Gr A}

theorem zero (n : ℕ) : MaxDegree n (0 : Gr A) := fun _ _ => rfl

theorem one : MaxDegree 0 (1 : Gr A) := by
  intro I hI
  rw [one_apply,ite_eq_right (Finset.card_pos.mp hI).ne_empty]

theorem mono (hx : MaxDegree n x) (h : n ≤ m) : MaxDegree m x :=
  fun I hI => hx I (h.trans_lt hI)

theorem add (hx : MaxDegree n x) (hy : MaxDegree n y) : MaxDegree n (x+y) :=
  fun I hI => by rw [Gr.add_apply,hx I hI,hy I hI,add_zero]

theorem neg (hx : MaxDegree n x) : MaxDegree n (-x) := fun I hI => by rw [Gr.neg_apply,hx I hI,neg_zero]

theorem smul {R : Type*} [SMulZeroClass R A] (a : R) (hx : MaxDegree n x) : MaxDegree n (a • x) :=
  fun I hI => by rw [Gr.smul_apply,hx I hI,smul_zero]

theorem mul (hx : MaxDegree n x) (hy : MaxDegree m y) : MaxDegree (n+m) (x*y) := by
  intro I hI
  rw [Gr.mul_apply]
  refine Finset.sum_eq_zero fun J hJ => ?_
  have hcard := Finset.card_sdiff_add_card_eq_card (Finset.mem_powerset.mp hJ)
  by_cases h : n < J.card
  · rw [hx J h,zero_mul,smul_zero]
  · rw [hy _ (by omega),mul_zero,smul_zero]

theorem push (π : Reidx) (hx : MaxDegree n x) : MaxDegree n (Gr.push π x) := by
  intro I hI
  rw [push_apply]
  exact Finset.sum_eq_zero fun J hJ => hx J (by simpa only [(Reidx.mem_lifts.mp hJ).1] using hI)

theorem mapHom {B : Type*} [Ring B] (φ : A →+* B) (hx : MaxDegree n x) : MaxDegree n (Gr.mapHom φ x) :=
  fun I hI => by rw [mapHom_apply,hx I hI,map_zero]

theorem sum {ι : Type*} {s : Finset ι} {x : ι → Gr A} (h : ∀ i ∈ s, MaxDegree n (x i)) :
    MaxDegree n (∑ i ∈ s, x i) := by
  intro I hI
  rw [Gr.sum_apply]
  exact Finset.sum_eq_zero fun i hi => h i hi I hI

end MaxDegree

namespace MaxDegree

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] {n : ℕ}

theorem d {F : (ℤ → ℝ) → Gr A} (h : ∀ v, MaxDegree n (F v)) (v : ℤ → ℝ) :
    MaxDegree (n+1) (Gr.d F v) := by
  intro I hI
  rw [d_apply]
  refine Finset.sum_eq_zero fun i hi => ?_
  have he : (fun v => F v (I.erase i)) = fun _ => (0:A) :=
    funext fun w => h w _ (by rw [Finset.card_erase_of_mem hi]; omega)
  rw [he,pd_const,smul_zero]

end MaxDegree

namespace Setting
variable {G X Gh D : Type*} [Group G] [MulAction G X] [Monoid Gh] [MeasurableSpace Gh]
  [NormedRing D] [NormedAlgebra ℝ D] [CompleteSpace D] (S : Setting G X Gh D)

def letterDegree : Letter → ℕ
  | .h => 0
  | .y => 1
  | .o => 2

theorem letterForm_degree (l : Letter) (b : ℤ → X) (v : ℤ → ℝ) :
    MaxDegree (letterDegree l) (S.letterForm l b v) := by
  cases l with
  | h => exact MaxDegree.one
  | y => exact (Degree.oneForm _).gt
  | o =>
    exact MaxDegree.d (fun v => (Degree.oneForm _).gt) v

def listDegree (u : List Letter) := (u.map letterDegree).sum

theorem listDegree_count (u : List Letter) :
    listDegree u = u.count .y + 2*u.count .o := by
  induction u with
  | nil => rfl
  | cons l u ih =>
    have he : listDegree (l::u) = letterDegree l+listDegree u := rfl
    rw [he,ih]
    cases l <;> simp [letterDegree] <;> omega

theorem evList_degree (u : List Letter) (b : ℤ → X) (v : ℤ → ℝ) :
    MaxDegree (listDegree u) (S.evList u b v) := by
  induction u generalizing b v with
  | nil => exact MaxDegree.one
  | cons l u ih =>
    change MaxDegree (letterDegree l+listDegree u) (((-1:ℤ)^(listLen u*letterPar l)) • concat (letterLen l) (S.letterForm l) (S.evList u) b v)
    exact ((S.letterForm_degree l _ _).mul ((ih _ _).push _)).smul _

theorem W_degree (m : ℕ) (b : ℤ → X) (v : ℤ → ℝ) :
    MaxDegree (m+1) (S.coeffW m b v) := by
  obtain ⟨L,hL,hCost,hShape⟩ := w_expands m
  have H (q : ℤ × FreeMonoid Letter) (hq : q ∈ L) :
      MaxDegree (m+1) (q.1 • S.evList q.2.toList b v) := by
    apply MaxDegree.smul
    apply (S.evList_degree q.2.toList b v).mono
    rw [listDegree_count]
    exact (hShape q hq).2.1
  unfold coeffW
  rw [hL,S.ev_list]
  clear hL hShape hCost
  have hSum : MaxDegree (m+1) ((L.map fun q : ℤ × FreeMonoid Letter => q.1 • S.evList q.2.toList).sum b v) := by
    induction L with
    | nil => exact MaxDegree.zero _
    | cons q L ih =>
      simp only [List.map_cons,List.sum_cons,Pi.add_apply]
      exact (H q (List.mem_cons_self ..)).add (ih fun r hr => H r (List.mem_cons_of_mem _ hr))
  exact hSum

theorem Wpart_degree (m : ℕ) (b : ℤ → X) (v : ℤ → ℝ) :
    MaxDegree (m+1) (Wpart S m b v) :=
  (S.W_degree m b v).smul _

theorem Rpart_degree (m : ℕ) (b : ℤ → X) (v : ℤ → ℝ) :
    MaxDegree (m+2) (S.Rpart m b v) := by
  have hd : MaxDegree 1 (dchiT Kernel.cut m v) := by
    change MaxDegree 1 (deriv Kernel.cut (v m-v 0) • (dv m-dv 0))
    apply MaxDegree.smul
    intro I hi
    have h (j : ℤ) : (dv j : Gr ℝ) I = 0 := by
      rw [dv_apply]
      apply ite_eq_right
      intro he
      rw [he,Finset.card_singleton] at hi
      omega
    rw [Gr.sub_apply,h _,h _,sub_zero]
  unfold Rpart coeffC
  simp only [Pi.neg_apply]
  apply MaxDegree.neg
  apply MaxDegree.add
  · exact ((hd.mul (S.W_degree m b v)).smul ((-1:ℤ)^m)).mono (by omega)
  · apply MaxDegree.sum
    intro i hi
    have hm := (Finset.mem_Ioo.mp hi).2.le
    have h₀ := (S.W_degree i (trunc i b) v).mul (MaxDegree.push (Reidx.shift i) (S.W_degree (m-i) (drop i b) (v ∘ Reidx.shift i)))
    have h₁ := h₀.mono (m := m+2) (by omega)
    exact (h₁.smul (Kernel.cut (v i-v 0)*Kernel.cut (v m-v i)-chiT Kernel.cut m v)).smul ((-1:ℤ)^(m-i))

omit [CompleteSpace D] in
theorem simplexRaw_growsDegree (U : ℝ) (m d : ℕ) {F : (ℤ → ℝ) → Gr D}
    (hF : ∀ v, MaxDegree (d+m) (F v)) (v : ℤ → ℝ) {I : Finset ℤ}
    (hI : ∀ i ∈ I, i ≤ 0) (hd : d < I.card) : simplexRaw U m F v I = 0 := by
  induction m generalizing F with
  | zero => exact hF v I (by simpa using hd)
  | succ m ih =>
    have H : ∀ w J, (∀ j ∈ J, j ≤ (m:ℤ)) → d+m < J.card → step U m F w J = 0 := by
      intro w J hJ hcard
      have hn : ((m+1:ℕ):ℤ) ∉ J := fun h => by have := hJ _ h; omega
      change (∫ t in w m..U, F (update w (m+1:ℕ) t) (insert ((m+1:ℕ):ℤ) J)) = 0
      have he (t : ℝ) : F (update w (m+1:ℕ) t) (insert ((m+1:ℕ):ℤ) J) = 0 := hF _ _ (by rw [Finset.card_insert_of_notMem hn]; omega)
      simp only [he,intervalIntegral.integral_zero]
    let H' := fun w => (⟨fun J => if d+m < J.card then 0 else step U m F w J⟩ : Gr D)
    have he : simplexRaw U m (step U m F) v I = simplexRaw U m H' v I := by
      refine simplexRaw_congr_low hI m _ _ fun w J hJ => ?_
      by_cases h : d+m < J.card
      · rw [show H' w J = 0 from ite_eq_left h,H w J hJ h]
      · exact (ite_eq_right h).symm
    change simplexRaw U m (step U m F) v I = 0
    rw [he]
    exact ih (fun _ J h => ite_eq_left h)

theorem T_old_degree (m d r : ℕ) {a : Form X ℝ} {f : Form X D}
    (ha : ∀ b v, FiniteJumps b → MaxDegree (m+r) (a b v))
    (hf : ∀ b v, FiniteJumps b → MaxDegree d (f b v))
    {b : ℤ → X} (hb : FiniteJumps b) (v : ℤ → ℝ) :
    MaxDegree (d+r) (oldPart (S.T m 9 a f) b v) := by
  intro I hI
  by_cases hi : ∀ i ∈ I, i ≤ (0:ℤ)
  · rw [oldPart_eq _ _ _ _ hi]
    apply VectorMeasure.integral_eq_zero_of_ae
    refine ae_of_all _ fun g => ?_
    have h (w : ℤ → ℝ) : MaxDegree ((d+r)+m) (S.integrand m a f b g w) := by
      have h₀ := ((ha _ w (jumps_ext S hb g)).smul (S.transport (S.ext b g) m w)).mapHom (algebraMap ℝ D)
      have h₁ := MaxDegree.push (Reidx.shift m) (hf _ (w ∘ Reidx.shift m) (jumps_col S hb g))
      exact (h₀.mul h₁).mono (by omega)
    show (-1:ℤ)^(m*I.card) • simplexRaw (v 0+9) m (S.integrand m a f b g) v I = 0
    rw [simplexRaw_growsDegree (v 0+9) m (d+r) h v hi hI,smul_zero]
  · exact ite_eq_right hi

end Setting

end Bost.Index
