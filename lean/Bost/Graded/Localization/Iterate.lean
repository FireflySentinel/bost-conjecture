module

public import Bost.Graded.Localization.Window

@[expose] public section

noncomputable section

open scoped Matrix.Norms.Operator unitInterval

namespace Bost.GradedLoc

open Bost.Loc

variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜]

@[reducible] def Index (𝕜 : Type) [RCLike 𝕜] [BottData 𝕜] (ι : Type*) : ℕ → Type _
  | 0 => ι
  | n + 1 => Index 𝕜 ι n × BI 𝕜

instance {ι : Type*} [Fintype ι] (n : ℕ) : Fintype (Index 𝕜 ι n) := by
  induction n with
  | zero => exact ‹Fintype ι›
  | succ n ih =>
    letI := ih
    exact inferInstanceAs (Fintype (Index 𝕜 ι n × BI 𝕜))

instance {ι : Type*} [DecidableEq ι] (n : ℕ) : DecidableEq (Index 𝕜 ι n) := by
  induction n with
  | zero => exact ‹DecidableEq ι›
  | succ n ih =>
    letI := ih
    exact inferInstanceAs (DecidableEq (Index 𝕜 ι n × BI 𝕜))

def baseIndex {ι : Type*} : (n : ℕ) → Index 𝕜 ι n → ι
  | 0, i => i
  | n + 1, i => baseIndex n i.1

def indexEquiv {ι : Type*} : (n : ℕ) → Index 𝕜 ι n ≃ ι × (Fin n → BI 𝕜)
  | 0 =>
    { toFun := fun i => (i, fun j => Fin.elim0 j)
      invFun := Prod.fst
      left_inv := fun _ => rfl
      right_inv := fun _ => Prod.ext rfl (funext fun j => Fin.elim0 j) }
  | n + 1 =>
    ((indexEquiv n).prodCongr (Equiv.refl (BI 𝕜))).trans
      ((Equiv.prodAssoc _ _ _).trans ((Equiv.refl ι).prodCongr
        ((Equiv.prodComm _ _).trans (Fin.snocEquiv fun _ : Fin (n + 1) => BI 𝕜))))

@[simp] theorem indexEquiv_fst {ι : Type*} (n : ℕ) (i : Index 𝕜 ι n) :
    (indexEquiv (𝕜 := 𝕜) (ι := ι) n i).1 = baseIndex n i := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih i.1

def init {n : ℕ} (r : Fin (n + 1) → BR 𝕜) : Fin n → BR 𝕜 := fun k => r k.castSucc

def windowTime : (n : ℕ) → (Fin n → BR 𝕜) → ℕ → ℝ
  | 0, _ => 0
  | n + 1, r => Loc.extendTime n (windowTime n (init r)) (r (Fin.last n)).2

theorem continuous_windowTime (n k : ℕ) :
    Continuous (fun r : Fin n → BR 𝕜 => windowTime n r k) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    have hi : Continuous (init (𝕜 := 𝕜) (n := n)) := continuous_pi fun k => continuous_apply k.castSucc
    by_cases hk : k = n
    · simpa only [windowTime, Loc.extendTime, hk, ite_true] using
        (continuous_apply (Fin.last n) : Continuous (fun r : Fin (n + 1) → BR 𝕜 =>
          r (Fin.last n))).snd
    · have hh := ih.comp hi
      change Continuous (fun r : Fin (n + 1) → BR 𝕜 => windowTime n (init r) k) at hh
      simpa only [windowTime, Loc.extendTime, ite_eq_right hk] using hh

variable {G R₀ ι : Type*} [Group G] [NormedRing R₀] [NormedAlgebra 𝕜 R₀]
    [CompleteSpace R₀] [NormOneClass R₀] [Fintype ι] [DecidableEq ι]

def exactIter (m : ℕ) (L : ℝ) (z : ι → EFin G) (p : Matrix ι ι (Ell1 G R₀)) :
    (n : ℕ) → (Fin n → BR 𝕜) → Matrix (Index 𝕜 ι n) (Index 𝕜 ι n) (Ell1 G R₀)
  | 0, _ => p
  | n + 1, r => exactStep m n L (fun i => z (baseIndex n i)) (exactIter m L z p n (init r))
      (r (Fin.last n))

def approxIter (m : ℕ) (z : ι → EFin G) (p : Matrix ι ι (Ell1 G R₀)) :
    (n : ℕ) → (Fin n → BR 𝕜) → Matrix (Index 𝕜 ι n) (Index 𝕜 ι n) (Ell1 G R₀)
  | 0, _ => p
  | n + 1, r => approxStep m n (Loc.shift m) (fun i => z (baseIndex n i))
      (approxIter m z p n (init r)) (r (Fin.last n))

def bottIter (p : Matrix ι ι (Ell1 G R₀)) :
    (n : ℕ) → (Fin n → BR 𝕜) → Matrix (Index 𝕜 ι n) (Index 𝕜 ι n) (Ell1 G R₀)
  | 0, _ => p
  | n + 1, r => bottMat (bottIter p n (init r)) (r (Fin.last n))

theorem exactIter_idem (m : ℕ) (L : ℝ) (z : ι → EFin G) {p : Matrix ι ι (Ell1 G R₀)}
    (hp : p * p = p) (n : ℕ) (r : Fin n → BR 𝕜) :
    exactIter m L z p n r * exactIter m L z p n r = exactIter m L z p n r := by
  cases n with
  | zero => exact hp
  | succ n => exact exactStep_idem _ _ _ _ _ _

theorem exactIter_zero (m : ℕ) (z : ι → EFin G) {p : Matrix ι ι (Ell1 G R₀)}
    (hp : p * p = p) (n : ℕ) (r : Fin n → BR 𝕜) :
    exactIter m 0 z p n r = bottIter p n r := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [exactIter, bottIter, exactStep_zero _ _ _ _ _ (exactIter_idem m 0 z hp _ _)]
    rw [ih]

theorem continuous_exactIter (m n : ℕ) {Z : Type*} [TopologicalSpace Z] {L : Z → ℝ}
    {z : Z → ι → EFin G} {p : Z → Matrix ι ι (Ell1 G R₀)} {r : Z → Fin n → BR 𝕜}
    (hL : Continuous L) (hz : ∀ i, Continuous fun x => z x i) (hp : Continuous p) (hr : Continuous r) :
    Continuous fun x => exactIter m (L x) (z x) (p x) n (r x) := by
  induction n with
  | zero => exact hp
  | succ n ih =>
    have hi : Continuous (init (𝕜 := 𝕜) (n := n)) := continuous_pi fun k => continuous_apply k.castSucc
    have ht := (continuous_apply (Fin.last n) : Continuous (fun w : Fin (n + 1) → BR 𝕜 =>
      w (Fin.last n))).comp hr
    exact continuous_exactStep m n hL (fun i => hz (baseIndex n i)) (ih (hi.comp hr)) ht

theorem continuous_approxIter (m n : ℕ) {Z : Type*} [TopologicalSpace Z]
    {z : Z → ι → EFin G} {p : Z → Matrix ι ι (Ell1 G R₀)} {r : Z → Fin n → BR 𝕜}
    (hz : ∀ i, Continuous fun x => z x i) (hp : Continuous p) (hr : Continuous r) :
    Continuous fun x => approxIter m (z x) (p x) n (r x) := by
  induction n with
  | zero => exact hp
  | succ n ih =>
    have hi : Continuous (init (𝕜 := 𝕜) (n := n)) := continuous_pi fun k => continuous_apply k.castSucc
    have ht := (continuous_apply (Fin.last n) : Continuous (fun w : Fin (n + 1) → BR 𝕜 =>
      w (Fin.last n))).comp hr
    exact continuous_approxStep m n continuous_const (fun i => hz (baseIndex n i)) (ih (hi.comp hr)) ht

theorem exactIter_ctrl {X : Type*} [MulAction G X] {y : ι → X} {p : Matrix ι ι (Ell1 G R₀)}
    (hp : Ctrl y p) (m : ℕ) (L : ℝ) (z : ι → EFin G) (n : ℕ) (r : Fin n → BR 𝕜) :
    Ctrl (fun i => y (baseIndex n i)) (exactIter m L z p n r) := by
  induction n with
  | zero => exact hp
  | succ n ih => exact exactStep_ctrl _ _ _ _ _ _ (ih _)

theorem approxIter_ctrl {X : Type*} [MulAction G X] {y : ι → X} {p : Matrix ι ι (Ell1 G R₀)}
    (hp : Ctrl y p) (m : ℕ) (z : ι → EFin G) (n : ℕ) (r : Fin n → BR 𝕜) :
    Ctrl (fun i => y (baseIndex n i)) (approxIter m z p n r) := by
  induction n with
  | zero => exact hp
  | succ n ih => exact approxStep_ctrl _ _ _ _ _ _ (ih _)

theorem approxIter_supp (m : ℕ) (z : ι → EFin G) {p : Matrix ι ι (Ell1 G R₀)} {e : ℝ}
    (he : 0 ≤ e) (hp : Supp (fun i g j => dist1 (z i) (g • z j) ≤ e) p)
    (n : ℕ) (r : Fin n → BR 𝕜) :
    Supp (rel m (Loc.shift m) (windowTime n r) n (fun i => z (baseIndex n i)) (9 ^ n * e))
      (approxIter m z p n r) := by
  induction n with
  | zero => exact fun i j g h => ⟨by simpa only [pow_zero, one_mul, baseIndex] using hp i j g h, Or.inr (by simp [active])⟩
  | succ n ih =>
    have h := GradedLoc.extend_supp (ih (init r)) (r (Fin.last n)).2
    have hh := localized_supp (by positivity : 0 ≤ 9 ^ n * e) h
      (BottData.Y (𝕜 := 𝕜) (r (Fin.last n)).1 - 1) (BottData.Y' (r (Fin.last n)).1 - 1)
    unfold localized χ outside at hh
    simp only [Loc.extendTime, ite_true] at hh
    rw [pow_succ', mul_assoc]
    exact hh

theorem closeIter (m k : ℕ) {C B δ e : ℝ} (h : Control 𝕜 m k C B δ e)
    (z : ι → EFin G) {p q : Matrix ι ι (Ell1 G R₀)} (hq : Close B δ q p)
    (hp : Supp (fun i g j => dist1 (z i) (g • z j) ≤ e) p)
    (n : ℕ) (hn : n ≤ k) (r : Fin n → BR 𝕜) :
    Close (B ^ (30 ^ n)) δ (exactIter m (Loc.shift m) z q n r) (approxIter m z p n r) := by
  induction n with
  | zero =>
    rw [pow_zero, pow_one]
    exact hq
  | succ n ih =>
    have hb : 1 ≤ B := by linarith [h.large]
    have hb' : B ≤ B ^ (30 ^ n) := le_self_pow₀ hb (by positivity)
    have hw : Loc.shift m * (9 * (9 ^ n * e)) ≤ 1/2 := by
      rw [← mul_assoc (9 : ℝ), ← pow_succ', Loc.shift, div_mul_eq_mul_div,
        div_le_iff₀ (winW_pos m)]
      have hprop :=
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 9) hn) h.pos).trans h.prop
      linarith
    have hrel := GradedLoc.extend_supp (approxIter_supp m z h.pos hp n (init r)) (r (Fin.last n)).2
    have hnear := (ih (Nat.le_of_succ_le hn) (init r)).step h.uniform (h.large.trans hb')
      (h.bound.trans hb') h.nonneg h.one (shift_pos m).le (mul_nonneg (by positivity) h.pos) hw hrel (r (Fin.last n))
      (by simp [Loc.extendTime])
    rw [← pow_mul, ← pow_succ] at hnear
    exact hnear

def finalLab (m : ℕ) (z : ι → EFin G) (r : Fin (m + 1) → BR 𝕜) :
    Index 𝕜 ι (m + 1) → EFin G :=
  fun i => newLab m (Loc.shift m) (windowTime (m + 1) r) (z (baseIndex (m + 1) i))

omit [Group G] in
omit [Fintype ι] [DecidableEq ι] in
theorem continuous_finalLab {Z : Type*} [TopologicalSpace Z] (m : ℕ) {z : Z → ι → EFin G}
    {r : Z → Fin (m + 1) → BR 𝕜} (hz : ∀ i, Continuous fun x => z x i)
    (hr : Continuous r) (hsize : ∀ x i, (z x i).1.support.ncard ≤ m) (i : Index 𝕜 ι (m + 1)) :
    Continuous fun x => finalLab m (z x) (r x) i :=
  continuous_newLab _ _ (fun k => (continuous_windowTime (m + 1) k).comp hr)
    (hz (baseIndex _ i)) (fun x => hsize x _)

theorem approxIter_final_ctrl (m : ℕ) {C B δ e : ℝ} (h : Control 𝕜 m (m + 1) C B δ e)
    (z : ι → EFin G) (hz : ∀ i, (z i).1.support.ncard ≤ m)
    {p : Matrix ι ι (Ell1 G R₀)} (hp : Supp (fun i g j => dist1 (z i) (g • z j) ≤ e) p)
    (r : Fin (m + 1) → BR 𝕜) :
    Ctrl (finalLab m z r) (approxIter m z p (m + 1) r) := by
  intro i j g hne
  simp only [finalLab, smul_newLab]
  obtain ⟨hd, hh | ha⟩ := approxIter_supp m z h.pos hp (m + 1) r i j g hne
  · exact congrArg (newLab m (shift m) (windowTime (m + 1) r)) hh
  · refine newLab_congr le_rfl (hz _) (hd.trans (h.prop.trans ?_)) ?_
    · linarith [winW_pos m]
    · intro k hk
      exact (ha k (Nat.lt_succ_iff.mpr hk)).trans (by norm_num)

theorem exactIter_eq_of_large (m : ℕ) {L : ℝ} (hL : 0 ≤ L) (hL' : L ≤ Loc.shift m)
    (z : ι → EFin G) {p q : Matrix ι ι (Ell1 G R₀)} (hp : p * p = p) (hq : q * q = q)
    (n : ℕ) (r : Fin n → BR 𝕜) (k : Fin n) (hk : 34 ≤ ‖r k‖) :
    exactIter m L z p n r = exactIter m L z q n r := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    refine Fin.lastCases ?_ (fun j => ?_) k hk
    · intro hl
      have hr : 2 + L * winW m ≤ ‖r (Fin.last n)‖ :=
        le_trans (by linarith [mul_le_mul_of_nonneg_right hL' (winW_pos m).le, shift_mul m]) hl
      simp only [exactIter]
      rw [exactStep_large _ _ _ _ _ _ hL (exactIter_idem _ _ _ hp _ _) hr,
        exactStep_large _ _ _ _ _ _ hL (exactIter_idem _ _ _ hq _ _) hr]
    · intro hj
      simp only [exactIter]
      rw [ih (init r) j hj]

theorem approxIter_eq_of_large (m : ℕ) (z : ι → EFin G) (p q : Matrix ι ι (Ell1 G R₀))
    (n : ℕ) (r : Fin n → BR 𝕜) (k : Fin n) (hk : 34 ≤ ‖r k‖) :
    approxIter m z p n r = approxIter m z q n r := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    refine Fin.lastCases ?_ (fun j => ?_) k hk
    · intro hl
      have hr : 2 + Loc.shift m * winW m ≤ ‖r (Fin.last n)‖ := by
        linarith [shift_mul m]
      simp only [approxIter]
      rw [approxStep_large _ _ _ _ _ _ (shift_pos m).le hr,
        approxStep_large _ _ _ _ _ _ (shift_pos m).le hr]
    · intro hj
      simp only [approxIter]
      rw [ih (init r) j hj]

end Bost.GradedLoc
