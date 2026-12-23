module

public import Bost.Index.Coefficients
public import Bost.An.Ops.Kernels
public import Bost.An.Ops.Locality
public import Bost.An.Ops.Factors

@[expose] public section

noncomputable section
open Function

namespace Bost.Index

open Bost.An Bost.An.Gr Bost.An.Ops Word

theorem shape_gen (l : Letter) : Expands (gen l) 1 (Shape (letterLen l) (letterPar l)) :=
  (Expands.of l).mono le_rfl fun ω hω => by
    subst hω; cases l <;> simp [Shape, cnt_of, letterLen, letterPar]

theorem shape_k (n : ℕ) : Expands (Ser.k n) (2 * (2 ^ n * catalan n)) (Shape n 0) :=
  (k_expands n).mono le_rfl fun _ hω => ⟨hω.1, Nat.even_iff.mp hω.2.2⟩

theorem len_k (n : ℕ) : Expands (Ser.k n) (2 * (2 ^ n * catalan n)) fun ω => cnt .h ω + cnt .y ω = n :=
  (shape_k n).mono le_rfl fun _ hω => hω.1

theorem len_sum (n : ℕ) :
    Expands (∑ i ∈ Finset.range (n + 1), Ser.k (min i n) * Ser.k (n - i))
      (∑ i ∈ Finset.range (n + 1),
        2 * (2 ^ (min i n) * catalan (min i n)) * (2 * (2 ^ (n - i) * catalan (n - i))))
      fun ω => cnt .h ω + cnt .y ω = n := by
  refine Expands.sum _ fun i hi => ((shape_k _).mul (shape_k _)).mono le_rfl ?_
  rintro ω ⟨a, b, ha, hb, rfl⟩
  have := Finset.mem_range.mp hi
  rw [cnt_mul, cnt_mul]
  have h1 := ha.1
  have h2 := hb.1
  omega

theorem len_h_mul {a : Word} {B q : ℕ} (ha : Expands a B fun ω => cnt .h ω + cnt .y ω = q) :
    Expands (gen .h * a) (1 * B) fun ω => cnt .h ω + cnt .y ω = q + 1 :=
  ((Expands.of .h).mul ha).mono le_rfl fun ω ⟨x, y, hx, hy, he⟩ => by
    subst he hx
    rw [cnt_mul, cnt_mul, cnt_of, cnt_of]
    simp only [ite_true, reduceCtorEq, ite_false]
    omega

theorem trunc_drop {X : Type*} (i a : ℕ) (L : ℤ → X) : trunc i (drop a L) = drop a (trunc (a + i) L) := by
  funext k; simp only [trunc, drop]; congr 1; push_cast; omega

section Pull

variable {A : Type*} [NormedRing A]

theorem pull_add' (π : Reidx) (F H : (ℤ → ℝ) → Gr A) (w : ℤ → ℝ) :
    pull π (F + H) w = pull π F w + pull π H w := by
  simp only [pull, Pi.add_apply, map_add]

theorem pull_sub' (π : Reidx) (F H : (ℤ → ℝ) → Gr A) (w : ℤ → ℝ) :
    pull π (F - H) w = pull π F w - pull π H w := by
  simp only [pull, Pi.sub_apply, map_sub]

private theorem pull_zsmul' (π : Reidx) (c : ℤ) (F : (ℤ → ℝ) → Gr A) (w : ℤ → ℝ) :
    pull π (c • F) w = c • pull π F w := by
  simp only [pull, Pi.smul_apply, map_zsmul]

private theorem pull_one' (π : Reidx) (w : ℤ → ℝ) : pull π (fun _ => (1 : Gr A)) w = 1 := by
  simp only [pull, map_one]

private theorem pull_sum' {ι : Type*} (s : Finset ι) (π : Reidx) (F : ι → (ℤ → ℝ) → Gr A) (w : ℤ → ℝ) :
    pull π (∑ i ∈ s, F i) w = ∑ i ∈ s, pull π (F i) w := by
  simp only [pull, Finset.sum_apply, map_sum]

end Pull

theorem K_local {H : Type*} [Group H] (C : Conn H) {b b' : ℤ → H} {v : ℤ → ℝ} (hv : OpenCuts v)
    (hb : Tame b) (hb' : Tame b') {M : ℤ} (he : ∀ i ≤ M, b i = b' i) (n : ℕ) :
    ∀ l : ℤ, 0 ≤ l → l + n ≤ M → Kernel.K C b v n l = Kernel.K C b' v n l := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro l hl hM
    match n with
    | 0 =>
      rw [Kernel.K, Kernel.K, hv.omega C hb hb' he hl (by omega)]
    | 1 =>
      rw [Kernel.K, Kernel.K, hv.y C hb hb' he hl (by omega) (by omega),
        hv.omega C hb hb' he (by omega) (by omega)]
    | n + 2 =>
      rw [Kernel.K, Kernel.K, hv.y C hb hb' he hl (by omega) (by omega),
        ih (n + 1) (by omega) (l + 1) (by omega) (by push_cast at hM ⊢; omega)]
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      have := Finset.mem_range.mp hi
      rw [ih (min i n) (by omega) (l + 2) (by omega) (by push_cast at hM ⊢; omega),
        ih (n - i) (by omega) (l + 2 + i) (by omega) (by push_cast [Nat.cast_sub (by omega : i ≤ n)] at hM ⊢; omega)]

theorem W_local {H : Type*} [Group H] (C : Conn H) {b b' : ℤ → H} {v : ℤ → ℝ} (hv : OpenCuts v)
    (hb : Tame b) (hb' : Tame b') {M : ℤ} (he : ∀ i ≤ M, b i = b' i) (n : ℕ) (l : ℤ)
    (hl : 0 ≤ l) (hM : l + n ≤ M) : Kernel.W C b v n l = Kernel.W C b' v n l := by
  match n with
  | 0 => rfl
  | n + 1 =>
    rw [Kernel.W, Kernel.W, K_local C hv hb hb' he n (l + 1) (by omega) (by push_cast at hM; omega)]

namespace Setting

variable {G : Type*} [Group G] {X Gh 𝒟 : Type*} [MulAction G X] [Monoid Gh] [MeasurableSpace Gh]
  [NormedRing 𝒟] [NormedAlgebra ℝ 𝒟] [CompleteSpace 𝒟] (S : Setting G X Gh 𝒟)

theorem ev_gen_h : S.ev (gen .h) = fun _ _ => 1 := by
  rw [ev_gen]
  funext L w
  simp only [evList, letterForm, concat, letterLen, letterPar, listLen, List.map_nil,
    List.sum_nil, zero_mul, pow_zero, one_smul, one_mul]
  exact pull_one' _ _

theorem ev_gen_y : S.ev (gen .y) = fun L w => S.C.y (S.lift (trunc 1 L)) 0 1 w := by
  rw [ev_gen]
  funext L w
  simp only [evList, letterForm, concat, letterLen, letterPar, listLen, List.map_nil,
    List.sum_nil, zero_mul, pow_zero, one_smul]
  rw [pull_one', mul_one]

theorem ev_gen_o : S.ev (gen .o) = fun L w => S.C.omega (S.lift (trunc 0 L)) 0 w := by
  rw [ev_gen]
  funext L w
  simp only [evList, letterForm, concat, letterLen, letterPar, listLen, List.map_nil,
    List.sum_nil, zero_mul, pow_zero, one_smul]
  rw [pull_one', mul_one]

theorem tame_trunc {L : ℤ → X} (hL : Tame (S.lift L)) (M : ℕ) : Tame (S.lift (trunc M L)) :=
  tame_past hL M

theorem step_h (F : Form X ℝ) (l : ℕ) (L : ℤ → X) (w : ℤ → ℝ) :
    pull (Reidx.shift l) (concat 1 (S.ev (gen .h)) F (drop l L)) w =
      pull (Reidx.shift (l + 1 : ℕ)) (F (drop (l + 1) L)) w := by
  rw [ev_gen_h]
  have e : concat 1 (fun _ _ => (1 : Gr ℝ)) F (drop l L) =
      fun w' => pull (Reidx.shift 1) (F (drop 1 (drop l L))) w' := by
    funext w'; simp only [concat, one_mul, Nat.cast_one]
  rw [e, pull_shift_pull, drop_drop]
  push_cast
  rfl

theorem step_y {w : ℤ → ℝ} (hw : OpenCuts w) {L : ℤ → X} (hL : Tame (S.lift L))
    (F : Form X ℝ) (l : ℕ) :
    pull (Reidx.shift l) (concat 1 (S.ev (gen .y)) F (drop l L)) w =
      S.C.y (S.lift L) l (l + 1) w * pull (Reidx.shift (l + 1 : ℕ)) (F (drop (l + 1) L)) w := by
  rw [ev_gen_y]
  have e : concat 1 (fun L w => S.C.y (S.lift (trunc 1 L)) 0 1 w) F (drop l L) =
      fun w' => S.C.y (S.lift (trunc 1 (trunc 1 (drop l L)))) 0 1 w' *
        pull (Reidx.shift 1) (F (drop 1 (drop l L))) w' := by
    funext w'; simp only [concat, Nat.cast_one]
  rw [e, pull_shift_mul, pull_shift_pull, drop_drop]
  congr 1
  · have hB : S.lift (trunc 1 (trunc 1 (drop l L))) =
        fun i => 1 * past (S.lift L) ((l : ℤ) + 1) (i + l) := by
      funext i
      simp only [lift, trunc, drop, past, one_mul, Function.comp]
      congr 2
      omega
    rw [hB, congrFun ((S.C.shift_compatible (tame_past hL ((l : ℤ) + 1)) l 1).y 0 1) w]
    simp only [Reidx.shift_apply, zero_add]
    rw [add_comm 1 (l : ℤ)]
    exact hw.y S.C (tame_past hL _) hL (fun i hi => congrArg (S.lift L) (min_eq_left hi))
      (by positivity) (by omega) le_rfl

theorem ev_k0 {w : ℤ → ℝ} (hw : OpenCuts w) {L : ℤ → X} (hL : Tame (S.lift L)) (l : ℕ) :
    pull (Reidx.shift l) (S.ev (Ser.k 0) (drop l L)) w = Kernel.K S.C (S.lift L) w 0 l := by
  have hk : S.ev (Ser.k 0) = S.ev (gen .o) - S.ev 1 := by
    rw [show Ser.k 0 = gen .o - 1 by simp [Ser.k]]
    exact map_sub S.evHom _ _
  rw [hk, ev_gen_o, ev_one, Pi.sub_apply, pull_sub', pull_one', Kernel.K]
  congr 1
  have hB : S.lift (trunc 0 (drop l L)) = fun i => 1 * past (S.lift L) (l : ℤ) (i + l) := by
    funext i
    simp only [lift, trunc, drop, past, one_mul, Function.comp]
    congr 2
    omega
  rw [hB, congrFun ((S.C.shift_compatible (tame_past hL (l : ℤ)) l 1).omega 0) w]
  simp only [Reidx.shift_apply, zero_add]
  exact hw.omega S.C (tame_past hL _) hL (fun i hi => congrArg (S.lift L) (min_eq_left hi))
    (by positivity) le_rfl

theorem pull_concat (m l : ℕ) (A B : Form X ℝ) (L : ℤ → X) (w : ℤ → ℝ) :
    pull (Reidx.shift l) (concat m A B (drop l L)) w =
      pull (Reidx.shift l) (A (drop l (trunc (l + m) L))) w *
        pull (Reidx.shift (l + m : ℕ)) (B (drop (l + m) L)) w := by
  have e : concat m A B (drop l L) =
      fun w' => A (trunc m (drop l L)) w' * pull (Reidx.shift m) (B (drop m (drop l L))) w' := rfl
  rw [e, pull_shift_mul, pull_shift_pull, drop_drop, trunc_drop]
  push_cast
  rfl

theorem ev_k (n : ℕ) : ∀ (l : ℕ) (L : ℤ → X) (w : ℤ → ℝ), OpenCuts w → Tame (S.lift L) →
    pull (Reidx.shift l) (S.ev (Ser.k n) (drop l L)) w = Kernel.K S.C (S.lift L) w n l := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro l L w hw hL
    match n with
    | 0 => exact S.ev_k0 hw hL l
    | 1 =>
      have hk : Ser.k 1 = gen .y * Ser.k 0 := by simp [Ser.k]
      rw [hk, S.ev_mul_shape (shape_gen .y) (len_k 0)]
      simp only [letterLen, letterPar, mul_zero, pow_zero, one_smul]
      rw [S.step_y hw hL, ih 0 (by omega) (l + 1) L w hw hL, Kernel.K, Kernel.K]
      push_cast
      rfl
    | n + 2 =>
      have hk : Ser.k (n + 2) = gen .y * Ser.k (n + 1) + gen .h * (gen .h *
          ∑ i ∈ Finset.range (n + 1), Ser.k (min i n) * Ser.k (n - i)) := by
        rw [Ser.k, mul_assoc]
      have hX : S.ev (∑ i ∈ Finset.range (n + 1), Ser.k (min i n) * Ser.k (n - i)) =
          ∑ i ∈ Finset.range (n + 1), concat (min i n) (S.ev (Ser.k (min i n))) (S.ev (Ser.k (n - i))) := by
        rw [show S.ev = S.evHom from rfl, map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [show S.evHom = S.ev from rfl, S.ev_mul_shape (shape_k _) (len_k _), mul_zero, pow_zero,
          one_smul]
      rw [hk, S.ev_add, S.ev_mul_shape (shape_gen .y) (len_k _),
        S.ev_mul_shape (shape_gen .h) (len_h_mul (len_sum n)),
        S.ev_mul_shape (shape_gen .h) (len_sum n), hX]
      simp only [letterLen, letterPar, mul_zero, pow_zero, one_smul, mul_one]
      rw [Pi.add_apply, pull_add', S.step_y hw hL, ih (n + 1) (by omega) (l + 1) L w hw hL,
        Pi.smul_apply, pull_zsmul', concat_smul_right, Pi.smul_apply, pull_zsmul', S.step_h,
        S.step_h, Finset.sum_apply, pull_sum']
      have hterm : ∀ i ∈ Finset.range (n + 1),
          pull (Reidx.shift (l + 1 + 1 : ℕ)) (concat (min i n) (S.ev (Ser.k (min i n)))
            (S.ev (Ser.k (n - i))) (drop (l + 1 + 1) L)) w =
          Kernel.K S.C (S.lift L) w (min i n) ((l : ℤ) + 2) *
            Kernel.K S.C (S.lift L) w (n - i) ((l : ℤ) + 2 + i) := by
        intro i hi
        have hi' := Finset.mem_range.mp hi
        rw [pull_concat, ih (min i n) (by omega) _ _ w hw (S.tame_trunc hL _),
          ih (n - i) (by omega) _ L w hw hL,
          K_local S.C hw (S.tame_trunc hL _) hL (M := ((l + 1 + 1 + min i n : ℕ) : ℤ))
            (fun j hj => congrArg (S.lift L) (min_eq_left hj)) (min i n) _ (by positivity)
            (by push_cast; omega), min_eq_left (by omega : i ≤ n)]
        push_cast
        ring_nf
      rw [Finset.sum_congr rfl hterm, Kernel.K]
      push_cast
      rw [smul_smul, ← pow_add, show n + 1 + n = 2 * n + 1 by ring, pow_succ, pow_mul, neg_one_sq,
        one_pow, one_mul, neg_one_smul, sub_eq_add_neg]

theorem coeffW_eq (m l : ℕ) (L : ℤ → X) {w : ℤ → ℝ} (hw : OpenCuts w) (hL : Tame (S.lift L)) :
    pull (Reidx.shift l) (S.coeffW m (drop l L)) w = Kernel.W S.C (S.lift L) w m l := by
  match m with
  | 0 =>
    have h0 : S.coeffW 0 = 0 := by rw [coeffW, Ser.w, ev_zero]
    rw [h0, Kernel.W]
    simp [pull]
  | n + 1 =>
    rw [coeffW, Ser.w, S.ev_mul_shape (shape_gen .h) (len_k n)]
    simp only [letterLen, letterPar, mul_one]
    rw [Pi.smul_apply, pull_zsmul', S.step_h, S.ev_k n (l + 1) L w hw hL, Kernel.W]
    push_cast
    rfl

theorem coeffW_zero_eq (j : ℕ) (L : ℤ → X) {w : ℤ → ℝ} (hw : OpenCuts w) (hL : Tame (S.lift L)) :
    S.coeffW j L w = Kernel.W S.C (S.lift L) w j 0 := by
  have h := S.coeffW_eq j 0 L hw hL
  rwa [Nat.cast_zero, pull_shift_zero, drop_zero] at h

theorem concat_coeffW_eq (i j : ℕ) (L : ℤ → X) {w : ℤ → ℝ} (hw : OpenCuts w) (hL : Tame (S.lift L)) :
    concat i (S.coeffW i) (S.coeffW j) L w =
      Kernel.W S.C (S.lift L) w i 0 * Kernel.W S.C (S.lift L) w j i := by
  have h := pull_concat i 0 (S.coeffW i) (S.coeffW j) L w
  rw [S.coeffW_eq i 0 _ hw (S.tame_trunc hL _), S.coeffW_eq j (0 + i) L hw hL, Nat.cast_zero,
    pull_shift_zero, drop_zero] at h
  rw [h, W_local S.C hw (S.tame_trunc hL _) hL (M := ((0 + i : ℕ) : ℤ))
    (fun k hk => congrArg (S.lift L) (min_eq_left hk)) i _ le_rfl (by push_cast; omega)]
  push_cast
  rw [zero_add]

theorem coeffC_eq (m : ℕ) (L : ℤ → X) {w : ℤ → ℝ} (hw : OpenCuts w) (hL : Tame (S.lift L)) :
    S.coeffC Kernel.cut m L w = -Kernel.R S.C (S.lift L) w m 0 := by
  simp only [coeffC, Kernel.R, neg_neg]
  rw [S.coeffW_zero_eq m L hw hL]
  congr 1
  · congr 2
    simp only [dchiT, Kernel.dcut, Kernel.len, zero_add]
  · symm
    refine (Finset.sum_subset (s₁ := Finset.Ioo 0 m) (fun i hi => by
      simp only [Finset.mem_Ioo] at hi; exact Finset.mem_range.mpr (by omega)) ?_).symm.trans ?_
    · intro i hi hni
      have hi' := Finset.mem_range.mp hi
      simp only [Finset.mem_Ioo, not_and_or, not_lt] at hni
      have hz : Kernel.W S.C (S.lift L) w i 0 * Kernel.W S.C (S.lift L) w (m - i) (0 + i) = 0 := by
        rcases hni with h | h
        · rw [show i = 0 by omega, Kernel.W, zero_mul]
        · rw [show m - i = 0 by omega, Kernel.W, mul_zero]
      rw [hz, smul_zero, smul_zero]
    · refine Finset.sum_congr rfl fun i hi => ?_
      have hi' := Finset.mem_Ioo.mp hi
      rw [S.concat_coeffW_eq i (m - i) L hw hL]
      simp only [Kernel.len, chiT, zero_add]
      congr 4
      push_cast [Nat.cast_sub hi'.2.le]
      ring_nf

end Setting

end Bost.Index
