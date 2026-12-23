module

public import Bost.Index.Paths
public import Bost.Index.WordExpansion

@[expose] public section

noncomputable section
open Function

namespace Bost.Index

open Bost.An Bost.An.Gr Word

section Labels

variable {X : Type*}

def trunc (m : ℕ) (L : ℤ → X) : ℤ → X := fun i => L (min i m)

def drop (m : ℕ) (L : ℤ → X) : ℤ → X := fun i => L (i + m)

def concat {A : Type*} [NormedRing A] (m : ℕ) (a a' : (ℤ → X) → (ℤ → ℝ) → Gr A) :
    (ℤ → X) → (ℤ → ℝ) → Gr A :=
  fun L w => a (trunc m L) w * pull (Reidx.shift m) (a' (drop m L)) w

theorem trunc_trunc {i m : ℕ} (h : i ≤ m) (L : ℤ → X) : trunc i (trunc m L) = trunc i L := by
  funext k; simp only [trunc]; congr 1; omega

theorem drop_trunc {i m : ℕ} (h : i ≤ m) (L : ℤ → X) :
    drop i (trunc m L) = trunc (m - i) (drop i L) := by
  funext k; simp only [trunc, drop]; congr 1; push_cast [Nat.cast_sub h]; omega

theorem drop_drop (i j : ℕ) (L : ℤ → X) : drop j (drop i L) = drop (i + j) L := by
  funext k; simp only [drop]; congr 1; push_cast; ring

theorem drop_zero (L : ℤ → X) : drop 0 L = L := by funext k; simp [drop]

variable {A : Type*} [NormedRing A]

theorem pull_shift_mul (m : ℤ) (F H : (ℤ → ℝ) → Gr A) (w : ℤ → ℝ) :
    pull (Reidx.shift m) (fun w' => F w' * H w') w =
      pull (Reidx.shift m) F w * pull (Reidx.shift m) H w := by
  simp only [pull, map_mul]

theorem pull_shift_zsmul (m : ℤ) (c : ℤ) (F : (ℤ → ℝ) → Gr A) (w : ℤ → ℝ) :
    pull (Reidx.shift m) (fun w' => c • F w') w = c • pull (Reidx.shift m) F w := by
  simp only [pull, map_zsmul]

theorem pull_shift_pull (i j : ℤ) (F : (ℤ → ℝ) → Gr A) (w : ℤ → ℝ) :
    pull (Reidx.shift i) (pull (Reidx.shift j) F) w = pull (Reidx.shift (i + j)) F w := by
  ext K
  simp only [pull, push_shift_apply, Finset.image_image]
  have h1 : ((w ∘ Reidx.shift i) ∘ Reidx.shift j) = w ∘ Reidx.shift (i + j) := by
    funext k; simp only [Function.comp, Reidx.shift_apply]; congr 1; ring
  have h2 : ((fun x => x - j) ∘ fun x => x - i) = fun x => x - (i + j) := by
    funext k; simp only [Function.comp]; ring
  rw [h1, h2]

theorem pull_shift_zero (F : (ℤ → ℝ) → Gr A) (w : ℤ → ℝ) : pull (Reidx.shift 0) F w = F w := by
  ext K
  simp only [pull, push_shift_apply, sub_zero, Finset.image_id']
  congr 2
  exact funext fun k => by simp [Reidx.shift]

theorem concat_assoc (i j : ℕ) (a b c : (ℤ → X) → (ℤ → ℝ) → Gr A) :
    concat i a (concat j b c) = concat (i + j) (concat i a b) c := by
  funext L w
  have e : concat j b c (drop i L) = fun w' =>
      b (trunc j (drop i L)) w' * pull (Reidx.shift j) (c (drop j (drop i L))) w' := rfl
  simp only [concat]
  rw [e, pull_shift_mul, pull_shift_pull, trunc_trunc (Nat.le_add_right i j),
    drop_trunc (Nat.le_add_right i j), Nat.add_sub_cancel_left, drop_drop, mul_assoc]
  push_cast
  rfl

theorem concat_zsmul (m : ℕ) (c : ℤ) (a b : (ℤ → X) → (ℤ → ℝ) → Gr A) :
    concat m a (fun L w => c • b L w) = fun L w => c • concat m a b L w := by
  funext L w
  simp only [concat]
  rw [pull_shift_zsmul, mul_smul_comm]

theorem concat_zsmul_left (m : ℕ) (c : ℤ) (a b : (ℤ → X) → (ℤ → ℝ) → Gr A) :
    concat m (fun L w => c • a L w) b = fun L w => c • concat m a b L w := by
  funext L w
  simp only [concat, smul_mul_assoc]

theorem concat_add_left (m : ℕ) (a a' b : (ℤ → X) → (ℤ → ℝ) → Gr A) :
    concat m (a + a') b = concat m a b + concat m a' b := by
  funext L w
  simp only [concat, Pi.add_apply, add_mul]

theorem concat_add_right (m : ℕ) (a b b' : (ℤ → X) → (ℤ → ℝ) → Gr A) :
    concat m a (b + b') = concat m a b + concat m a b' := by
  funext L w
  simp only [concat, Pi.add_apply, pull, map_add, mul_add]

theorem concat_zero_left (m : ℕ) (b : (ℤ → X) → (ℤ → ℝ) → Gr A) : concat m 0 b = 0 := by
  funext L w
  simp only [concat, Pi.zero_apply, zero_mul]

theorem concat_zero_right (m : ℕ) (a : (ℤ → X) → (ℤ → ℝ) → Gr A) : concat m a 0 = 0 := by
  funext L w
  simp only [concat, Pi.zero_apply, pull, map_zero, mul_zero]

theorem pull_shift_smul (k : ℤ) (c : (ℤ → ℝ) → ℝ) (F : (ℤ → ℝ) → Gr ℝ) (w : ℤ → ℝ) :
    pull (Reidx.shift k) (fun w' => c w' • F w') w =
      c (w ∘ Reidx.shift k) • pull (Reidx.shift k) F w := by
  ext K
  simp only [pull, push_apply, Gr.smul_apply, Finset.smul_sum]

theorem concat_one (a : (ℤ → X) → (ℤ → ℝ) → Gr A) : concat 0 (fun _ _ => 1) a = a := by
  funext L w
  simp only [concat, one_mul, Nat.cast_zero, pull_shift_zero, drop_zero]

end Labels

def letterLen : Letter → ℕ
  | .o => 0
  | _ => 1

def letterPar : Letter → ℕ
  | .h => 1
  | _ => 0

def listLen (u : List Letter) : ℕ := (u.map letterLen).sum

def listPar (u : List Letter) : ℕ := (u.map letterPar).sum

structure Cutoff (χ : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ (⊤ : ℕ∞) χ
  one : ∀ t ≤ 2, χ t = 1
  zero : ∀ t, 3 ≤ t → χ t = 0
  nonneg : ∀ t, 0 ≤ χ t
  le_one : ∀ t, χ t ≤ 1

theorem exists_cutoff : ∃ χ, Cutoff χ :=
  ⟨fun t => Real.smoothTransition (3 - t),
    { smooth := Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)
      one := fun t ht => Real.smoothTransition.one_of_one_le (by linarith)
      zero := fun t ht => Real.smoothTransition.zero_of_nonpos (by linarith)
      nonneg := fun t => Real.smoothTransition.nonneg _
      le_one := fun t => Real.smoothTransition.le_one _ }⟩

def chiT (χ : ℝ → ℝ) (m : ℕ) (w : ℤ → ℝ) : ℝ := χ (w m - w 0)

def dchiT (χ : ℝ → ℝ) (m : ℕ) (w : ℤ → ℝ) : Gr ℝ := deriv χ (w m - w 0) • (dv (m : ℤ) - dv 0)

theorem dchiT_eq_zero {χ : ℝ → ℝ} {m : ℕ} {w : ℤ → ℝ}
    (hχ : ∀ᶠ t in nhds (w m - w 0), χ t = χ (w m - w 0)) : dchiT χ m w = 0 := by
  have h : deriv χ (w m - w 0) = 0 := by
    rw [Filter.EventuallyEq.deriv_eq (f := fun _ => χ (w m - w 0)) hχ, deriv_const]
  rw [dchiT, h, zero_smul]

theorem oneForm_ite (j : ℤ) : oneForm (fun i => if j = i then (1 : ℝ) else 0) = dv j := by
  ext I
  rw [oneForm_apply, dv_apply]
  by_cases hI : I = {j}
  · subst hI; simp
  · simp only [hI, ite_false]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases h : I = {i}
    · have hji : j ≠ i := by rintro rfl; exact hI h
      simp [h, hji]
    · simp [h]

theorem d_chiT {χ : ℝ → ℝ} (hχ : Differentiable ℝ χ) (m : ℕ) (w : ℤ → ℝ) :
    d (fun w' => scalar (chiT χ m w')) w = dchiT χ m w := by
  rw [d_scalar]
  have hp (i : ℤ) : pd i (chiT χ m) w =
      deriv χ (w m - w 0) * ((if (m : ℤ) = i then 1 else 0) - (if (0 : ℤ) = i then 1 else 0)) := by
    have hg : HasDerivAt (fun t => Function.update w i t m - Function.update w i t 0)
        ((if (m : ℤ) = i then 1 else 0) - (if (0 : ℤ) = i then 1 else 0)) (w i) := by
      simp only [Function.update_apply]
      by_cases h1 : (m : ℤ) = i <;> by_cases h2 : (0 : ℤ) = i <;>
        simp only [h1, h2, ite_true, ite_false] <;>
        first
        | exact (hasDerivAt_id _).sub (hasDerivAt_id _)
        | exact (hasDerivAt_id _).sub (hasDerivAt_const _ _)
        | exact (hasDerivAt_const _ _).sub (hasDerivAt_id _)
        | exact (hasDerivAt_const _ _).sub (hasDerivAt_const _ _)
    have he : Function.update w i (w i) m - Function.update w i (w i) 0 = w m - w 0 := by
      rw [Function.update_eq_self]
    have h2 : HasDerivAt χ (deriv χ (w m - w 0))
        (Function.update w i (w i) m - Function.update w i (w i) 0) := by
      rw [he]; exact (hχ _).hasDerivAt
    exact (h2.comp (w i) hg).deriv
  simp only [hp]
  rw [dchiT, show (fun i => deriv χ (w m - w 0) *
      ((if (m : ℤ) = i then (1 : ℝ) else 0) - if (0 : ℤ) = i then 1 else 0)) =
      fun i => deriv χ (w m - w 0) • ((if (m : ℤ) = i then (1 : ℝ) else 0) - if (0 : ℤ) = i then 1 else 0)
      from rfl, oneForm_smul, oneForm_sub, oneForm_ite, oneForm_ite]

theorem Cutoff.eventually_const {χ : ℝ → ℝ} (hχ : Cutoff χ) {T : ℝ} (hT : T < 2 ∨ 6 < T) :
    ∀ᶠ t in nhds T, χ t = χ T := by
  rcases hT with hT | hT
  · filter_upwards [Iio_mem_nhds hT] with t ht
    rw [hχ.one t (le_of_lt ht), hχ.one T hT.le]
  · filter_upwards [Ioi_mem_nhds (show (3 : ℝ) < T by linarith)] with t ht
    rw [hχ.zero t (le_of_lt ht), hχ.zero T (by linarith)]

def cut (χ : ℝ → ℝ) (m : ℕ) {X : Type*} (a : (ℤ → X) → (ℤ → ℝ) → Gr ℝ) :
    (ℤ → X) → (ℤ → ℝ) → Gr ℝ :=
  fun L w => chiT χ m w • a L w

theorem concat_cut (χ : ℝ → ℝ) (i j : ℕ) {X : Type*} (a b : (ℤ → X) → (ℤ → ℝ) → Gr ℝ)
    (L : ℤ → X) (w : ℤ → ℝ) :
    concat i (cut χ i a) (cut χ j b) L w =
      (χ (w i - w 0) * χ (w ((i + j : ℕ) : ℤ) - w i)) • concat i a b L w := by
  have e : cut χ j b (drop i L) = fun w' => chiT χ j w' • b (drop i L) w' := rfl
  simp only [concat, cut]
  rw [e, pull_shift_smul, smul_mul_smul_comm]
  congr 2
  simp only [chiT, Function.comp, Reidx.shift_apply, zero_add]
  push_cast
  ring_nf

def Shape (p r : ℕ) (ω : FreeMonoid Letter) : Prop := cnt .h ω + cnt .y ω = p ∧ cnt .h ω % 2 = r

namespace Setting

variable {G : Type*} [Group G] {X Gh 𝒟 : Type*} [MulAction G X] [Monoid Gh] [MeasurableSpace Gh]
  [NormedRing 𝒟] [NormedAlgebra ℝ 𝒟] [CompleteSpace 𝒟] (S : Setting G X Gh 𝒟)

def letterForm : Letter → Form X ℝ
  | .h => fun _ _ => 1
  | .y => fun L w => S.C.y (S.lift L) 0 1 w
  | .o => fun L w => S.C.omega (S.lift L) 0 w

def evList : List Letter → Form X ℝ
  | [] => fun _ _ => 1
  | l :: u => fun L w =>
      ((-1 : ℤ) ^ (listLen u * letterPar l)) • concat (letterLen l) (S.letterForm l) (evList u) L w

def ev (a : Word) : Form X ℝ := fun L w =>
  MonoidAlgebra.coeff (FreeAlgebra.equivMonoidAlgebraFreeMonoid a) |>.sum fun u c =>
    c • S.evList (FreeMonoid.toList u) L w

theorem listLen_append (u v : List Letter) : listLen (u ++ v) = listLen u + listLen v := by
  simp [listLen]

theorem listPar_cons (l : Letter) (u : List Letter) : listPar (l :: u) = letterPar l + listPar u := by
  simp [listPar]

theorem listLen_cons (l : Letter) (u : List Letter) : listLen (l :: u) = letterLen l + listLen u := by
  simp [listLen]

theorem evList_append (u v : List Letter) :
    S.evList (u ++ v) = fun L w =>
      ((-1 : ℤ) ^ (listLen v * listPar u)) • concat (listLen u) (S.evList u) (S.evList v) L w := by
  induction u with
  | nil =>
    funext L w
    have e : S.evList [] = fun _ _ => 1 := rfl
    rw [List.nil_append, e]
    simp only [listPar, listLen, List.map_nil, List.sum_nil, mul_zero, pow_zero, one_smul,
      concat_one]
  | cons l u ih =>
    funext L w
    have e1 : S.evList (l :: u ++ v) L w = ((-1 : ℤ) ^ (listLen (u ++ v) * letterPar l)) •
        concat (letterLen l) (S.letterForm l) (S.evList (u ++ v)) L w := rfl
    have e2 : S.evList (l :: u) = fun L w => ((-1 : ℤ) ^ (listLen u * letterPar l)) •
        concat (letterLen l) (S.letterForm l) (S.evList u) L w := rfl
    rw [e1, ih, e2]
    simp only [concat_zsmul, concat_zsmul_left, smul_smul, ← pow_add]
    rw [concat_assoc, listLen_cons, listPar_cons, listLen_append]
    congr 2
    ring

theorem listLen_eq (u : List Letter) : listLen u = u.count .h + u.count .y := by
  induction u with
  | nil => simp [listLen]
  | cons l u ih =>
    rw [listLen_cons, ih]
    cases l <;> simp [letterLen] <;> omega

theorem listPar_eq (u : List Letter) : listPar u = u.count .h := by
  induction u with
  | nil => simp [listPar]
  | cons l u ih =>
    rw [listPar_cons, ih]
    cases l <;> simp [letterPar]
    omega

theorem equiv_gen (l : Letter) :
    FreeAlgebra.equivMonoidAlgebraFreeMonoid (gen l) =
      MonoidAlgebra.single (FreeMonoid.of l) (1 : ℤ) := by
  simp [FreeAlgebra.equivMonoidAlgebraFreeMonoid, gen]

theorem equiv_wordOf (ω : FreeMonoid Letter) :
    FreeAlgebra.equivMonoidAlgebraFreeMonoid (wordOf ω) = MonoidAlgebra.single ω (1 : ℤ) := by
  refine FreeMonoid.inductionOn' ω ?_ ?_
  · rw [wordOf_one, map_one]; rfl
  · intro l ω ih
    rw [wordOf_mul, wordOf_of, map_mul, ih, equiv_gen, MonoidAlgebra.single_mul_single, one_mul]

theorem ev_wordOf (ω : FreeMonoid Letter) : S.ev (wordOf ω) = S.evList ω.toList := by
  funext L w
  simp only [ev, equiv_wordOf, MonoidAlgebra.coeff_single]
  rw [Finsupp.sum_single_index (by simp), one_smul]

theorem ev_add (a b : Word) : S.ev (a + b) = S.ev a + S.ev b := by
  funext L w
  simp only [ev, map_add, MonoidAlgebra.coeff_add, Pi.add_apply]
  exact Finsupp.sum_add_index' (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)

theorem ev_zsmul (c : ℤ) (a : Word) : S.ev (c • a) = c • S.ev a := by
  funext L w
  simp only [ev, map_zsmul, MonoidAlgebra.coeff_smul, Pi.smul_apply]
  rw [Finsupp.sum_smul_index' (by simp), Finsupp.smul_sum]
  simp only [smul_eq_mul, mul_smul]

theorem ev_zero : S.ev 0 = 0 := by
  funext L w
  simp [ev]

theorem ev_list (Lst : List (ℤ × FreeMonoid Letter)) :
    S.ev (Lst.map fun q => q.1 • wordOf q.2).sum =
      (Lst.map fun q => q.1 • S.evList q.2.toList).sum := by
  induction Lst with
  | nil => simp [ev_zero]
  | cons q Lst ih => simp only [List.map_cons, List.sum_cons, ev_add, ev_zsmul, ev_wordOf, ih]

theorem concat_smul_right (m : ℕ) (c : ℤ) (a b : Form X ℝ) :
    concat m a (c • b) = c • concat m a b :=
  concat_zsmul m c a b

theorem concat_smul_left (m : ℕ) (c : ℤ) (a b : Form X ℝ) :
    concat m (c • a) b = c • concat m a b :=
  concat_zsmul_left m c a b

theorem neg_one_pow_mod (q n : ℕ) : (-1 : ℤ) ^ (q * n) = (-1) ^ (q * (n % 2)) := by
  conv_lhs => rw [← Nat.mod_add_div n 2]
  rw [mul_add, pow_add, show q * (2 * (n / 2)) = 2 * (q * (n / 2)) by ring, pow_mul (-1 : ℤ) 2,
    neg_one_sq, one_pow, mul_one]

theorem ev_row {p q r : ℕ} (qa : ℤ × FreeMonoid Letter) (Lb : List (ℤ × FreeMonoid Letter))
    (ha : Shape p r qa.2) (hb : ∀ qb ∈ Lb, cnt .h qb.2 + cnt .y qb.2 = q) :
    ((Lb.map fun qb => (qa.1 * qb.1, qa.2 * qb.2)).map fun r => r.1 • S.evList r.2.toList).sum =
      (-1 : ℤ) ^ (q * r) • qa.1 • concat p (S.evList qa.2.toList)
        (Lb.map fun qb => qb.1 • S.evList qb.2.toList).sum := by
  induction Lb with
  | nil => simp [concat_zero_right]
  | cons qb Lb ih =>
    simp only [List.map_cons, List.sum_cons, concat_add_right, concat_smul_right, smul_add]
    rw [ih fun r hr => hb r (List.mem_cons_of_mem _ hr)]
    congr 1
    have hq := hb qb (List.mem_cons_self ..)
    rw [FreeMonoid.toList_mul, evList_append]
    have h1 : listLen qb.2.toList = q := by rw [listLen_eq]; exact hq
    have h2 : listLen qa.2.toList = p := by rw [listLen_eq]; exact ha.1
    have h3 : listPar qa.2.toList % 2 = r := by rw [listPar_eq]; exact ha.2
    rw [h1, h2, neg_one_pow_mod, h3]
    funext L w
    simp only [Pi.smul_apply, smul_smul]
    congr 1
    ring

theorem ev_mul_shape {a b : Word} {p q r B B' : ℕ} (ha : Expands a B (Shape p r))
    (hb : Expands b B' (fun ω => cnt .h ω + cnt .y ω = q)) :
    S.ev (a * b) = (-1 : ℤ) ^ (q * r) • concat p (S.ev a) (S.ev b) := by
  obtain ⟨La, rfl, -, hLa⟩ := ha
  obtain ⟨Lb, rfl, -, hLb⟩ := hb
  rw [← Expands.sum_prodList, ev_list, ev_list, ev_list]
  induction La with
  | nil => simp [Expands.prodList, concat_zero_left]
  | cons qa La ih =>
    rw [Expands.prodList, List.flatMap_cons, List.map_append, List.sum_append, ← Expands.prodList,
      ih fun r hr => hLa r (List.mem_cons_of_mem _ hr), ev_row S qa Lb (hLa qa (List.mem_cons_self ..)) hLb]
    simp only [List.map_cons, List.sum_cons, concat_add_left, concat_smul_left, smul_add]

theorem ev_mul {a b : Word} {p q B B' : ℕ} (ha : Expands a B (WShape p))
    (hb : Expands b B' (fun ω => cnt .h ω + cnt .y ω = q)) :
    S.ev (a * b) = (-1 : ℤ) ^ q • concat p (S.ev a) (S.ev b) := by
  rw [S.ev_mul_shape (ha.mono le_rfl fun ω hω => ⟨hω.1, Nat.odd_iff.mp hω.2.2⟩) hb, mul_one]

def coeffW (m : ℕ) : Form X ℝ := S.ev (Ser.w m)

def evHom : Word →+ Form X ℝ where
  toFun := S.ev
  map_zero' := S.ev_zero
  map_add' := S.ev_add

theorem ev_one : S.ev 1 = fun _ _ => 1 := by
  rw [← wordOf_one, ev_wordOf]
  rfl

theorem ev_gen (l : Letter) : S.ev (gen l) = S.evList [l] := by
  rw [← wordOf_of, ev_wordOf]
  rfl

theorem ev_identity (n : ℕ) :
    (if n = 0 then S.ev (gen .o) - (fun _ _ => 1) else 0) +
      (S.ev (d₀ (Ser.w n)) + S.ev (d₁ (Ser.w (n + 1)))) +
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
        (-1 : ℤ) ^ p.2 • concat p.1 (S.coeffW p.1) (S.coeffW p.2) = 0 := by
  have h := congrArg S.evHom (Ser.identity n)
  rw [map_add, map_add, map_add, map_sum, map_zero] at h
  have e1 : S.evHom (if n = 0 then gen .o - 1 else 0) =
      (if n = 0 then S.ev (gen .o) - (fun _ _ => 1) else 0) := by
    split_ifs
    · rw [map_sub, ← S.ev_one]; rfl
    · exact map_zero _
  have e2 : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal n, S.evHom (Ser.w p.1 * Ser.w p.2) =
      (-1 : ℤ) ^ p.2 • concat p.1 (S.coeffW p.1) (S.coeffW p.2) := fun p _ =>
    S.ev_mul (w_expands p.1) ((w_expands p.2).mono le_rfl fun ω hω => hω.1)
  rw [e1, Finset.sum_congr rfl e2] at h
  exact h

def coeffC (χ : ℝ → ℝ) (m : ℕ) : Form X ℝ := fun L w =>
  ((-1 : ℤ) ^ m) • (dchiT χ m w * S.coeffW m L w) +
    ∑ i ∈ Finset.Ioo 0 m, ((-1 : ℤ) ^ (m - i)) •
      ((χ (w i - w 0) * χ (w m - w i) - chiT χ m w) • concat i (S.coeffW i) (S.coeffW (m - i)) L w)

theorem coeffC_eq_zero {χ : ℝ → ℝ} (hχ : Cutoff χ) (m : ℕ) (L : ℤ → X) {w : ℤ → ℝ}
    (hw : ∀ i ∈ Finset.Ioo 0 m, w 0 ≤ w i ∧ w i ≤ w m)
    (hT : w m - w 0 < 2 ∨ 6 < w m - w 0) : S.coeffC χ m L w = 0 := by
  rw [coeffC, dchiT_eq_zero (hχ.eventually_const hT), zero_mul, smul_zero, zero_add]
  refine Finset.sum_eq_zero fun i hi => ?_
  have hc : χ (w i - w 0) * χ (w m - w i) - chiT χ m w = 0 := by
    obtain ⟨h0, hm⟩ := hw i hi
    rw [chiT]
    rcases hT with hT | hT
    · rw [hχ.one _ (by linarith), hχ.one _ (by linarith), hχ.one _ hT.le]; ring
    · rw [hχ.zero _ (by linarith : (3 : ℝ) ≤ w m - w 0)]
      rcases le_total 3 (w i - w 0) with h | h
      · rw [hχ.zero _ h]; ring
      · rw [hχ.zero (w m - w i) (by linarith)]; ring
  rw [hc, zero_smul, smul_zero]

end Setting

end Bost.Index
