module

public import Bost.Index.Coefficients
public import Bost.An.Ops.Locality
public import Bost.An.Conn.Path

@[expose] public section

noncomputable section
open Function
open scoped ContDiff

namespace Bost.Index

open Bost.An Bost.An.Gr Bost.An.Ops Word

section ConnAux

variable {H : Type*} [Group H] (C : Conn H)

theorem compatible_shift {b : ℤ → H} (hb : Tame b) (m : ℤ) :
    C.Compatible b (fun i => b (i + m)) (Reidx.shift m) := by
  have h := C.shift_compatible hb m 1
  simp only [one_mul] at h
  exact h

theorem logZ_add {b : ℤ → H} (hb : Tame b) (l m r : ℤ) (v : ℤ → ℝ) :
    C.logZ b l m v + C.logZ b m r v = C.logZ b l r v := by
  have hc : Continuous (C.theta v b) := by
    have hh := (C.theta_joint hb v l).continuous.comp
      ((continuous_const (y := v l)).prodMk (continuous_id (X := ℝ)))
    simpa [comp_def] using hh
  unfold Conn.logZ
  exact intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _)

theorem scalar_add' {A : Type*} [Ring A] (a b : A) : scalar (a + b) = scalar a + scalar b := by
  ext I; simp only [scalar_apply, Gr.add_apply]; split_ifs <;> simp

theorem y_add {b : ℤ → H} (hb : Tame b) (l m r : ℤ) (v : ℤ → ℝ) :
    C.y b l m v + C.y b m r v = C.y b l r v := by
  have hs : (fun w => scalar (C.logZ b l r w)) =
      fun w => scalar (C.logZ b l m w) + scalar (C.logZ b m r w) := by
    funext w; rw [← logZ_add C hb l m r w, scalar_add']
  rw [C.y_eq hb, C.y_eq hb, C.y_eq hb, hs,
    d_add (GCD.scalar ((C.cd_logZ hb l m).of_le (by simp)))
      (GCD.scalar ((C.cd_logZ hb m r).of_le (by simp)))]
  abel

theorem y_self (b : ℤ → H) (l : ℤ) (v : ℤ → ℝ) : C.y b l l v = 0 := by
  simp [Conn.y]

theorem gcd_y {b : ℤ → H} (hb : Tame b) (l r : ℤ) : GCD ∞ (C.y b l r) := by
  have h : C.y b l r = fun v =>
      C.form b r v - C.form b l v - d (fun w => scalar (C.logZ b l r w)) v :=
    funext (C.y_eq hb l r)
  rw [h]
  exact ((C.gcd_form hb r).sub (C.gcd_form hb l)).sub
    ((GCD.scalar (C.cd_logZ hb l r)).d (by simp))

theorem gcd_omega {b : ℤ → H} (hb : Tame b) (l : ℤ) : GCD ∞ (C.omega b l) :=
  (C.gcd_form hb l).d (by simp)

theorem bar_y (b : ℤ → H) (l r : ℤ) (v : ℤ → ℝ) : bar (C.y b l r v) = -C.y b l r v := by
  simp [Conn.y]

theorem bar_omega {b : ℤ → H} (hb : Tame b) (l : ℤ) (v : ℤ → ℝ) :
    bar (C.omega b l v) = C.omega b l v := by
  rw [Conn.omega, bar_d _ ((C.gcd_form hb l).of_le (by simp))]
  have h : (fun v => bar (C.form b l v)) = fun v => -C.form b l v := by
    funext v; simp [Conn.form]
  rw [h, d_neg, neg_neg]

theorem y_mul_self (b : ℤ → H) (l r : ℤ) (v : ℤ → ℝ) : C.y b l r v * C.y b l r v = 0 :=
  odd_sq (Central.of_comm _) (bar_y C b l r v)

omit [Group H] in
theorem insB_trunc {b : ℤ → H} {n k : ℤ} (hk : n < k) :
    insB k (b n) (fun i => b (min i n)) = fun i => b (min i n) := by
  funext j
  simp only [insB]
  split_ifs with h1 h2
  · rfl
  · subst h2; rw [min_eq_right hk.le]
  · congr 1; omega

theorem omega_prev {b b' : ℤ → H} (hb : Tame b) (hb' : Tame b') (h : ∀ i ≤ -1, b i = b' i)
    {v : ℤ → ℝ} (hv : OpenCuts (v ∘ Reidx.shift (-1))) : C.omega b (-1) v = C.omega b' (-1) v := by
  have e1 := (compatible_shift C hb (-1)).omega 0
  have e2 := (compatible_shift C hb' (-1)).omega 0
  simp only [Reidx.shift_apply, zero_add] at e1 e2
  rw [← e1, ← e2]
  simp only [pull]
  congr 1
  exact hv.omega C (m := 0) (hb.shift (-1)) (hb'.shift (-1)) (fun i hi => h (i + -1) (by omega))
    le_rfl le_rfl

end ConnAux

theorem openCuts_shift {w : ℤ → ℝ} (hw : OpenCuts w) {p : ℤ} (hp : 0 ≤ p) :
    OpenCuts (w ∘ Reidx.shift p) := by
  constructor
  · intro a b h
    exact hw.strict (show a + p < b + p by omega)
  · obtain ⟨j, hj⟩ := hw.past
    refine ⟨j - p, ?_⟩
    simp only [Function.comp_apply, Reidx.shift_apply, sub_add_cancel, zero_add]
    linarith [hw.strict.monotone hp]

section PullAux

variable {A : Type*} [NormedRing A]

theorem pull_pull (π ρ : Reidx) (F : (ℤ → ℝ) → Gr A) (v : ℤ → ℝ) :
    pull π (pull ρ F) v = pull (π.comp ρ) F v := by
  simp only [pull]
  rw [push_comp]
  rfl

theorem pull_congr {π ρ : Reidx} (h : ∀ i, π i = ρ i) (F : (ℤ → ℝ) → Gr A) (v : ℤ → ℝ) :
    pull π F v = pull ρ F v := by
  have hv : v ∘ π = v ∘ ρ := funext fun i => by simp [h i]
  simp only [pull]
  rw [hv, push_ext h]

theorem pull_congr_pt {π : Reidx} {F F' : (ℤ → ℝ) → Gr A} {v : ℤ → ℝ}
    (h : F (v ∘ π) = F' (v ∘ π)) : pull π F v = pull π F' v := by
  simp only [pull]; rw [h]

theorem pull_one' (π : Reidx) (v : ℤ → ℝ) : pull π (fun _ => (1 : Gr A)) v = 1 := by
  simp only [pull, map_one]

theorem pull_mul' (π : Reidx) (F H : (ℤ → ℝ) → Gr A) (v : ℤ → ℝ) :
    pull π (fun w => F w * H w) v = pull π F v * pull π H v := by
  simp only [pull, map_mul]

theorem pull_zsmul' (π : Reidx) (c : ℤ) (F : (ℤ → ℝ) → Gr A) (v : ℤ → ℝ) :
    pull π (fun w => c • F w) v = c • pull π F v := by
  simp only [pull, map_zsmul]

theorem pull_sum' {ι : Type*} (π : Reidx) (s : Finset ι) (F : ι → (ℤ → ℝ) → Gr A)
    (v : ℤ → ℝ) : pull π (fun w => ∑ i ∈ s, F i w) v = ∑ i ∈ s, pull π (F i) v := by
  simp only [pull, map_sum]

theorem pull_degen_shift (k p : ℤ) (F : (ℤ → ℝ) → Gr A) (v : ℤ → ℝ) :
    pull (Reidx.degen k) (pull (Reidx.shift p) F) v =
      pull (Reidx.shift p) (pull (Reidx.degen (k - p)) F) v := by
  rw [pull_pull, pull_pull]
  refine pull_congr (fun i => ?_) F v
  simp only [Reidx.comp_apply, Reidx.shift_apply, Reidx.degen_apply]
  split_ifs <;> omega

theorem pull_shift_shift (p q : ℤ) (F : (ℤ → ℝ) → Gr A) (v : ℤ → ℝ) :
    pull (Reidx.shift p) (pull (Reidx.shift q) F) v = pull (Reidx.shift (q + p)) F v := by
  rw [pull_pull]
  refine pull_congr (fun i => ?_) F v
  simp only [Reidx.comp_apply, Reidx.shift_apply]
  ring

theorem d_zsmul' [NormedAlgebra ℝ A] {f : (ℤ → ℝ) → Gr A} (c : ℤ) (hf : GCD 1 f) (v : ℤ → ℝ) :
    d (fun v => c • f v) v = c • d f v := by
  ext I
  simp only [d_apply, Gr.smul_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pd_zsmul c (hf _), smul_comm]

end PullAux

section LabelAux

variable {X : Type*}

def insL (k : ℤ) (c : X) (L : ℤ → X) : ℤ → X :=
  fun j => if j < k then L j else if j = k then c else L (j - 1)

def cap (n : ℤ) (c : X) (L : ℤ → X) : ℤ → X := fun i => if i ≤ n then L i else c

theorem trunc_insL_gt {p : ℕ} {k : ℤ} (hk : (p : ℤ) < k) (c : X) (L : ℤ → X) :
    trunc p (insL k c L) = trunc p L := by
  funext i
  simp only [trunc, insL]
  split_ifs <;> first | rfl | (exfalso; omega)

theorem drop_insL (p : ℕ) (k : ℤ) (c : X) (L : ℤ → X) :
    drop p (insL k c L) = insL (k - p) c (drop p L) := by
  funext i
  simp only [drop, insL]
  split_ifs <;> first | rfl | (congr 1; omega)

theorem trunc_one_insL_le {k : ℤ} (hk : k ≤ 0) (c : X) (B : ℤ → X) :
    trunc 1 (insL k c B) = insL k c (trunc 0 B) := by
  funext i
  simp only [trunc, insL, Nat.cast_one, Nat.cast_zero]
  split_ifs <;> first | rfl | (congr 1; omega)

theorem trunc_zero_insL_lt {k : ℤ} (hk : k < 0) (c : X) (B : ℤ → X) :
    trunc 0 (insL k c B) = insL k c (fun i => B (min i (-1))) := by
  funext i
  simp only [trunc, insL, Nat.cast_zero]
  split_ifs <;> first | rfl | (congr 1; omega)

theorem trunc_zero_insL_zero (c : X) (B : ℤ → X) :
    trunc 0 (insL 0 c B) = insL 0 c (cap (-1) c B) := by
  funext i
  simp only [trunc, insL, cap, Nat.cast_zero]
  split_ifs <;> first | rfl | (congr 1; omega)

theorem trunc_one_insL_one (c : X) (L : ℤ → X) :
    trunc 1 (insL 1 c L) = insL 1 c (cap 0 c L) := by
  funext i
  simp only [trunc, insL, cap, Nat.cast_one]
  split_ifs <;> first | rfl | (congr 1; omega)

theorem tame_cap {H : Type*} [Group H] {f : X → H} {L : ℤ → X} (hL : Tame (f ∘ L)) (n : ℤ)
    (c : X) : Tame (f ∘ cap n c L) := by
  refine (Set.Finite.union hL (Set.finite_singleton n)).subset fun i hi => ?_
  have hi' : (f ∘ cap n c L) i ≠ (f ∘ cap n c L) (i + 1) := hi
  rw [Set.mem_union]
  by_cases h1 : i < n
  · left
    have h2 : (f ∘ L) i ≠ (f ∘ L) (i + 1) := by
      simpa [cap, show i ≤ n by omega, show i + 1 ≤ n by omega] using hi'
    exact h2
  · by_cases h2 : i = n
    · right; exact h2
    · exfalso
      simp [cap, show ¬ i ≤ n by omega, show ¬ i + 1 ≤ n by omega] at hi'

end LabelAux

def Homog (q : ℕ) : Submodule ℤ Word :=
  Submodule.span ℤ {x | ∃ z : FreeMonoid Letter, listLen z.toList = q ∧ x = wordOf z}

namespace Setting

theorem wordOf_mem {z : FreeMonoid Letter} {q : ℕ} (h : listLen z.toList = q) :
    wordOf z ∈ Homog q :=
  Submodule.subset_span ⟨z, h, rfl⟩

theorem mul_mem_homog {p q : ℕ} {x y : Word} (hx : x ∈ Homog p) (hy : y ∈ Homog q) :
    x * y ∈ Homog (p + q) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨z, hω, rfl⟩ := hx
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨z', hz', rfl⟩ := hy
      rw [← wordOf_mul]
      exact wordOf_mem (by rw [FreeMonoid.toList_mul, listLen_append, hω, hz'])
    | zero => rw [mul_zero]; exact Submodule.zero_mem _
    | add a b _ _ ha hb => rw [mul_add]; exact Submodule.add_mem _ ha hb
    | smul c a _ ha => rw [mul_smul_comm]; exact Submodule.smul_mem _ c ha
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add a b _ _ ha hb => rw [add_mul]; exact Submodule.add_mem _ ha hb
  | smul c a _ ha => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ha

theorem gen_mem (l : Letter) : gen l ∈ Homog (letterLen l) := by
  rw [← wordOf_of]
  exact wordOf_mem (by simp [listLen])

theorem par_gen_mem (l : Letter) : par (gen l) ∈ Homog (letterLen l) := by
  cases l with
  | h => rw [par_gen_h]; exact Submodule.neg_mem _ (gen_mem .h)
  | y => rw [par_gen_y]; exact gen_mem .y
  | o => rw [par_gen_o]; exact gen_mem .o

theorem d₀_gen_mem (l : Letter) : d₀ (gen l) ∈ Homog (letterLen l) := by
  cases l with
  | h => rw [d₀_h]; exact gen_mem .y
  | y =>
    rw [d₀_y]
    have h1 := mul_mem_homog (gen_mem .o) (gen_mem .h)
    have h2 := mul_mem_homog (gen_mem .h) (gen_mem .o)
    rw [show letterLen .o + letterLen .h = letterLen .y from rfl] at h1
    rw [show letterLen .h + letterLen .o = letterLen .y from rfl] at h2
    exact Submodule.sub_mem _ h1 h2
  | o => rw [d₀_o]; exact Submodule.zero_mem _

theorem wordOf_cons (l : Letter) (u : List Letter) :
    wordOf (FreeMonoid.ofList (l :: u)) = gen l * wordOf (FreeMonoid.ofList u) := by
  rw [FreeMonoid.ofList_cons, wordOf_mul, wordOf_of]

theorem d₀_wordOf_mem (u : List Letter) :
    d₀ (wordOf (FreeMonoid.ofList u)) ∈ Homog (listLen u) := by
  induction u with
  | nil => rw [FreeMonoid.ofList_nil, wordOf_one, d₀_one]; exact Submodule.zero_mem _
  | cons l u ih =>
    rw [wordOf_cons, d₀_mul, listLen_cons]
    exact Submodule.add_mem _ (mul_mem_homog (d₀_gen_mem l) (wordOf_mem rfl))
      (mul_mem_homog (par_gen_mem l) ih)

theorem d₁_wordOf_mem (u : List Letter) :
    d₁ (wordOf (FreeMonoid.ofList u)) ∈ Homog (listLen u - 1) ∧
      (listLen u = 0 → d₁ (wordOf (FreeMonoid.ofList u)) = 0) := by
  induction u with
  | nil =>
    rw [FreeMonoid.ofList_nil, wordOf_one, d₁_one]
    exact ⟨Submodule.zero_mem _, fun _ => rfl⟩
  | cons l u ih =>
    have hW : wordOf (FreeMonoid.ofList u) ∈ Homog (listLen u) := wordOf_mem rfl
    have h2 : par (gen l) * d₁ (wordOf (FreeMonoid.ofList u)) ∈
        Homog (letterLen l + listLen u - 1) := by
      rcases Nat.eq_zero_or_pos (listLen u) with hq | hq
      · rw [ih.2 hq, mul_zero]; exact Submodule.zero_mem _
      · have hm := mul_mem_homog (par_gen_mem l) ih.1
        rwa [show letterLen l + (listLen u - 1) = letterLen l + listLen u - 1 by omega] at hm
    rw [wordOf_cons, d₁_mul, listLen_cons]
    cases l with
    | h =>
      refine ⟨Submodule.add_mem _ ?_ h2, fun hz => by simp [letterLen] at hz⟩
      rw [d₁_h, neg_one_mul, show letterLen .h + listLen u - 1 = listLen u by simp [letterLen]]
      exact Submodule.neg_mem _ hW
    | y =>
      refine ⟨Submodule.add_mem _ ?_ h2, fun hz => by simp [letterLen] at hz⟩
      rw [d₁_y, zero_mul]; exact Submodule.zero_mem _
    | o =>
      refine ⟨Submodule.add_mem _ ?_ h2, fun hz => ?_⟩
      · rw [d₁_o, zero_mul]; exact Submodule.zero_mem _
      · rw [d₁_o, zero_mul, zero_add, ih.2 (by simpa [letterLen] using hz), mul_zero]

theorem homog_of_expands {x : Word} {B q : ℕ} {P : FreeMonoid Letter → Prop} (h : Expands x B P)
    (hP : ∀ z, P z → listLen z.toList = q) : x ∈ Homog q := by
  obtain ⟨Lst, rfl, -, hL⟩ := h
  induction Lst with
  | nil => simp only [List.map_nil, List.sum_nil]; exact Submodule.zero_mem _
  | cons a Lst ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (wordOf_mem (hP _ (hL a (by simp)))))
      (ih fun r hr => hL r (List.mem_cons_of_mem _ hr))

theorem w_homog (m : ℕ) : Ser.w m ∈ Homog m :=
  homog_of_expands (w_expands m) fun z hω => by rw [listLen_eq]; exact hω.1

variable {G : Type*} [Group G] {X Gh 𝒟 : Type*} [MulAction G X] [Monoid Gh] [MeasurableSpace Gh]
  [NormedRing 𝒟] [NormedAlgebra ℝ 𝒟] [CompleteSpace 𝒟] (S : Setting G X Gh 𝒟)

def concatHom (m : ℕ) (a : Form X ℝ) : Form X ℝ →+ Form X ℝ where
  toFun := concat m a
  map_zero' := concat_zero_right m a
  map_add' := concat_add_right m a

theorem concat_sum_right {ι : Type*} (m : ℕ) (a : Form X ℝ) (s : Finset ι) (f : ι → Form X ℝ) :
    concat m a (∑ i ∈ s, f i) = ∑ i ∈ s, concat m a (f i) :=
  map_sum (concatHom m a) f s

theorem concat_faceSum (p : ℕ) (a : Form X ℝ) (n : ℕ) (f : ℕ → Form X ℝ) :
    ∑ k ∈ Finset.range n, ((-1 : ℤ) ^ (k + 1)) • concat p a (f k) =
      concat p a (∑ k ∈ Finset.range n, ((-1 : ℤ) ^ (k + 1)) • f k) := by
  rw [concat_sum_right]
  exact Finset.sum_congr rfl fun k _ => (concat_smul_right p _ a (f k)).symm

theorem concat_congr {A : Type*} [NormedRing A] {m : ℕ} {a a' b b' : Form X A} {L : ℤ → X}
    {w : ℤ → ℝ} (ha : a (trunc m L) w = a' (trunc m L) w)
    (hb : b (drop m L) (w ∘ Reidx.shift m) = b' (drop m L) (w ∘ Reidx.shift m)) :
    concat m a b L w = concat m a' b' L w := by
  simp only [concat, pull]; rw [ha, hb]

theorem lift_insL (k : ℤ) (c : X) (L : ℤ → X) :
    S.lift (insL k c L) = insB k (S.σ c) (S.lift L) := by
  funext j
  simp only [lift, insL, insB, Function.comp_apply]
  split_ifs <;> rfl

theorem trunc_lift_eq (p : ℕ) (L : ℤ → X) : ∀ i ≤ (p : ℤ), S.lift L i = S.lift (trunc p L) i :=
  fun i hi => by simp only [lift, trunc, Function.comp_apply, min_eq_left hi]

theorem omega_trunc (p : ℕ) (L : ℤ → X) (hL : Tame (S.lift L)) (w : ℤ → ℝ) (hw : OpenCuts w)
    (l : ℤ) (hl0 : 0 ≤ l) (hl : l ≤ p) :
    S.C.omega (S.lift (trunc p L)) l w = S.C.omega (S.lift L) l w :=
  hw.omega S.C (m := (p : ℤ)) (hL.trunc_le p) hL
    (fun i hi => (S.trunc_lift_eq p L i hi).symm) hl0 hl

theorem ev_neg (a : Word) : S.ev (-a) = -S.ev a := map_neg S.evHom a

theorem ev_sub (a b : Word) : S.ev (a - b) = S.ev a - S.ev b := map_sub S.evHom a b

theorem ev_gen_mul (l : Letter) {q : ℕ} {x : Word} (hx : x ∈ Homog q) :
    S.ev (gen l * x) =
      (-1 : ℤ) ^ (q * letterPar l) • concat (letterLen l) (S.letterForm l) (S.ev x) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨z, hω, rfl⟩ := hx
    rw [← wordOf_of, ← wordOf_mul, ev_wordOf, ev_wordOf, FreeMonoid.toList_mul,
      FreeMonoid.toList_of, ← hω]
    rfl
  | zero => rw [mul_zero, ev_zero, concat_zero_right, smul_zero]
  | add a b _ _ ha hb => rw [mul_add, ev_add, ev_add, ha, hb, concat_add_right, smul_add]
  | smul c a _ ha =>
    rw [mul_smul_comm, ev_zsmul, ev_zsmul, ha, concat_smul_right, smul_comm]

theorem gcd_letter (l : Letter) (M : ℤ → X) (hM : Tame (S.lift M)) :
    GCD ∞ (S.letterForm l M) := by
  cases l with
  | h => exact GCD.const 1
  | y => exact gcd_y S.C hM 0 1
  | o => exact gcd_omega S.C hM 0

theorem gcd_evList (u : List Letter) : ∀ L : ℤ → X, Tame (S.lift L) → GCD ∞ (S.evList u L) := by
  induction u with
  | nil => intro L _; exact GCD.const 1
  | cons l u ih =>
    intro L hL
    exact GCD.zsmul _ (GCD.mul (S.gcd_letter l (trunc (letterLen l) L) (hL.trunc_le _))
      ((ih (drop (letterLen l) L) (hL.shift _)).pull _))

theorem ev_fun (a : Word) (L : ℤ → X) : S.ev a L = fun w =>
    ∑ u ∈ (MonoidAlgebra.coeff (FreeAlgebra.equivMonoidAlgebraFreeMonoid a)).support,
      (MonoidAlgebra.coeff (FreeAlgebra.equivMonoidAlgebraFreeMonoid a)) u •
        S.evList (FreeMonoid.toList u) L w := rfl

theorem gcd_ev (x : Word) (L : ℤ → X) (hL : Tame (S.lift L)) : GCD ∞ (S.ev x L) := by
  rw [ev_fun]
  exact GCD.sum fun u _ => GCD.zsmul _ (S.gcd_evList _ L hL)

def interior (m : ℕ) (a : Form X ℝ) : Form X ℝ := fun L w =>
  ((-1 : ℤ) ^ m) • (d (a L) w - S.C.y (S.lift L) 0 m w * a L w)

theorem interior_add (m : ℕ) (a b : Form X ℝ) (L : ℤ → X) (w : ℤ → ℝ) (ha : GCD 1 (a L))
    (hb : GCD 1 (b L)) : S.interior m (a + b) L w = S.interior m a L w + S.interior m b L w := by
  show ((-1 : ℤ) ^ m) • (d (fun w => a L w + b L w) w - S.C.y (S.lift L) 0 m w * (a L w + b L w)) =
    ((-1 : ℤ) ^ m) • (d (a L) w - S.C.y (S.lift L) 0 m w * a L w) +
      ((-1 : ℤ) ^ m) • (d (b L) w - S.C.y (S.lift L) 0 m w * b L w)
  rw [d_add ha hb, mul_add]
  module

theorem interior_zsmul (m : ℕ) (c : ℤ) (a : Form X ℝ) (L : ℤ → X) (w : ℤ → ℝ)
    (ha : GCD 1 (a L)) : S.interior m (c • a) L w = c • S.interior m a L w := by
  show ((-1 : ℤ) ^ m) • (d (fun w => c • a L w) w - S.C.y (S.lift L) 0 m w * (c • a L w)) =
    c • (((-1 : ℤ) ^ m) • (d (a L) w - S.C.y (S.lift L) 0 m w * a L w))
  rw [d_zsmul' c ha, mul_smul_comm]
  module

theorem interior_zero (m : ℕ) (L : ℤ → X) (w : ℤ → ℝ) : S.interior m 0 L w = 0 := by
  show ((-1 : ℤ) ^ m) • (d (fun _ => (0 : Gr ℝ)) w - S.C.y (S.lift L) 0 m w * 0) = 0
  rw [d_const, mul_zero, sub_zero, smul_zero]

theorem interior_concat (p q : ℕ) (a₁ a₂ : Form X ℝ) (L : ℤ → X) (w : ℤ → ℝ)
    (hL : Tame (S.lift L)) (hw : OpenCuts w) (h₁ : GCD 1 (a₁ (trunc p L)))
    (h₂ : GCD 1 (a₂ (drop p L))) (e : ℕ)
    (hbar : bar (a₁ (trunc p L) w) = (-1 : ℤ) ^ e • a₁ (trunc p L) w) :
    S.interior (p + q) (concat p a₁ a₂) L w =
      (-1 : ℤ) ^ q • concat p (S.interior p a₁) a₂ L w +
        (-1 : ℤ) ^ (p + e) • concat p a₁ (S.interior q a₂) L w := by
  have hy : S.C.y (S.lift L) 0 ((p + q : ℕ) : ℤ) w =
      S.C.y (S.lift (trunc p L)) 0 p w +
        pull (Reidx.shift p) (S.C.y (S.lift (drop p L)) 0 q) w := by
    rw [← y_add S.C hL 0 p ((p + q : ℕ) : ℤ) w]
    congr 1
    · exact hw.y S.C (m := (p : ℤ)) hL (hL.trunc_le p) (S.trunc_lift_eq p L) le_rfl
        (Nat.cast_nonneg p) le_rfl
    · have hc := (compatible_shift S.C hL p).y 0 q
      have e1 : S.lift (drop p L) = fun i => S.lift L (i + p) := rfl
      rw [e1, hc]
      show _ = S.C.y (S.lift L) (0 + (p : ℤ)) ((q : ℤ) + p) w
      rw [zero_add, add_comm (q : ℤ), Nat.cast_add]
  have hconc : concat p a₁ a₂ L =
      fun w => a₁ (trunc p L) w * pull (Reidx.shift p) (a₂ (drop p L)) w := rfl
  have hY : bar (pull (Reidx.shift p) (S.C.y (S.lift (drop p L)) 0 q) w) =
      -pull (Reidx.shift p) (S.C.y (S.lift (drop p L)) 0 q) w := by
    rw [pull, bar_push, bar_y, map_neg]
  have hodd : pull (Reidx.shift p) (S.C.y (S.lift (drop p L)) 0 q) w *
      (a₁ (trunc p L) w * pull (Reidx.shift p) (a₂ (drop p L)) w) =
      bar (a₁ (trunc p L) w) * (pull (Reidx.shift p) (S.C.y (S.lift (drop p L)) 0 q) w *
        pull (Reidx.shift p) (a₂ (drop p L)) w) := by
    rw [← mul_assoc, odd_mul (Central.of_comm _) hY, mul_assoc]
  have hP : pull (Reidx.shift p) (S.interior q a₂ (drop p L)) w =
      (-1 : ℤ) ^ q • (pull (Reidx.shift p) (d (a₂ (drop p L))) w -
        pull (Reidx.shift p) (S.C.y (S.lift (drop p L)) 0 q) w *
          pull (Reidx.shift p) (a₂ (drop p L)) w) := by
    simp only [pull, interior, map_zsmul, map_sub, map_mul]
  have hI : S.interior p a₁ (trunc p L) w = (-1 : ℤ) ^ p • (d (a₁ (trunc p L)) w -
      S.C.y (S.lift (trunc p L)) 0 p w * a₁ (trunc p L) w) := rfl
  simp only [interior]
  rw [hconc, d_mul h₁ (h₂.pull _), d_pull h₂, hy]
  simp only [concat]
  rw [hP, hI, add_mul, hodd, hbar]
  simp only [smul_mul_assoc, mul_smul_comm, mul_sub, sub_mul, mul_assoc]
  module

theorem interior_h (M : ℤ → X) (w : ℤ → ℝ) :
    S.interior 1 (S.letterForm .h) M w = S.letterForm .y M w := by
  show ((-1 : ℤ) ^ 1) • (d (fun _ => (1 : Gr ℝ)) w - S.C.y (S.lift M) 0 ((1 : ℕ) : ℤ) w * 1) =
    S.C.y (S.lift M) 0 1 w
  rw [d_const, Nat.cast_one, mul_one, zero_sub, pow_one, neg_smul, one_smul, neg_neg]

theorem interior_y (M : ℤ → X) (hM : Tame (S.lift M)) (w : ℤ → ℝ) :
    S.interior 1 (S.letterForm .y) M w =
      S.C.omega (S.lift M) 0 w - S.C.omega (S.lift M) 1 w := by
  show ((-1 : ℤ) ^ 1) • (d (S.C.y (S.lift M) 0 1) w -
    S.C.y (S.lift M) 0 ((1 : ℕ) : ℤ) w * S.C.y (S.lift M) 0 1 w) = _
  rw [S.C.d_y hM 0 1 w, Nat.cast_one, y_mul_self, sub_zero, pow_one, neg_smul, one_smul, neg_sub]

theorem interior_o (M : ℤ → X) (hM : Tame (S.lift M)) (w : ℤ → ℝ) :
    S.interior 0 (S.letterForm .o) M w = 0 := by
  show ((-1 : ℤ) ^ 0) • (d (S.C.omega (S.lift M) 0) w -
    S.C.y (S.lift M) 0 ((0 : ℕ) : ℤ) w * S.C.omega (S.lift M) 0 w) = 0
  rw [S.C.d_omega hM 0 w, Nat.cast_zero, y_self, zero_mul, sub_zero, smul_zero]

theorem bar_letter (l : Letter) (M : ℤ → X) (hM : Tame (S.lift M)) (w : ℤ → ℝ) :
    bar (S.letterForm l M w) = (-1 : ℤ) ^ (letterLen l + letterPar l) • S.letterForm l M w := by
  cases l with
  | h =>
    have h1 : S.letterForm .h M w = 1 := rfl
    rw [h1, map_one]; norm_num [letterLen, letterPar]
  | y =>
    have h1 : S.letterForm .y M w = S.C.y (S.lift M) 0 1 w := rfl
    rw [h1, bar_y]; norm_num [letterLen, letterPar]
  | o =>
    have h1 : S.letterForm .o M w = S.C.omega (S.lift M) 0 w := rfl
    rw [h1, bar_omega S.C hM]; norm_num [letterLen, letterPar]

theorem interior_cons (l : Letter) (u : List Letter) (L : ℤ → X) (w : ℤ → ℝ)
    (hL : Tame (S.lift L)) (hw : OpenCuts w) :
    S.interior (listLen (l :: u)) (S.evList (l :: u)) L w =
      (-1 : ℤ) ^ (listLen u * letterPar l) •
        ((-1 : ℤ) ^ listLen u • concat (letterLen l) (S.interior (letterLen l) (S.letterForm l))
            (S.evList u) L w +
          (-1 : ℤ) ^ (letterLen l + (letterLen l + letterPar l)) •
            concat (letterLen l) (S.letterForm l) (S.interior (listLen u) (S.evList u)) L w) := by
  have he : S.evList (l :: u) =
      (-1 : ℤ) ^ (listLen u * letterPar l) • concat (letterLen l) (S.letterForm l) (S.evList u) :=
    rfl
  have g1 := S.gcd_letter l (trunc (letterLen l) L) (hL.trunc_le _)
  have g2 := S.gcd_evList u (drop (letterLen l) L) (hL.shift _)
  have hg : GCD 1 (concat (letterLen l) (S.letterForm l) (S.evList u) L) :=
    (GCD.mul g1 (g2.pull _)).of_le (by simp)
  rw [he, listLen_cons, S.interior_zsmul _ _ _ L w hg,
    S.interior_concat _ _ _ _ L w hL hw (g1.of_le (by simp)) (g2.of_le (by simp)) _
      (S.bar_letter l (trunc (letterLen l) L) (hL.trunc_le _) w)]

theorem omega_split (E : Form X ℝ) (L : ℤ → X) (w : ℤ → ℝ) (hL : Tame (S.lift L))
    (hw : OpenCuts w) :
    concat 1 (fun M w => S.C.omega (S.lift M) 0 w - S.C.omega (S.lift M) 1 w) E L w =
      concat 0 (S.letterForm .o) (concat 1 (S.letterForm .h) E) L w -
        concat 1 (S.letterForm .h) (concat 0 (S.letterForm .o) E) L w := by
  have h0 : S.C.omega (S.lift (trunc 0 L)) 0 w = S.C.omega (S.lift (trunc 1 L)) 0 w := by
    rw [S.omega_trunc 0 L hL w hw 0 le_rfl (by norm_num),
      S.omega_trunc 1 L hL w hw 0 le_rfl (by norm_num)]
  have h1 : pull (Reidx.shift 1) (S.C.omega (S.lift (trunc 0 (drop 1 L))) 0) w =
      S.C.omega (S.lift (trunc 1 L)) 1 w := by
    have hc := (compatible_shift S.C (b := S.lift (trunc 1 L)) (hL.trunc_le _) 1).omega 0
    have e1 : S.lift (trunc 0 (drop 1 L)) = fun i => S.lift (trunc 1 L) (i + 1) := by
      funext i; simp only [lift, trunc, drop, Function.comp_apply]; congr 2; push_cast; omega
    rw [e1, hc]
    simp
  have e1 : concat 0 (S.letterForm .o) (concat 1 (S.letterForm .h) E) L w =
      S.C.omega (S.lift (trunc 0 L)) 0 w * pull (Reidx.shift 1) (E (drop 1 L)) w := by
    simp only [concat, letterForm, drop_zero, Nat.cast_zero, Nat.cast_one, pull_shift_zero,
      one_mul]
  have e2 : concat 1 (S.letterForm .h) (concat 0 (S.letterForm .o) E) L w =
      pull (Reidx.shift 1) (S.C.omega (S.lift (trunc 0 (drop 1 L))) 0) w *
        pull (Reidx.shift 1) (E (drop 1 L)) w := by
    have e3 : concat 0 (S.letterForm .o) E (drop 1 L) =
        fun w => S.C.omega (S.lift (trunc 0 (drop 1 L))) 0 w * E (drop 1 L) w := by
      funext w'
      simp only [concat, letterForm, drop_zero, Nat.cast_zero, pull_shift_zero]
    show (1 : Gr ℝ) * pull (Reidx.shift ((1 : ℕ) : ℤ)) (concat 0 (S.letterForm .o) E (drop 1 L)) w = _
    rw [one_mul, e3, Nat.cast_one, pull_mul']
  rw [e1, e2, h0, h1]
  simp only [concat, Nat.cast_one]
  rw [sub_mul]

theorem interior_evList (u : List Letter) : ∀ (L : ℤ → X) (w : ℤ → ℝ), Tame (S.lift L) →
    OpenCuts w → S.interior (listLen u) (S.evList u) L w =
      S.ev (d₀ (wordOf (FreeMonoid.ofList u))) L w := by
  induction u with
  | nil =>
    intro L w _ _
    rw [FreeMonoid.ofList_nil, wordOf_one, d₀_one, ev_zero]
    show ((-1 : ℤ) ^ listLen ([] : List Letter)) • (d (fun _ => (1 : Gr ℝ)) w -
      S.C.y (S.lift L) 0 (listLen ([] : List Letter)) w * 1) = 0
    have h2 : listLen ([] : List Letter) = 0 := rfl
    rw [d_const, h2, Nat.cast_zero, y_self, zero_mul, sub_zero, smul_zero]
  | cons l u ih =>
    intro L w hL hw
    have hW : wordOf (FreeMonoid.ofList u) ∈ Homog (listLen u) := wordOf_mem rfl
    have hdW := d₀_wordOf_mem u
    have hEW : S.ev (wordOf (FreeMonoid.ofList u)) = S.evList u := by rw [ev_wordOf]; rfl
    have hc2 : concat (letterLen l) (S.letterForm l) (S.interior (listLen u) (S.evList u)) L w =
        concat (letterLen l) (S.letterForm l) (S.ev (d₀ (wordOf (FreeMonoid.ofList u)))) L w :=
      concat_congr rfl (ih _ _ (hL.shift _) (openCuts_shift hw (Nat.cast_nonneg _)))
    rw [S.interior_cons l u L w hL hw, hc2, wordOf_cons, d₀_mul, ev_add]
    cases l with
    | h =>
      have h1 : concat 1 (S.interior 1 (S.letterForm .h)) (S.evList u) L w =
          concat 1 (S.letterForm .y) (S.evList u) L w :=
        concat_congr (S.interior_h (trunc 1 L) w) rfl
      simp only [d₀_h, par_gen_h, neg_mul, ev_neg, S.ev_gen_mul .y hW, S.ev_gen_mul .h hdW, hEW]
      simp only [letterLen, letterPar]
      rw [h1]
      simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, mul_one, mul_zero, pow_zero, one_smul]
      rcases neg_one_pow_eq_or ℤ (listLen u) with hq | hq <;> rw [hq] <;> module
    | y =>
      have h1 : concat 1 (S.interior 1 (S.letterForm .y)) (S.evList u) L w =
          concat 1 (fun M w => S.C.omega (S.lift M) 0 w - S.C.omega (S.lift M) 1 w) (S.evList u)
            L w :=
        concat_congr (S.interior_y (trunc 1 L) (hL.trunc_le _) w) rfl
      have hy : (gen .o * gen .h - gen .h * gen .o) * wordOf (FreeMonoid.ofList u) =
          gen .o * (gen .h * wordOf (FreeMonoid.ofList u)) -
            gen .h * (gen .o * wordOf (FreeMonoid.ofList u)) := by noncomm_ring
      simp only [d₀_y, par_gen_y, hy, ev_sub, S.ev_gen_mul .o (mul_mem_homog (gen_mem .h) hW),
        S.ev_gen_mul .h (mul_mem_homog (gen_mem .o) hW), S.ev_gen_mul .h hW, S.ev_gen_mul .o hW,
        S.ev_gen_mul .y hdW, hEW, concat_smul_right]
      simp only [letterLen, letterPar]
      rw [h1, S.omega_split (S.evList u) L w hL hw]
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, mul_one, mul_zero, pow_zero, one_smul,
        zero_add, add_zero]
      module
    | o =>
      have h1 : concat 0 (S.interior 0 (S.letterForm .o)) (S.evList u) L w = 0 := by
        simp only [concat]
        rw [S.interior_o (trunc 0 L) (hL.trunc_le _) w, zero_mul]
      simp only [d₀_o, par_gen_o, zero_mul, ev_zero, zero_add, S.ev_gen_mul .o hdW]
      simp only [letterLen, letterPar]
      rw [h1]
      simp only [Pi.smul_apply, mul_zero, pow_zero, one_smul, smul_zero, zero_add]

theorem interior_ev {m : ℕ} {x : Word} (hx : x ∈ Homog m) (L : ℤ → X) (w : ℤ → ℝ)
    (hL : Tame (S.lift L)) (hw : OpenCuts w) : S.interior m (S.ev x) L w = S.ev (d₀ x) L w := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨z, hω, rfl⟩ := hx
    have h := S.interior_evList z.toList L w hL hw
    rw [FreeMonoid.ofList_toList, hω] at h
    rw [ev_wordOf, h]
  | zero => simp only [ev_zero, map_zero, S.interior_zero, Pi.zero_apply]
  | add a b _ _ ha hb =>
    rw [ev_add, S.interior_add _ _ _ L w ((S.gcd_ev a L hL).of_le (by simp))
      ((S.gcd_ev b L hL).of_le (by simp)), ha, hb, map_add, ev_add]
    rfl
  | smul c a _ ha =>
    rw [ev_zsmul, S.interior_zsmul _ _ _ L w ((S.gcd_ev a L hL).of_le (by simp)), ha, map_zsmul,
      ev_zsmul]
    rfl

theorem futureFace_letter (l : Letter) {k : ℤ} (hk : (letterLen l : ℤ) < k) (c : X) (L : ℤ → X)
    (hL : Tame (S.lift L)) (w : ℤ → ℝ) :
    pull (Reidx.degen k) (S.letterForm l (trunc (letterLen l) (insL k c L))) w =
      S.letterForm l (trunc (letterLen l) L) w := by
  rw [trunc_insL_gt hk]
  cases l with
  | h => exact pull_one' _ _
  | y =>
    simp only [letterLen, Nat.cast_one] at hk
    have hb : Tame (S.lift (trunc 1 L)) := hL.trunc_le _
    have e1 : insB k (S.lift L 1) (S.lift (trunc 1 L)) = S.lift (trunc 1 L) :=
      insB_trunc (b := S.lift L) (n := 1) hk
    have hc := (S.C.face_compatible hb k (S.lift L 1)).y 0 1
    rw [e1] at hc
    show pull _ (S.C.y (S.lift (trunc 1 L)) 0 1) w = S.C.y (S.lift (trunc 1 L)) 0 1 w
    rw [hc]
    simp [Reidx.degen_apply, show (0 : ℤ) < k by omega, hk]
  | o =>
    simp only [letterLen, Nat.cast_zero] at hk
    have hb : Tame (S.lift (trunc 0 L)) := hL.trunc_le _
    have e1 : insB k (S.lift L 0) (S.lift (trunc 0 L)) = S.lift (trunc 0 L) :=
      insB_trunc (b := S.lift L) (n := 0) hk
    have hc := (S.C.face_compatible hb k (S.lift L 0)).omega 0
    rw [e1] at hc
    show pull _ (S.C.omega (S.lift (trunc 0 L)) 0) w = S.C.omega (S.lift (trunc 0 L)) 0 w
    rw [hc]
    simp [Reidx.degen_apply, hk]

theorem face1_y (c : X) (L : ℤ → X) (hL : Tame (S.lift L)) (w : ℤ → ℝ) :
    pull (Reidx.degen 1) (S.letterForm .y (trunc 1 (insL 1 c L))) w = 0 := by
  show pull _ (S.C.y (S.lift (trunc 1 (insL 1 c L))) 0 1) w = 0
  have hb : Tame (S.lift (cap 0 c L)) := tame_cap (f := S.σ) hL 0 c
  rw [trunc_one_insL_one, S.lift_insL, (S.C.face_compatible hb 1 (S.σ c)).y 0 1]
  simp [Reidx.degen_apply, y_self]

theorem pastFace_letter (l : Letter) {k : ℤ} (hk : k ≤ 0) (c : X) (B : ℤ → X)
    (hB : Tame (S.lift B)) (v : ℤ → ℝ) (hv : OpenCuts (v ∘ Reidx.shift (-1))) :
    pull (Reidx.degen k) (S.letterForm l (trunc (letterLen l) (insL k c B))) v =
      pull (Reidx.shift (-1)) (S.letterForm l (trunc (letterLen l) (fun i => B (i - 1)))) v := by
  cases l with
  | h => exact (pull_one' _ _).trans (pull_one' _ _).symm
  | y =>
    have hb0 : Tame (S.lift (trunc 0 B)) := hB.trunc_le _
    have h1 : S.lift (trunc 1 (insL k c B)) = insB k (S.σ c) (S.lift (trunc 0 B)) := by
      rw [trunc_one_insL_le hk, S.lift_insL]
    have h2 : S.lift (trunc 1 (fun i => B (i - 1))) = fun i => S.lift (trunc 0 B) (i + -1) := by
      funext i; simp only [lift, trunc, Function.comp_apply]; congr 2; push_cast; omega
    show pull _ (S.C.y (S.lift (trunc 1 (insL k c B))) 0 1) v =
      pull _ (S.C.y (S.lift (trunc 1 (fun i => B (i - 1)))) 0 1) v
    rw [h1, h2, (S.C.face_compatible hb0 k (S.σ c)).y 0 1, (compatible_shift S.C hb0 (-1)).y 0 1]
    simp [Reidx.degen_apply, show ¬ (0 : ℤ) < k by omega, show ¬ (1 : ℤ) < k by omega]
  | o =>
    have hb : Tame (S.lift (fun i => B (min i (-1)))) := hB.trunc_le _
    have h2 : S.lift (trunc 0 (fun i => B (i - 1))) =
        fun i => S.lift (fun i => B (min i (-1))) (i + -1) := by
      funext i; simp only [lift, trunc, Function.comp_apply]; congr 2; push_cast; omega
    have hR : pull (Reidx.shift (-1)) (S.C.omega (S.lift (trunc 0 (fun i => B (i - 1)))) 0) v =
        S.C.omega (S.lift (fun i => B (min i (-1)))) (-1) v := by
      rw [h2, (compatible_shift S.C hb (-1)).omega 0]
      simp
    show pull _ (S.C.omega (S.lift (trunc 0 (insL k c B))) 0) v =
      pull _ (S.C.omega (S.lift (trunc 0 (fun i => B (i - 1)))) 0) v
    rw [hR]
    rcases lt_or_eq_of_le hk with hk | rfl
    · rw [trunc_zero_insL_lt hk, S.lift_insL, (S.C.face_compatible hb k (S.σ c)).omega 0]
      simp [Reidx.degen_apply, show ¬ (0 : ℤ) < k by omega]
    · have hb' : Tame (S.lift (cap (-1) c B)) := tame_cap (f := S.σ) hB (-1) c
      rw [trunc_zero_insL_zero, S.lift_insL, (S.C.face_compatible hb' 0 (S.σ c)).omega 0]
      have hd : Reidx.degen 0 0 = -1 := by simp [Reidx.degen_apply]
      rw [hd]
      exact omega_prev S.C hb' hb (fun i hi => by
        simp only [lift, cap, Function.comp_apply, hi, ↓reduceIte, min_eq_left hi]) hv

theorem evList_cons_eq (l : Letter) (u : List Letter) (M : ℤ → X) :
    S.evList (l :: u) M = fun w => ((-1 : ℤ) ^ (listLen u * letterPar l)) •
      (S.letterForm l (trunc (letterLen l) M) w *
        pull (Reidx.shift (letterLen l)) (S.evList u (drop (letterLen l) M)) w) := rfl

theorem pastFace_evList (u : List Letter) : ∀ (k : ℤ) (c : X) (B : ℤ → X) (v : ℤ → ℝ), k ≤ 0 →
    Tame (S.lift B) → OpenCuts (v ∘ Reidx.shift (-1)) →
    pull (Reidx.degen k) (S.evList u (insL k c B)) v =
      pull (Reidx.shift (-1)) (S.evList u (fun i => B (i - 1))) v := by
  induction u with
  | nil => intro k c B v _ _ _; exact (pull_one' _ _).trans (pull_one' _ _).symm
  | cons l u ih =>
    intro k c B v hk hB hv
    rw [S.evList_cons_eq, S.evList_cons_eq, pull_zsmul', pull_zsmul', pull_mul', pull_mul',
      S.pastFace_letter l hk c B hB v hv, drop_insL, pull_degen_shift, pull_shift_shift]
    congr 2
    have hv' : OpenCuts ((v ∘ Reidx.shift (letterLen l)) ∘ Reidx.shift (-1)) := by
      have e : (v ∘ Reidx.shift (letterLen l)) ∘ Reidx.shift (-1) =
          (v ∘ Reidx.shift (-1)) ∘ Reidx.shift (letterLen l) := by
        funext i; simp only [Function.comp_apply, Reidx.shift_apply]; congr 1; ring
      rw [e]; exact openCuts_shift hv (Nat.cast_nonneg _)
    rw [pull_congr_pt (π := Reidx.shift (letterLen l)) (v := v)
      (ih (k - letterLen l) c (drop (letterLen l) B) (v ∘ Reidx.shift (letterLen l)) (by omega)
        (hB.shift _) hv'), pull_shift_shift]
    have hd : (fun i => drop (letterLen l) B (i - 1)) =
        drop (letterLen l) (fun i => B (i - 1)) := by
      funext i; simp only [drop]; congr 1; ring
    rw [hd]
    refine pull_congr (fun i => ?_) _ _
    simp only [Reidx.shift_apply]; ring

theorem face_cons_gt (l : Letter) (u : List Letter) {k : ℤ} (hk : (letterLen l : ℤ) < k) (c : X)
    (L : ℤ → X) (hL : Tame (S.lift L)) (w : ℤ → ℝ) :
    pull (Reidx.degen k) (S.evList (l :: u) (insL k c L)) w =
      (-1 : ℤ) ^ (listLen u * letterPar l) • (S.letterForm l (trunc (letterLen l) L) w *
        pull (Reidx.shift (letterLen l)) (pull (Reidx.degen (k - letterLen l))
          (S.evList u (insL (k - letterLen l) c (drop (letterLen l) L)))) w) := by
  rw [S.evList_cons_eq, pull_zsmul', pull_mul', S.futureFace_letter l hk c L hL w, drop_insL,
    pull_degen_shift]

def faceL : ℕ → List Letter → Form X ℝ
  | _, [] => fun _ _ => 1
  | k, .h :: u => if k = 1 then fun L w => ((-1 : ℤ) ^ (listLen u * letterPar .h)) • S.evList u L w
      else fun L w => ((-1 : ℤ) ^ (listLen u * letterPar .h)) •
        concat (letterLen .h) (S.letterForm .h) (faceL (k - letterLen .h) u) L w
  | k, .y :: u => if k = 1 then 0 else fun L w => ((-1 : ℤ) ^ (listLen u * letterPar .y)) •
        concat (letterLen .y) (S.letterForm .y) (faceL (k - letterLen .y) u) L w
  | k, .o :: u => fun L w => ((-1 : ℤ) ^ (listLen u * letterPar .o)) •
        concat (letterLen .o) (S.letterForm .o) (faceL (k - letterLen .o) u) L w

theorem face_evList (u : List Letter) : ∀ (k : ℕ) (c : X) (L : ℤ → X) (w : ℤ → ℝ), 1 ≤ k →
    Tame (S.lift L) → OpenCuts w →
    pull (Reidx.degen k) (S.evList u (insL k c L)) w = S.faceL k u L w := by
  induction u with
  | nil => intro k c L w _ _ _; exact pull_one' _ _
  | cons l u ih =>
    intro k c L w hk hL hw
    have hih : ∀ j : ℕ, 1 ≤ j → pull (Reidx.shift (letterLen l)) (pull (Reidx.degen j)
        (S.evList u (insL j c (drop (letterLen l) L)))) w =
        pull (Reidx.shift (letterLen l)) (S.faceL j u (drop (letterLen l) L)) w := fun j hj =>
      pull_congr_pt (π := Reidx.shift (letterLen l)) (v := w)
        (ih j c (drop (letterLen l) L) (w ∘ Reidx.shift (letterLen l)) hj (hL.shift _)
          (openCuts_shift hw (Nat.cast_nonneg _)))
    have hgt : letterLen l < k → pull (Reidx.degen k) (S.evList (l :: u) (insL k c L)) w =
        (-1 : ℤ) ^ (listLen u * letterPar l) • (S.letterForm l (trunc (letterLen l) L) w *
          pull (Reidx.shift (letterLen l))
            (S.faceL (k - letterLen l) u (drop (letterLen l) L)) w) := by
      intro hlk
      rw [S.face_cons_gt l u (k := (k : ℤ)) (by exact_mod_cast hlk) c L hL w]
      have e : (k : ℤ) - (letterLen l : ℤ) = ((k - letterLen l : ℕ) : ℤ) := by omega
      rw [e, hih (k - letterLen l) (by omega)]
    cases l with
    | h =>
      rcases Nat.lt_or_ge 1 k with hk1 | hk1
      · rw [hgt (by simp only [letterLen]; omega)]
        simp only [faceL, show k ≠ 1 by omega, ↓reduceIte]
        rfl
      · obtain rfl : k = 1 := by omega
        rw [S.evList_cons_eq, pull_zsmul', pull_mul', drop_insL, pull_degen_shift]
        have h0 : ((1 : ℕ) : ℤ) - ((letterLen .h : ℕ) : ℤ) = 0 := by simp [letterLen]
        have hv : OpenCuts ((w ∘ Reidx.shift ((letterLen .h : ℕ) : ℤ)) ∘ Reidx.shift (-1)) := by
          have e : (w ∘ Reidx.shift ((letterLen .h : ℕ) : ℤ)) ∘ Reidx.shift (-1) = w := by
            funext i; simp [letterLen]
          rw [e]; exact hw
        rw [h0, pull_congr_pt (π := Reidx.shift (letterLen .h)) (v := w)
          (S.pastFace_evList u 0 c (drop (letterLen .h) L) (w ∘ Reidx.shift (letterLen .h))
            le_rfl (hL.shift _) hv), pull_shift_shift]
        have h1 : pull (Reidx.degen ((1 : ℕ) : ℤ))
            (S.letterForm .h (trunc (letterLen .h) (insL ((1 : ℕ) : ℤ) c L))) w = 1 :=
          pull_one' _ _
        have h2 : (fun i => drop (letterLen .h) L (i - 1)) = L := by
          funext i; simp [drop, letterLen]
        have h3 : (-1 : ℤ) + ((letterLen .h : ℕ) : ℤ) = 0 := by simp [letterLen]
        rw [h1, h2, h3, pull_shift_zero, one_mul]
        rfl
    | y =>
      rcases Nat.lt_or_ge 1 k with hk1 | hk1
      · rw [hgt (by simp only [letterLen]; omega)]
        simp only [faceL, show k ≠ 1 by omega, ↓reduceIte]
        rfl
      · obtain rfl : k = 1 := by omega
        rw [S.evList_cons_eq, pull_zsmul', pull_mul']
        have h1 : pull (Reidx.degen ((1 : ℕ) : ℤ))
            (S.letterForm .y (trunc (letterLen .y) (insL ((1 : ℕ) : ℤ) c L))) w = 0 :=
          S.face1_y c L hL w
        rw [h1, zero_mul, smul_zero]
        rfl
    | o =>
      rw [hgt (by simp only [letterLen]; omega)]
      rfl

theorem faceL_h_one (u : List Letter) :
    S.faceL 1 (.h :: u) = (-1 : ℤ) ^ listLen u • S.evList u := by
  funext L w
  show ((-1 : ℤ) ^ (listLen u * letterPar .h)) • S.evList u L w =
    ((-1 : ℤ) ^ listLen u • S.evList u) L w
  simp only [letterPar, mul_one, Pi.smul_apply]

theorem faceL_h_succ (u : List Letter) (j : ℕ) :
    S.faceL (j + 1 + 1) (.h :: u) =
      (-1 : ℤ) ^ listLen u • concat 1 (S.letterForm .h) (S.faceL (j + 1) u) := by
  funext L w
  simp only [faceL, show j + 1 + 1 ≠ 1 by omega, ↓reduceIte, letterPar, letterLen, mul_one,
    Nat.add_sub_cancel, Pi.smul_apply]

theorem faceL_y_one (u : List Letter) : S.faceL 1 (.y :: u) = 0 := rfl

theorem faceL_y_succ (u : List Letter) (j : ℕ) :
    S.faceL (j + 1 + 1) (.y :: u) = concat 1 (S.letterForm .y) (S.faceL (j + 1) u) := by
  funext L w
  simp only [faceL, show j + 1 + 1 ≠ 1 by omega, ↓reduceIte, letterPar, letterLen, mul_zero,
    pow_zero, one_smul, Nat.add_sub_cancel]

theorem faceL_o (u : List Letter) (j : ℕ) :
    S.faceL j (.o :: u) = concat 0 (S.letterForm .o) (S.faceL j u) := by
  funext L w
  show ((-1 : ℤ) ^ (listLen u * letterPar .o)) •
    concat (letterLen .o) (S.letterForm .o) (S.faceL (j - letterLen .o) u) L w =
      concat 0 (S.letterForm .o) (S.faceL j u) L w
  simp only [letterPar, letterLen, mul_zero, pow_zero, one_smul, Nat.sub_zero]

theorem faceSum_evList (u : List Letter) :
    ∑ k ∈ Finset.range (listLen u), ((-1 : ℤ) ^ (k + 1)) • S.faceL (k + 1) u =
      (-(-1 : ℤ) ^ listLen u) • S.ev (d₁ (wordOf (FreeMonoid.ofList u))) := by
  induction u with
  | nil =>
    have h0 : listLen ([] : List Letter) = 0 := rfl
    rw [h0, Finset.sum_range_zero, FreeMonoid.ofList_nil, wordOf_one, d₁_one, ev_zero, smul_zero]
  | cons l u ih =>
    have hd := d₁_wordOf_mem u
    have hEW : S.ev (wordOf (FreeMonoid.ofList u)) = S.evList u := by rw [ev_wordOf]; rfl
    cases l with
    | h =>
      have hn : listLen (.h :: u) = listLen u + 1 := by
        rw [listLen_cons]; simp only [letterLen]; omega
      have key : ((-1 : ℤ) ^ ((listLen u - 1) * letterPar .h)) •
          concat (letterLen .h) (S.letterForm .h) (S.ev (d₁ (wordOf (FreeMonoid.ofList u)))) =
          -((-1 : ℤ) ^ listLen u •
            concat 1 (S.letterForm .h) (S.ev (d₁ (wordOf (FreeMonoid.ofList u))))) := by
        rcases Nat.eq_zero_or_pos (listLen u) with hq | hq
        · simp only [hd.2 hq, ev_zero, concat_zero_right, smul_zero, neg_zero]
        · obtain ⟨n', hn'⟩ : ∃ n', listLen u = n' + 1 := ⟨listLen u - 1, by omega⟩
          rw [hn', Nat.add_sub_cancel]
          simp only [letterPar, letterLen, mul_one]
          rw [pow_succ, mul_neg_one, neg_smul, neg_neg]
      have hs : ∑ k ∈ Finset.range (listLen u),
          ((-1 : ℤ) ^ (k + 1 + 1)) • S.faceL (k + 1 + 1) (.h :: u) =
          (-(-1 : ℤ) ^ listLen u) • concat 1 (S.letterForm .h)
            (∑ k ∈ Finset.range (listLen u), ((-1 : ℤ) ^ (k + 1)) • S.faceL (k + 1) u) := by
        rw [← concat_faceSum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [faceL_h_succ]
        module
      rw [hn, Finset.sum_range_succ', wordOf_cons, d₁_mul, d₁_h, par_gen_h, neg_one_mul, neg_mul,
        ev_add, ev_neg, ev_neg, hEW, S.ev_gen_mul .h hd.1, key, zero_add, pow_one, faceL_h_one,
        hs, ih, concat_smul_right]
      module
    | y =>
      have hn : listLen (.y :: u) = listLen u + 1 := by
        rw [listLen_cons]; simp only [letterLen]; omega
      have hs : ∑ k ∈ Finset.range (listLen u),
          ((-1 : ℤ) ^ (k + 1 + 1)) • S.faceL (k + 1 + 1) (.y :: u) =
          -concat 1 (S.letterForm .y)
            (∑ k ∈ Finset.range (listLen u), ((-1 : ℤ) ^ (k + 1)) • S.faceL (k + 1) u) := by
        rw [← concat_faceSum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [faceL_y_succ]
        module
      rw [hn, Finset.sum_range_succ', wordOf_cons, d₁_mul, d₁_y, zero_mul]
      simp only [zero_add]
      rw [par_gen_y, S.ev_gen_mul .y hd.1, faceL_y_one, smul_zero, add_zero, hs, ih,
        concat_smul_right]
      simp only [letterPar, letterLen, mul_zero, pow_zero, one_smul]
      module
    | o =>
      have hn : listLen (.o :: u) = listLen u := by
        rw [listLen_cons]; simp only [letterLen]; omega
      rw [hn, wordOf_cons, d₁_mul, d₁_o, zero_mul, zero_add, par_gen_o, S.ev_gen_mul .o hd.1]
      simp only [faceL_o]
      rw [concat_faceSum, ih, concat_smul_right]
      simp only [letterPar, letterLen, mul_zero, pow_zero, one_smul]

def faceE (k : ℕ) (a : Word) : Form X ℝ := fun L w =>
  MonoidAlgebra.coeff (FreeAlgebra.equivMonoidAlgebraFreeMonoid a) |>.sum fun u c =>
    c • S.faceL k (FreeMonoid.toList u) L w

theorem faceE_wordOf (k : ℕ) (z : FreeMonoid Letter) :
    S.faceE k (wordOf z) = S.faceL k z.toList := by
  funext L w
  simp only [faceE, equiv_wordOf, MonoidAlgebra.coeff_single]
  rw [Finsupp.sum_single_index (by simp), one_smul]

theorem faceE_add (k : ℕ) (a b : Word) : S.faceE k (a + b) = S.faceE k a + S.faceE k b := by
  funext L w
  simp only [faceE, map_add, MonoidAlgebra.coeff_add, Pi.add_apply]
  exact Finsupp.sum_add_index' (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)

theorem faceE_zsmul (k : ℕ) (c : ℤ) (a : Word) : S.faceE k (c • a) = c • S.faceE k a := by
  funext L w
  simp only [faceE, map_zsmul, MonoidAlgebra.coeff_smul, Pi.smul_apply]
  rw [Finsupp.sum_smul_index' (by simp), Finsupp.smul_sum]
  simp only [smul_eq_mul, mul_smul]

theorem faceE_zero (k : ℕ) : S.faceE k 0 = 0 := by
  funext L w
  simp [faceE]

theorem face_ev (x : Word) {k : ℕ} (hk : 1 ≤ k) (c : X) (L : ℤ → X) (w : ℤ → ℝ)
    (hL : Tame (S.lift L)) (hw : OpenCuts w) :
    pull (Reidx.degen k) (S.ev x (insL k c L)) w = S.faceE k x L w := by
  rw [ev_fun]
  simp only [faceE, Finsupp.sum]
  rw [pull_sum']
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [pull_zsmul', S.face_evList _ k c L w hk hL hw]

theorem faceSum_ev {m : ℕ} {x : Word} (hx : x ∈ Homog m) :
    ∑ k ∈ Finset.range m, ((-1 : ℤ) ^ (k + 1)) • S.faceE (k + 1) x =
      (-(-1 : ℤ) ^ m) • S.ev (d₁ x) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨z, hω, rfl⟩ := hx
    have h := S.faceSum_evList z.toList
    rw [FreeMonoid.ofList_toList, hω] at h
    simp only [faceE_wordOf]
    exact h
  | zero => simp only [faceE_zero, smul_zero, Finset.sum_const_zero, map_zero, ev_zero]
  | add a b _ _ ha hb =>
    simp only [faceE_add, smul_add, Finset.sum_add_distrib, map_add, ev_add]
    rw [ha, hb]
  | smul c a _ ha =>
    have e : ∀ k : ℕ, ((-1 : ℤ) ^ (k + 1)) • S.faceE (k + 1) (c • a) =
        c • (((-1 : ℤ) ^ (k + 1)) • S.faceE (k + 1) a) := fun k => by
      rw [faceE_zsmul, smul_comm]
    simp only [e]
    rw [← Finset.smul_sum, ha, map_zsmul, ev_zsmul, smul_comm]

end Setting

end Bost.Index
