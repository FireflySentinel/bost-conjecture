module

public import Bost.Index.Words

@[expose] public section

noncomputable section

namespace Bost.Index

open PowerSeries Word

abbrev Ser := PowerSeries Word

namespace Ser

def D (a : Ser) : Ser := mk fun n => d₀ (coeff n a) + d₁ (coeff (n + 1) a)

def E : Ser →+* Ser := PowerSeries.map (par : Word →+* Word)

theorem coeff_D (a : Ser) (n : ℕ) :
    coeff n (D a) = d₀ (coeff n a) + d₁ (coeff (n + 1) a) := coeff_mk _ _

theorem coeff_E (a : Ser) (n : ℕ) : coeff n (E a) = par (coeff n a) := coeff_map _ _ _

def Good (a : Ser) : Prop := d₁ (coeff 0 a) = 0

theorem D_add (a b : Ser) : D (a + b) = D a + D b := by
  ext n; simp only [coeff_D, map_add]; abel

theorem D_neg (a : Ser) : D (-a) = -D a := by
  ext n; simp only [coeff_D, map_neg]; abel

theorem D_sub (a b : Ser) : D (a - b) = D a - D b := by
  rw [sub_eq_add_neg, D_add, D_neg, ← sub_eq_add_neg]

theorem D_mul {a b : Ser} (ha : Good a) (hb : Good b) : D (a * b) = D a * b + E a * D b := by
  ext n
  simp only [coeff_D, map_add, coeff_mul, coeff_E, map_sum, d₀_mul, d₁_mul,
    Finset.sum_add_distrib, add_mul, mul_add]
  rw [Finset.Nat.sum_antidiagonal_succ (f := fun p => d₁ (coeff p.1 a) * coeff p.2 b),
    Finset.Nat.sum_antidiagonal_succ' (f := fun p => par (coeff p.1 a) * d₁ (coeff p.2 b))]
  simp only [Good] at ha hb
  rw [ha, hb, zero_mul, mul_zero, zero_add, zero_add]
  abel

theorem D_D (a : Ser) : D (D a) = C (gen .o) * a - a * C (gen .o) := by
  ext n
  simp only [coeff_D, map_add, map_sub, coeff_C_mul, coeff_mul_C]
  have h₁ := d₀_d₁ (coeff (n + 1) a)
  rw [d₀_d₀, d₁_d₁]
  calc gen .o * coeff n a - coeff n a * gen .o + d₀ (d₁ (coeff (n + 1) a)) +
        (d₁ (d₀ (coeff (n + 1) a)) + 0)
      = gen .o * coeff n a - coeff n a * gen .o + (d₀ (d₁ (coeff (n + 1) a)) +
        d₁ (d₀ (coeff (n + 1) a))) := by abel
    _ = gen .o * coeff n a - coeff n a * gen .o := by rw [h₁, add_zero]

theorem D_C (u : Word) : D (C u) = C (d₀ u) := by
  ext n
  rw [coeff_D, coeff_C, coeff_C, coeff_C]
  rcases n with _ | n
  · simp
  · simp

theorem coeff_zero_mul' (a b : Ser) : coeff 0 (a * b) = coeff 0 a * coeff 0 b := by
  simp [coeff_mul]

theorem good_mul {a b : Ser} (ha : Good a) (hb : Good b) : Good (a * b) := by
  simp only [Good, coeff_zero_mul', d₁_mul] at *
  rw [ha, hb, zero_mul, mul_zero, add_zero]

theorem good_add {a b : Ser} (ha : Good a) (hb : Good b) : Good (a + b) := by
  simp only [Good, map_add] at *
  rw [ha, hb, add_zero]

theorem good_neg {a : Ser} (ha : Good a) : Good (-a) := by
  simp only [Good, map_neg] at *
  rw [ha, neg_zero]

theorem good_sub {a b : Ser} (ha : Good a) (hb : Good b) : Good (a - b) := by
  rw [sub_eq_add_neg]; exact good_add ha (good_neg hb)

theorem good_D {a : Ser} (ha : Good a) : Good (D a) := by
  simp only [Good, coeff_D, map_add, d₁_d₁, add_zero] at *
  have h := d₀_d₁ (coeff 0 a)
  rw [ha, map_zero, zero_add] at h
  exact h

theorem good_X_mul (a : Ser) : Good (X * a) := by
  simp [Good]

def hh : Ser := X * C (gen .h)

def yy : Ser := X * C (gen .y)

def oo : Ser := C (gen .o)

theorem good_hh : Good hh := good_X_mul _

theorem coeff_X_C (u : Word) (n : ℕ) : coeff n (X * C u) = if n = 1 then u else 0 := by
  rcases n with _ | n
  · simp
  · rw [coeff_succ_X_mul, coeff_C]; simp

theorem D_hh : D hh = yy - 1 := by
  ext n
  rw [coeff_D, hh, yy, coeff_X_C, coeff_X_C, map_sub, coeff_X_C, coeff_one]
  rcases n with _ | _ | n <;> simp

theorem D_oo : D oo = 0 := by
  rw [oo, D_C, d₀_o, map_zero]

theorem D_one : D 1 = 0 := by
  have h1 : (1 : Ser) = C 1 := (map_one C).symm
  rw [h1, D_C, d₀_one, map_zero]

theorem E_hh : E hh = -hh := by
  simp [hh, E, map_mul]

def k : ℕ → Word
  | 0 => gen .o - 1
  | 1 => gen .y * (gen .o - 1)
  | n + 2 => gen .y * k (n + 1) + gen .h * gen .h *
      ∑ i ∈ Finset.range (n + 1), k (min i n) * k (n - i)
termination_by n => n
decreasing_by all_goals omega

def K : Ser := mk k

theorem coeff_K (n : ℕ) : coeff n K = k n := coeff_mk _ _

theorem coeff_X_C_mul_succ (u : Word) (P : Ser) (n : ℕ) :
    coeff (n + 1) (X * C u * P) = u * coeff n P := by
  rw [mul_assoc, coeff_succ_X_mul, coeff_C_mul]

theorem coeff_X_C_mul_zero (u : Word) (P : Ser) : coeff 0 (X * C u * P) = 0 := by
  rw [mul_assoc, coeff_zero_X_mul]

theorem K_fixed : K = C (gen .o - 1) + yy * K + hh * hh * K * K := by
  ext n
  rw [mul_assoc (hh * hh), mul_assoc hh, yy, hh]
  match n with
  | 0 => simp [coeff_K, k]
  | 1 =>
    rw [map_add, map_add, coeff_X_C_mul_succ, coeff_X_C_mul_succ, coeff_X_C_mul_zero]
    simp [coeff_K, k]
  | n + 2 =>
    simp only [map_add, coeff_K, coeff_X_C_mul_succ, coeff_C, Nat.succ_ne_zero, ite_false,
      zero_add]
    rw [k, mul_assoc (gen .h) (gen .h), coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i K * coeff j K) n]
    congr 3
    exact Finset.sum_congr rfl fun i hi => by
      simp [coeff_K, min_eq_left (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]

theorem par_k (n : ℕ) : par (k n) = k n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => simp [k]
    | 1 => simp [k]
    | n + 2 =>
      rw [k, map_add, map_mul, map_mul, map_mul, map_sum, par_gen_y, par_gen_h,
        ih (n + 1) (by omega), neg_mul_neg]
      congr 2
      exact Finset.sum_congr rfl fun i hi => by
        rw [map_mul, ih _ (by omega), ih _ (by omega)]

theorem E_K : E K = K := by
  ext n; rw [coeff_E, coeff_K, par_k]

theorem good_K : Good K := by
  simp [Good, coeff_K, k]

def W : Ser := hh * K

theorem good_W : Good W := good_mul good_hh good_K

theorem E_W : E W = -W := by
  rw [W, map_mul, E_hh, E_K, neg_mul]

def F : Ser := oo - 1 + D W + W * W

def G : Ser := D K + W * K - K * W

theorem good_G : Good G :=
  good_sub (good_add (good_D good_K) (good_mul good_W good_K)) (good_mul good_K good_W)

theorem D_W : D W = (yy - 1) * K - hh * D K := by
  rw [W, D_mul good_hh good_K, D_hh, E_hh, neg_mul, ← sub_eq_add_neg]

theorem F_eq : F = -(hh * G) := by
  have hfix : oo - 1 = K - yy * K - hh * hh * K * K := by
    have := K_fixed
    rw [map_sub, map_one] at this
    rw [oo]
    calc C (gen .o) - 1 = (C (gen .o) - 1 + yy * K + hh * hh * K * K) - yy * K
          - hh * hh * K * K := by abel
      _ = K - yy * K - hh * hh * K * K := by rw [← this]
  rw [F, G, D_W, hfix, W]
  noncomm_ring

theorem bianchi : D F + W * F - F * W = 0 := by
  have h1 : D F = oo * W - W * oo + (D W * W - W * D W) := by
    rw [F, D_add, D_add, D_sub, D_oo, D_one, D_D, D_mul good_W good_W, E_W, oo]
    noncomm_ring
  rw [h1, F]
  noncomm_ring

theorem D_G : D G = F * K - K * F - W * G - G * W := by
  rw [G, D_sub, D_add, D_D, D_mul good_W good_K, D_mul good_K good_W, E_W, E_K, F]
  rw [oo]
  noncomm_ring

theorem vanish {A B C' P : Ser} (hA : coeff 0 A = 0) (hB : coeff 0 B = 0)
    (hP : P = A * P + B * P * C') : P = 0 := by
  ext n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have key : ∀ (Q : Ser), coeff 0 Q = 0 → ∀ m ≤ n, coeff m (Q * P) = 0 := by
      intro Q hQ m hm
      rw [coeff_mul]
      refine Finset.sum_eq_zero fun p hp => ?_
      rw [Finset.mem_antidiagonal] at hp
      rcases Nat.eq_zero_or_pos p.1 with h | h
      · rw [h, hQ, zero_mul]
      · rw [ih p.2 (by omega), map_zero, mul_zero]
    have h3 : coeff n (B * P * C') = 0 := by
      rw [coeff_mul]
      refine Finset.sum_eq_zero fun p hp => ?_
      rw [Finset.mem_antidiagonal] at hp
      rw [key B hB p.1 (by omega), zero_mul]
    rw [hP, map_add, key A hA n le_rfl, h3, add_zero, map_zero]

theorem G_eq_zero : G = 0 := by
  have hZ : D (hh * G) + W * (hh * G) - hh * G * W = 0 := by
    have h := bianchi
    rw [F_eq, D_neg] at h
    have h' : -(D (hh * G) + W * (hh * G) - hh * G * W) = 0 := by
      rw [← h]; noncomm_ring
    exact neg_eq_zero.mp h'
  rw [D_mul good_hh good_G, D_hh, E_hh, D_G, F_eq] at hZ
  refine vanish (A := yy + hh * W + W * hh - hh * K * hh) (B := hh * hh) (C' := K) ?_ ?_ ?_
  · simp [hh, yy, W]
  · simp [coeff_zero_mul', hh]
  · rw [← sub_eq_zero]
    calc G - ((yy + hh * W + W * hh - hh * K * hh) * G + hh * hh * G * K)
        = -((yy - 1) * G + -hh * (-(hh * G) * K - K * -(hh * G) - W * G - G * W) +
            W * (hh * G) - hh * G * W) := by noncomm_ring
      _ = 0 := by rw [hZ, neg_zero]

theorem F_eq_zero : F = 0 := by
  rw [F_eq, G_eq_zero, mul_zero, neg_zero]

def w : ℕ → Word
  | 0 => 0
  | n + 1 => gen .h * k n

theorem coeff_W (n : ℕ) : coeff n W = w n := by
  rcases n with _ | n
  · simp [W, hh, w, mul_assoc]
  · rw [W, hh, coeff_X_C_mul_succ, coeff_K]; rfl

theorem identity (n : ℕ) :
    (if n = 0 then gen .o - 1 else 0) + (d₀ (w n) + d₁ (w (n + 1))) +
      ∑ p ∈ Finset.antidiagonal n, w p.1 * w p.2 = 0 := by
  have h := congrArg (coeff n) F_eq_zero
  rw [F, map_add, map_add, map_sub, coeff_D, coeff_mul, oo, coeff_C, coeff_one, coeff_W,
    coeff_W, map_zero] at h
  simp only [coeff_W] at h
  have hi : (if n = 0 then gen .o - 1 else 0) =
      (if n = 0 then gen .o else 0) - (if n = 0 then (1 : Word) else 0) := by
    split_ifs <;> simp
  rw [hi]
  exact h

end Ser

end Bost.Index
