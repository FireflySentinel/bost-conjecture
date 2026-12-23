module

public import Bost.Analytic.HilbertModuleComplete

@[expose] public section

noncomputable section
open Filter Topology

namespace Bost.KK.Amplify

open Analytic

variable {𝕜 B C : Type*} [RCLike 𝕜]
  [NonUnitalNormedRing B] [StarRing B] [CStarRing B] [NormedSpace 𝕜 B] [StarModule 𝕜 B]
  [NonUnitalNormedRing C] [StarRing C] [CStarRing C] [NormedSpace 𝕜 C] [StarModule 𝕜 C]

omit [StarModule 𝕜 B] in
theorem inner_sub_left' (M : HilbertModule 𝕜 B) (x y z : M.V) :
    M.inner (x - y) z = M.inner x z - M.inner y z := by
  rw [← M.inner_star, M.inner_sub_right, star_sub, M.inner_star, M.inner_star]

omit [StarModule 𝕜 B] in
theorem continuous_inner_left (M : HilbertModule 𝕜 B) (u : M.V) :
    Continuous fun x : M.V => M.inner x u :=
  (continuous_star.comp (M.innerCLM u).continuous).congr fun x => M.inner_star u x

omit [StarModule 𝕜 B] in
theorem isAdjoint_sub {M : HilbertModule 𝕜 B} {S S' R R' : M.V →L[𝕜] M.V} (h : M.IsAdjoint S R)
    (k : M.IsAdjoint S' R') : M.IsAdjoint (S - S') (R - R') := by
  intro x y
  rw [sub_apply, sub_apply, inner_sub_left',
    M.inner_sub_right, h x y, k x y]

omit [StarModule 𝕜 B] in
theorem norm_rankOne_le (M : HilbertModule 𝕜 B) (x y : M.V) : ‖M.rankOne x y‖ ≤ ‖x‖ * ‖y‖ :=
  LinearMap.mkContinuous_norm_le _ (by positivity) _

omit [StarModule 𝕜 B] in
theorem rankOne_sub_rankOne (M : HilbertModule 𝕜 B) (x x' y y' : M.V) :
    M.rankOne x y - M.rankOne x' y' = M.rankOne (x - x') y + M.rankOne x' (y - y') := by
  ext z
  simp only [sub_apply, add_apply, M.rankOne_apply,
    map_sub, inner_sub_left']
  abel

omit [StarModule 𝕜 B] in
theorem isAdjoint_pow {M : HilbertModule 𝕜 B} {A : M.V →L[𝕜] M.V} (hA : M.IsAdjoint A A)
    (n : ℕ) : M.IsAdjoint (A ^ n) (A ^ n) := by
  induction n with
  | zero => intro x y; simp
  | succ n ih =>
    have h := ih.mul hA
    rw [← pow_succ, ← pow_succ'] at h
    exact h

omit [StarModule 𝕜 B] in
theorem norm_sq_le_of_isAdjoint {M : HilbertModule 𝕜 B} {A : M.V →L[𝕜] M.V}
    (hA : M.IsAdjoint A A) (v : M.V) : ‖A v‖ ^ 2 ≤ ‖v‖ * ‖A (A v)‖ := by
  rw [← M.inner_norm, hA v (A v)]
  exact M.inner_bound _ _

omit [StarModule 𝕜 B] in
theorem pow_two_pow_le {M : HilbertModule 𝕜 B} {A : M.V →L[𝕜] M.V} (hA : M.IsAdjoint A A)
    (v : M.V) (n : ℕ) : ‖A v‖ ^ 2 ^ n * ‖v‖ ≤ ‖v‖ ^ 2 ^ n * ‖(A ^ 2 ^ n) v‖ := by
  induction n with
  | zero => simp [mul_comm]
  | succ n ih =>
    have h2 := norm_sq_le_of_isAdjoint (isAdjoint_pow hA (2 ^ n)) v
    have hmul : (A ^ 2 ^ n) ((A ^ 2 ^ n) v) = (A ^ 2 ^ (n + 1)) v := by
      rw [pow_succ 2 n, mul_two, pow_add]
      rfl
    rw [hmul] at h2
    have key : (‖A v‖ ^ 2 ^ (n + 1) * ‖v‖) * ‖v‖ ≤
        (‖v‖ ^ 2 ^ (n + 1) * ‖(A ^ 2 ^ (n + 1)) v‖) * ‖v‖ := by
      calc (‖A v‖ ^ 2 ^ (n + 1) * ‖v‖) * ‖v‖ = (‖A v‖ ^ 2 ^ n * ‖v‖) ^ 2 := by
            rw [pow_succ 2 n, pow_mul]; ring
        _ ≤ (‖v‖ ^ 2 ^ n * ‖(A ^ 2 ^ n) v‖) ^ 2 := pow_le_pow_left₀ (by positivity) ih 2
        _ = ‖v‖ ^ 2 ^ (n + 1) * ‖(A ^ 2 ^ n) v‖ ^ 2 := by rw [pow_succ 2 n, pow_mul]; ring
        _ ≤ ‖v‖ ^ 2 ^ (n + 1) * (‖v‖ * ‖(A ^ 2 ^ (n + 1)) v‖) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = (‖v‖ ^ 2 ^ (n + 1) * ‖(A ^ 2 ^ (n + 1)) v‖) * ‖v‖ := by ring
    rcases (norm_nonneg v).eq_or_lt with hb | hb
    · rw [← hb]
      simp
    · exact le_of_mul_le_mul_right key hb

theorem norm_pow_apply_le {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] (L : E →L[𝕜] E)
    (m : ℕ) (e : E) : ‖(L ^ m) e‖ ≤ ‖L‖ ^ m * ‖e‖ := by
  induction m generalizing e with
  | zero => simp
  | succ m ih =>
    rw [pow_succ L m, mul_apply_eq_comp, pow_succ ‖L‖ m]
    calc ‖(L ^ m) (L e)‖ ≤ ‖L‖ ^ m * ‖L e‖ := ih _
      _ ≤ ‖L‖ ^ m * (‖L‖ * ‖e‖) := mul_le_mul_of_nonneg_left (L.le_opNorm e) (by positivity)
      _ = ‖L‖ ^ m * ‖L‖ * ‖e‖ := by ring

theorem le_of_pow_two_pow_bound {a b k s : ℝ} (_ha : 0 ≤ a) (hb : 0 < b) (hk : 0 ≤ k)
    (h : ∀ n : ℕ, a ^ 2 ^ n * b ≤ b ^ 2 ^ n * (k ^ 2 ^ n * s)) : a ≤ k * b := by
  by_contra hlt
  push Not at hlt
  have hxa : 0 < a := lt_of_le_of_lt (by positivity) hlt
  rcases hk.eq_or_lt with hk0 | hk0
  · have h1 := h 1
    rw [← hk0] at h1
    simp only [pow_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul,
      mul_zero] at h1
    have : 0 < a ^ 2 * b := by positivity
    linarith
  · set x := k * b with hx
    have hx0 : 0 < x := by positivity
    set ρ := a / x with hρ
    have hρ1 : 1 < ρ := (one_lt_div hx0).mpr hlt
    have hbound : ∀ n : ℕ, ρ ^ 2 ^ n * b ≤ s := by
      intro n
      have hxn : 0 < x ^ 2 ^ n := by positivity
      have hn := h n
      have hax : a = ρ * x := by rw [hρ, div_mul_cancel₀ _ hx0.ne']
      rw [hax, mul_pow] at hn
      have : x ^ 2 ^ n * (ρ ^ 2 ^ n * b) ≤ x ^ 2 ^ n * s := by
        calc x ^ 2 ^ n * (ρ ^ 2 ^ n * b) = ρ ^ 2 ^ n * x ^ 2 ^ n * b := by ring
          _ ≤ b ^ 2 ^ n * (k ^ 2 ^ n * s) := hn
          _ = x ^ 2 ^ n * s := by rw [hx, mul_pow]; ring
      exact le_of_mul_le_mul_left this hxn
    obtain ⟨n, hn⟩ := exists_nat_gt (s / (b * (ρ - 1)))
    have hρ0 : 0 < ρ - 1 := by linarith
    have hbern := one_add_mul_le_pow (show (-2 : ℝ) ≤ ρ - 1 by linarith) (2 ^ n)
    rw [add_sub_cancel] at hbern
    have h2n : (n : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) := by exact_mod_cast (Nat.lt_two_pow_self).le
    have h3 : s < b * (n * (ρ - 1)) := by
      rw [div_lt_iff₀ (by positivity)] at hn
      linarith
    have h4 : b * (n * (ρ - 1)) ≤ ρ ^ 2 ^ n * b := by
      have : (n : ℝ) * (ρ - 1) ≤ ρ ^ 2 ^ n := by
        calc (n : ℝ) * (ρ - 1) ≤ ((2 ^ n : ℕ) : ℝ) * (ρ - 1) :=
              mul_le_mul_of_nonneg_right h2n hρ0.le
          _ ≤ 1 + ((2 ^ n : ℕ) : ℝ) * (ρ - 1) := by linarith
          _ ≤ ρ ^ 2 ^ n := hbern
      nlinarith
    linarith [hbound n]

variable {M : HilbertModule 𝕜 B} {N : HilbertModule 𝕜 C} {η : B →⋆ₙₐ[𝕜] C}
  {T : M.V →L[𝕜] (C →L[𝕜] N.V)}

omit [StarModule 𝕜 B] [StarModule 𝕜 C] in
theorem mem_of_dense
    (hd : Dense (Submodule.span 𝕜 (Set.range fun p : M.V × C => T p.1 p.2) : Set N.V))
    (S : Submodule 𝕜 N.V) (hS : IsClosed (S : Set N.V)) (h : ∀ e c, T e c ∈ S) (x : N.V) :
    x ∈ S := by
  have hle : Submodule.span 𝕜 (Set.range fun p : M.V × C => T p.1 p.2) ≤ S :=
    Submodule.span_le.mpr (by rintro _ ⟨⟨e, c⟩, rfl⟩; exact h e c)
  have hcl := closure_minimal (SetLike.coe_subset_coe.mpr hle) hS
  exact hcl (by rw [hd.closure_eq]; exact Set.mem_univ x)

omit [StarModule 𝕜 B] in
theorem eq_of_inner_T
    (hd : Dense (Submodule.span 𝕜 (Set.range fun p : M.V × C => T p.1 p.2) : Set N.V))
    {v w : N.V} (h : ∀ e c, N.inner (T e c) v = N.inner (T e c) w) : v = w := by
  let S : Submodule 𝕜 N.V :=
    { carrier := {x | N.inner x v = N.inner x w}
      add_mem' := fun {x y} hx hy => by
        simp only [Set.mem_ofPred_eq, N.inner_add_left] at hx hy ⊢
        rw [hx, hy]
      zero_mem' := by simp
      smul_mem' := fun r x hx => by
        simp only [Set.mem_ofPred_eq, N.inner_smul_left] at hx ⊢
        rw [hx] }
  have hS : IsClosed (S : Set N.V) :=
    isClosed_eq (continuous_inner_left N v) (continuous_inner_left N w)
  exact N.eq_of_inner_eq fun x => mem_of_dense hd S hS h x

omit [StarModule 𝕜 B] [StarModule 𝕜 C] in
theorem ext_of_T
    (hd : Dense (Submodule.span 𝕜 (Set.range fun p : M.V × C => T p.1 p.2) : Set N.V))
    {Y Y' : N.V →L[𝕜] N.V} (h : ∀ e c, Y (T e c) = Y' (T e c)) : Y = Y' := by
  ext x
  have hx := mem_of_dense hd ((Y - Y').ker) (Y - Y').isClosed_ker
    (fun e c => by
      change (Y - Y') (T e c) = 0
      rw [sub_apply, h, sub_self]) x
  change (Y - Y') x = 0 at hx
  exact sub_eq_zero.mp hx

variable (hT : ∀ e e' c c', N.inner (T e c) (T e' c') = star c * (η (M.inner e e') * c'))
  (hd : Dense (Submodule.span 𝕜 (Set.range fun p : M.V × C => T p.1 p.2) : Set N.V))
  (hη : ∀ b, ‖η b‖ ≤ ‖b‖)

omit [StarModule 𝕜 B] in
include hT hd in
theorem T_right (e : M.V) (c c' : C) : T e (c * c') = N.right c' (T e c) := by
  apply eq_of_inner_T hd
  intro e₁ c₁
  rw [N.inner_right, hT, hT]
  simp only [mul_assoc]

omit [StarModule 𝕜 B] in
include hT hd in
theorem T_balanced (e : M.V) (b : B) (c : C) : T (M.right b e) c = T e (η b * c) := by
  apply eq_of_inner_T hd
  intro e₁ c₁
  rw [hT, hT, M.inner_right, map_mul]
  simp only [mul_assoc]

include hT hη in
omit [StarModule 𝕜 B] [StarModule 𝕜 C] in
theorem norm_T_le (e : M.V) (c : C) : ‖T e c‖ ≤ ‖e‖ * ‖c‖ := by
  have h : ‖T e c‖ ^ 2 ≤ (‖e‖ * ‖c‖) ^ 2 := by
    rw [← N.inner_norm, hT]
    calc ‖star c * (η (M.inner e e) * c)‖ ≤ ‖star c‖ * (‖η (M.inner e e)‖ * ‖c‖) :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ ‖c‖ * (‖e‖ ^ 2 * ‖c‖) := by
          rw [norm_star]
          gcongr
          exact (hη _).trans (M.inner_norm e).le
      _ = (‖e‖ * ‖c‖) ^ 2 := by ring
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp h

omit [StarModule 𝕜 B] in
include hT hd in
theorem adjoint_T {Y Y' : N.V →L[𝕜] N.V} (hY : N.IsAdjoint Y Y') {K K' : M.V →L[𝕜] M.V}
    (hK : M.IsAdjoint K K') (h : ∀ e c, Y (T e c) = T (K e) c) (e : M.V) (c : C) :
    Y' (T e c) = T (K' e) c := by
  apply eq_of_inner_T hd
  intro e₁ c₁
  rw [← hY, h, hT, hT, hK]

omit [StarModule 𝕜 B] in
include hT hd hη in
theorem norm_le_of_intertwine {Y Y' : N.V →L[𝕜] N.V} (hY : N.IsAdjoint Y Y')
    {K K' : M.V →L[𝕜] M.V} (hK : M.IsAdjoint K K') (h : ∀ e c, Y (T e c) = T (K e) c) :
    ‖Y‖ ≤ ‖K‖ := by
  have h' := adjoint_T hT hd hY hK h
  have hA : N.IsAdjoint (Y' * Y) (Y' * Y) := hY.symm.mul hY
  have hAL : ∀ m e c, ((Y' * Y) ^ m) (T e c) = T (((K' * K) ^ m) e) c := by
    intro m
    induction m with
    | zero => intro e c; simp
    | succ m ih =>
      intro e c
      simp only [pow_succ, mul_apply_eq_comp, h, h', ih]
  have hspan : ∀ v ∈ Submodule.span 𝕜 (Set.range fun p : M.V × C => T p.1 p.2),
      ‖(Y' * Y) v‖ ≤ ‖K' * K‖ * ‖v‖ := by
    intro v hv
    let S : Submodule 𝕜 N.V :=
      { carrier := {v | ∃ s : ℝ, ∀ m : ℕ, ‖((Y' * Y) ^ m) v‖ ≤ ‖K' * K‖ ^ m * s}
        add_mem' := by
          rintro v w ⟨s, hs⟩ ⟨t, ht⟩
          exact ⟨s + t, fun m => by
            rw [map_add, mul_add]
            exact (norm_add_le _ _).trans (add_le_add (hs m) (ht m))⟩
        zero_mem' := ⟨0, fun m => by rw [map_zero, norm_zero, mul_zero]⟩
        smul_mem' := by
          rintro r v ⟨s, hs⟩
          exact ⟨‖r‖ * s, fun m => by
            rw [map_smul, norm_smul, mul_left_comm]
            exact mul_le_mul_of_nonneg_left (hs m) (norm_nonneg r)⟩ }
    have hgen : Submodule.span 𝕜 (Set.range fun p : M.V × C => T p.1 p.2) ≤ S :=
      Submodule.span_le.mpr (by
        rintro _ ⟨⟨e, c⟩, rfl⟩
        exact ⟨‖e‖ * ‖c‖, fun m => by
          change ‖((Y' * Y) ^ m) (T e c)‖ ≤ _
          rw [hAL m e c]
          calc ‖T (((K' * K) ^ m) e) c‖ ≤ ‖((K' * K) ^ m) e‖ * ‖c‖ := norm_T_le hT hη _ _
            _ ≤ ‖K' * K‖ ^ m * ‖e‖ * ‖c‖ :=
                mul_le_mul_of_nonneg_right (norm_pow_apply_le _ _ _) (norm_nonneg _)
            _ = ‖K' * K‖ ^ m * (‖e‖ * ‖c‖) := by ring⟩)
    obtain ⟨s, hs⟩ := hgen hv
    rcases (norm_nonneg v).eq_or_lt with hb | hb
    · have hv0 : v = 0 := norm_eq_zero.mp hb.symm
      simp [hv0]
    · refine le_of_pow_two_pow_bound (s := s) (norm_nonneg _) hb (norm_nonneg _) fun n => ?_
      exact (pow_two_pow_le hA v n).trans (mul_le_mul_of_nonneg_left (hs _) (by positivity))
  have hall : ∀ v, ‖(Y' * Y) v‖ ≤ ‖K' * K‖ * ‖v‖ := by
    intro v
    have hcl : IsClosed {v : N.V | ‖(Y' * Y) v‖ ≤ ‖K' * K‖ * ‖v‖} :=
      isClosed_le (by fun_prop) (by fun_prop)
    exact closure_minimal (fun v hv => hspan v hv) hcl (by rw [hd.closure_eq]; trivial)
  have hKK : ‖K' * K‖ ≤ ‖K‖ ^ 2 := by
    have h1 : ‖K'‖ ≤ ‖K‖ := by
      have h3 := hK.symm.norm_mul_self_le
      have h2 : ‖K * K'‖ ≤ ‖K‖ * ‖K'‖ := norm_mul_le _ _
      nlinarith [norm_nonneg K, norm_nonneg K']
    calc ‖K' * K‖ ≤ ‖K'‖ * ‖K‖ := norm_mul_le _ _
      _ ≤ ‖K‖ * ‖K‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      _ = ‖K‖ ^ 2 := (sq _).symm
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg K) fun v => ?_
  have hsq : ‖Y v‖ ^ 2 ≤ (‖K‖ * ‖v‖) ^ 2 := by
    calc ‖Y v‖ ^ 2 = ‖N.inner v ((Y' * Y) v)‖ := by rw [← N.inner_norm, hY v (Y v)]; rfl
      _ ≤ ‖v‖ * ‖(Y' * Y) v‖ := N.inner_bound _ _
      _ ≤ ‖v‖ * (‖K' * K‖ * ‖v‖) := mul_le_mul_of_nonneg_left (hall v) (norm_nonneg _)
      _ ≤ ‖v‖ * (‖K‖ ^ 2 * ‖v‖) := by gcongr
      _ = (‖K‖ * ‖v‖) ^ 2 := by ring
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hsq

variable (M) in
abbrev factored : Set (M.V →L[𝕜] M.V) :=
  Set.range fun p : M.V × M.V × B × B => M.rankOne (M.right p.2.2.1 p.1) (M.right p.2.2.2 p.2.1)

omit [StarModule 𝕜 B] in
include hT hd in
theorem rankOne_intertwine (x y : M.V) (b₁ b₂ : B) (e : M.V) (c : C) :
    N.rankOne (T x (η b₁)) (T y (η b₂)) (T e c) =
      T (M.rankOne (M.right b₁ x) (M.right b₂ y) e) c := by
  rw [N.rankOne_apply, M.rankOne_apply, hT, ← T_right hT hd, M.inner_right_left, ← M.right_mul,
    T_balanced hT hd]
  congr 1
  rw [map_mul, map_mul, map_star]
  simp only [mul_assoc]

omit [StarModule 𝕜 B] in
include hT hd in
theorem exists_compact_of_span {K₁ : M.V →L[𝕜] M.V}
    (hK₁ : K₁ ∈ Submodule.span 𝕜 (factored M)) :
    ∃ Y₁ ∈ N.compactOperators, ∀ e c, Y₁ (T e c) = T (K₁ e) c := by
  induction hK₁ using Submodule.span_induction with
  | mem K hK =>
    obtain ⟨⟨x, y, b₁, b₂⟩, rfl⟩ := hK
    exact ⟨_, N.rankOne_mem_compact (T x (η b₁)) (T y (η b₂)), rankOne_intertwine hT hd x y b₁ b₂⟩
  | zero => exact ⟨0, Submodule.zero_mem _, fun e c => by simp⟩
  | add K K' _ _ hK hK' =>
    obtain ⟨Y, hY, h⟩ := hK
    obtain ⟨Y', hY', h'⟩ := hK'
    exact ⟨Y + Y', Submodule.add_mem _ hY hY', fun e c => by simp [h, h']⟩
  | smul r K _ hK =>
    obtain ⟨Y, hY, h⟩ := hK
    exact ⟨r • Y, Submodule.smul_mem _ r hY, fun e c => by simp [h]⟩

omit [StarModule 𝕜 B] in
theorem rankOne_mem_closure
    (happrox : ∀ (x : M.V) (δ : ℝ), 0 < δ → ∃ b : B, ‖x - M.right b x‖ < δ) (x y : M.V) :
    M.rankOne x y ∈ closure (Submodule.span 𝕜 (factored M) : Set (M.V →L[𝕜] M.V)) := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  set δ := min 1 (ε / (‖x‖ + ‖y‖ + 2)) with hδdef
  have hδ : 0 < δ := lt_min one_pos (by positivity)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδε : δ * (‖x‖ + ‖y‖ + 2) ≤ ε := by
    calc δ * (‖x‖ + ‖y‖ + 2) ≤ ε / (‖x‖ + ‖y‖ + 2) * (‖x‖ + ‖y‖ + 2) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ = ε := div_mul_cancel₀ _ (by positivity)
  obtain ⟨b₁, h₁⟩ := happrox x δ hδ
  obtain ⟨b₂, h₂⟩ := happrox y δ hδ
  refine ⟨M.rankOne (M.right b₁ x) (M.right b₂ y),
    Submodule.subset_span ⟨(x, y, b₁, b₂), rfl⟩, ?_⟩
  rw [dist_eq_norm, rankOne_sub_rankOne]
  have hx' : ‖M.right b₁ x‖ ≤ ‖x‖ + δ := by
    have := norm_sub_norm_le (M.right b₁ x) x
    rw [norm_sub_rev] at this
    linarith
  have hδδ : δ * δ ≤ δ := by nlinarith
  calc ‖M.rankOne (x - M.right b₁ x) y + M.rankOne (M.right b₁ x) (y - M.right b₂ y)‖
      ≤ ‖x - M.right b₁ x‖ * ‖y‖ + ‖M.right b₁ x‖ * ‖y - M.right b₂ y‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_rankOne_le _ _ _) (norm_rankOne_le _ _ _))
    _ ≤ δ * ‖y‖ + (‖x‖ + δ) * δ := by
        gcongr
    _ < ε := by nlinarith [norm_nonneg x, norm_nonneg y]

omit [StarModule 𝕜 B] in
theorem compact_le_closure
    (happrox : ∀ (x : M.V) (δ : ℝ), 0 < δ → ∃ b : B, ‖x - M.right b x‖ < δ) :
    M.compactOperators ≤ (Submodule.span 𝕜 (factored M)).topologicalClosure := by
  refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
    (Submodule.isClosed_topologicalClosure _)
  rintro _ ⟨⟨x, y⟩, rfl⟩
  rw [SetLike.mem_coe, ← SetLike.mem_coe, Submodule.topologicalClosure_coe]
  exact rankOne_mem_closure happrox x y

include hT hd hη in
theorem mem_compact_of_intertwine
    (happrox : ∀ (x : M.V) (δ : ℝ), 0 < δ → ∃ b : B, ‖x - M.right b x‖ < δ)
    {Y : N.V →L[𝕜] N.V} (hY : Y ∈ N.adjointable) {K : M.V →L[𝕜] M.V}
    (hK : K ∈ M.compactOperators) (h : ∀ e c, Y (T e c) = T (K e) c) :
    Y ∈ N.compactOperators := by
  have hK' : K ∈ closure (Submodule.span 𝕜 (factored M) : Set (M.V →L[𝕜] M.V)) := by
    have := compact_le_closure happrox hK
    rwa [← SetLike.mem_coe, Submodule.topologicalClosure_coe] at this
  change Y ∈ (N.compactOperators : Set (N.V →L[𝕜] N.V))
  rw [← N.isClosed_compactOperators.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨K₁, hK₁, hdist⟩ := Metric.mem_closure_iff.mp hK' ε hε
  obtain ⟨Y₁, hY₁, h₁⟩ := exists_compact_of_span hT hd hK₁
  refine ⟨Y₁, hY₁, ?_⟩
  rw [dist_eq_norm] at hdist ⊢
  obtain ⟨Y', hY'⟩ := hY
  obtain ⟨Y₁', hY₁'⟩ := N.compactOperators_le_adjointable hY₁
  obtain ⟨K', hKa⟩ := M.compactOperators_le_adjointable hK
  have hspan : Submodule.span 𝕜 (factored M) ≤ M.compactOperators :=
    Submodule.span_le.mpr (by rintro _ ⟨p, rfl⟩; exact M.rankOne_mem_compact _ _)
  obtain ⟨K₁', hK₁a⟩ := M.compactOperators_le_adjointable (hspan hK₁)
  refine lt_of_le_of_lt ?_ hdist
  refine norm_le_of_intertwine hT hd hη (isAdjoint_sub hY' hY₁') (isAdjoint_sub hKa hK₁a) ?_
  intro e c
  simp [h, h₁]

end Bost.KK.Amplify
