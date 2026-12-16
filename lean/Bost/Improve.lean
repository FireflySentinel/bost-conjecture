import Bost.Regular

/-!
# Improving the order of almost idempotency

The cubic polynomial fixes idempotents after evaluation. To preserve
the initial kernel coefficient by coefficient we add a multiple of
the initial error of the polynomial. Its evaluation vanishes identically.
-/

noncomputable section
open scoped ENNReal unitInterval Matrix.Norms.Operator
namespace Bost

namespace Cubic

variable {B : Type*} [NormedRing B]

def f (x : B) := x*x - (x*x - x)*x - (x*x - x)*x

theorem fix {x : B} (h : x*x = x) : f x = x := by simp [f,h]

theorem defect (x : B) :
    let d := x*x - x
    f x * f x - f x =
      (d*d*d + d*d*d + d*d*d + d*d*d) - (d*d + d*d + d*d) := by
  dsimp [f]
  noncomm_ring

theorem norm_le {x : B} {C : ℝ} (hC : 1 ≤ C) (hx : ‖x‖ ≤ C) (hd : ‖x*x-x‖ ≤ 1/4) :
    ‖f x‖ ≤ 2 * C := by
  have hp : ‖(x*x-x)*x‖ ≤ C/4 := by
    refine (norm_mul_le _ _).trans ?_
    nlinarith [mul_le_mul hd hx (norm_nonneg _) (by norm_num)]
  have h := norm_le_norm_sub_add (x*x) x
  unfold f
  linarith [norm_sub_le (x*x) ((x*x-x)*x),norm_sub_le (x*x-(x*x-x)*x) ((x*x-x)*x)]

theorem defect_le {x : B} (hd : ‖x*x-x‖ ≤ 1/4) :
    ‖f x * f x - f x‖ ≤ 4 * ‖x*x-x‖^2 := by
  let d := x*x - x
  change ‖d‖ ≤ 1/4 at hd
  have h2 : ‖d*d‖ ≤ ‖d‖^2 := by rw [sq]; exact norm_mul_le _ _
  have h3 := (norm_mul_le (d*d) d).trans (mul_le_mul h2 hd (norm_nonneg _) (sq_nonneg _))
  rw [defect]
  change ‖(d*d*d + d*d*d + d*d*d + d*d*d) - (d*d + d*d + d*d)‖ ≤ _
  refine (norm_sub_le _ _).trans ?_
  change _ ≤ 4 * ‖d‖^2
  linarith [norm_add_le (d*d) (d*d),norm_add_le (d*d + d*d) (d*d),
    norm_add_le (d*d*d) (d*d*d),norm_add_le (d*d*d + d*d*d) (d*d*d),
    norm_add_le (d*d*d + d*d*d + d*d*d) (d*d*d)]

theorem exp_le {C : ℝ} (hC : 4 ≤ C) {K : ℕ} (hK : 5 ≤ K) :
    8 * C * 2^K ≤ C^K := by
  have h0 : 0 ≤ C := by linarith
  induction K, hK using Nat.le_induction with
  | base =>
    calc
      _ = 4^4 * C := by ring
      _ ≤ C^4 * C := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hC _) h0
      _ = _ := by ring
  | succ k _ ih =>
    rw [pow_succ,pow_succ C,← mul_assoc]
    exact mul_le_mul ih (by linarith) (by norm_num) (pow_nonneg h0 _)

theorem exp_sq_le {C : ℝ} (hC : 4 ≤ C) {K : ℕ} (hK : 5 ≤ K) :
    4 * ((C ^ K)⁻¹)^2 ≤ ((2*C)^(K+1))⁻¹ := by
  have h0 : 0 < C := by linarith
  rw [inv_pow, ← div_eq_mul_inv, ← one_div,div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ = (8 * C * 2^K) * C^K := by rw [pow_succ,mul_pow]; ring
    _ ≤ C^K * C^K := mul_le_mul_of_nonneg_right (exp_le hC hK) (by positivity)
    _ = _ := by ring

theorem improve {x : B} {C : ℝ} (hC : 4 ≤ C) {K : ℕ} (hK : 5 ≤ K) (hx : ‖x‖ ≤ C)
    (hd : ‖x*x-x‖ ≤ (C ^ K)⁻¹) :
    ‖f x‖ ≤ 2 * C ∧ ‖f x * f x - f x‖ ≤ ((2*C)^(K+1))⁻¹ := by
  have he : ‖x*x-x‖ ≤ 1/4 := by
    refine hd.trans ?_
    rw [one_div]
    exact inv_anti₀ (by norm_num) (hC.trans
      (le_self_pow₀ (by linarith : 1 ≤ C) (show K ≠ 0 by omega)))
  refine ⟨norm_le (by linarith) hx he,(defect_le he).trans ?_⟩
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hd _) (by norm_num)).trans
    (exp_sq_le hC hK)

end Cubic

variable {H S : Type*} [Group H] [Fintype S] {L : WordLen H} {a M ε : ℝ} {K N : ℕ}

namespace WordKer

def cubic (x : WordKer H S) := x.mul x - ((x.mul x - x).mul x) - ((x.mul x - x).mul x)

theorem Regular.cubic {k : I → WordKer H S} (h : Regular L a M k) :
    Regular L a M (fun t => (k t).cubic) := by
  have h₂ := h.mul h
  have h₃ := (h₂.sub h).mul h
  exact (h₂.sub h₃).sub h₃

theorem Propagates.cubic {z : S → EFin H} {x : WordKer H S}
    (h : Propagates z ε x) (he : 0 ≤ ε) : Propagates z (3*ε) x.cubic := by
  have h₂ := h.mul h
  have h₃ := ((h₂.sub (h.mono (by linarith : ε ≤ ε+ε))).mul h).mono
    (by linarith : ε+ε+ε ≤ 3*ε)
  exact ((h₂.mono (by linarith : ε+ε ≤ 3*ε)).sub h₃).sub h₃

theorem Regular.eval_cubic [DecidableEq S] {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
    {k : I → WordKer H S} (h : Regular L a M k) (t : I) {p : H → R}
    (hp : Moment L a M (fun g => ‖p g‖ₑ)) :
    (k t).cubic.eval p = Cubic.f ((k t).eval p) := by
  have h₂ := h.mul h
  have h₃ := (h₂.sub h).mul h
  unfold WordKer.cubic Cubic.f
  rw [eval_sub ((h₂.sub h₃).finite hp t) (h₃.finite hp t),
    eval_sub (h₂.finite hp t) (h₃.finite hp t),
    eval_mul ((h₂.sub h).finite hp t) (h.finite hp t),
    eval_sub (h₂.finite hp t) (h.finite hp t),eval_mul (h.finite hp t) (h.finite hp t)]

end WordKer

namespace TransferData

variable (T : TransferData L a M N K ε)

theorem start_idem {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
    {p : Ell1 H R} (hi : p*p = p) :
    (T.κ 0).eval p * (T.κ 0).eval p = (T.κ 0).eval p := by
  classical
  apply Matrix.ext
  intro i j
  rw [Matrix.mul_apply,Finset.sum_eq_single_of_mem i (Finset.mem_univ _) (by
    intro k _ hk; rw [T.eval_start]; simp [hk.symm])]
  rw [T.eval_start,T.eval_start]
  simp only [ite_true]
  split_ifs <;> simp [hi]

def improvedPath (s : I) : WordKer H T.S :=
  (T.κ s).cubic + (1 - (s : ℝ)) • (T.κ 0 - (T.κ 0).cubic)

theorem improved_regular : WordKer.Regular L a M T.improvedPath :=
  T.regular.cubic.add (((T.regular.sub T.regular.cubic).frozen 0).smul
    (continuous_const.sub continuous_subtype_val))

theorem improved_start : T.improvedPath 0 = T.κ 0 := by
  simp only [improvedPath,show ((0:I):ℝ) = 0 from rfl,sub_zero,one_smul]
  abel

theorem improved_end : T.improvedPath 1 = (T.κ 1).cubic := by
  simp [improvedPath]

theorem improved_eval {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
    (t : I) {p : Ell1 H R} (hi : p*p=p) (hp : Moment L a M (fun g => ‖p g‖ₑ)) :
    (T.improvedPath t).eval p = Cubic.f ((T.κ t).eval p) := by
  have h := T.regular
  have hd := (h.sub h.cubic).frozen 0
  have hc : Continuous (fun s : I => 1 - (s : ℝ)) := continuous_const.sub continuous_subtype_val
  rw [improvedPath,WordKer.eval_add (h.cubic.finite hp t) ((hd.smul hc).finite hp t),
    WordKer.eval_smul (hd.finite hp t),WordKer.eval_sub (h.finite hp 0) (h.cubic.finite hp 0),
    h.eval_cubic t hp, h.eval_cubic 0 hp, Cubic.fix (T.start_idem hi), sub_self,smul_zero,add_zero]

theorem step (hK : 5 ≤ K) (hC : 4 ≤ T.Λ) (he : 0 < ε) {δ : ℝ} (hδ : 3*ε ≤ δ) :
    ∃ U : TransferData L a M N (K+1) δ, 4 ≤ U.Λ := by
  obtain ⟨C,hb⟩ := T.improved_regular.bound_real
  have hi (t : I) (R : Type) [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
      (h1 : ‖(1 : R)‖ ≤ 1) (p : Ell1 H R) (hp : p*p=p) (hm : Moment L a M (fun g => ‖p g‖ₑ)) :
      ‖(T.improvedPath t).eval p‖ ≤ 2*T.Λ ∧
      ‖(T.improvedPath t).eval p * (T.improvedPath t).eval p - (T.improvedPath t).eval p‖ ≤
        ((2*T.Λ)^(K+1))⁻¹ := by
    rw [T.improved_eval t hp hm]
    exact Cubic.improve hC hK (T.norm_le t R h1 p hp hm) (T.almost_idem t R h1 p hp hm)
  refine ⟨{ S := T.S, pt := T.pt, ref := T.ref, pt_not_ref := T.pt_not_ref
            z := T.z, card_supp := T.card_supp, κ := T.improvedPath
            Λ := 2*T.Λ, two_le := by linarith
            Λ₁ := C, bound := hb
            cont := fun t i A hA => T.improved_regular.cont A hA t i
            norm_le := fun s R _ _ _ h1 p hp hm => (hi s R h1 p hp hm).1
            almost_idem := fun s R _ _ _ h1 p hp hm => (hi s R h1 p hp hm).2
            start_nil := by rw [T.improved_start]; exact T.start_nil
            start_single := by rw [T.improved_start]; exact T.start_single
            start_long := by rw [T.improved_start]; exact T.start_long
            prop := by rw [T.improved_end]; exact (T.propagates.cubic he.le).mono hδ },
          show 4 ≤ 2*T.Λ by linarith⟩

def weaken {J : ℕ} (hJ : J ≤ K) : TransferData L a M N J ε where
  S := T.S
  pt := T.pt
  ref := T.ref
  pt_not_ref := T.pt_not_ref
  z := T.z
  card_supp := T.card_supp
  κ := T.κ
  Λ := T.Λ
  two_le := T.two_le
  Λ₁ := T.Λ₁
  bound := T.bound
  cont := T.cont
  norm_le := T.norm_le
  almost_idem t R _ _ _ h1 p hp hm := by
    have h : 1 ≤ T.Λ := by linarith [T.two_le]
    exact (T.almost_idem t R h1 p hp hm).trans
      (inv_anti₀ (pow_pos (zero_lt_one.trans_le h) J) (pow_le_pow_right₀ h hJ))
  start_nil := T.start_nil
  start_single := T.start_single
  start_long := T.start_long
  prop := T.prop

end TransferData

theorem transfer_of_weak (L : WordLen H) (h : TransferWeak L) : TransferStatement L := by
  intro a M ha
  obtain ⟨N,hN⟩ := h a M ha
  have hk (K : ℕ) (hK : 20 ≤ K) : ∀ ε : ℝ, 0 < ε →
      ∃ T : TransferData L a M N K ε, 4 ≤ T.Λ := by
    induction K,hK using Nat.le_induction with
    | base => exact hN
    | succ k hk ih =>
      intro ε he
      have hpos : 0 < ε/3 := by linarith
      obtain ⟨T,hT⟩ := ih _ hpos
      exact T.step (by omega) hT hpos (by linarith)
  refine ⟨N,fun K ε he => ?_⟩
  obtain ⟨T,_⟩ := hk (max K 20) (le_max_right _ _) _ he
  exact ⟨T.weaken (le_max_left _ _)⟩

end Bost
