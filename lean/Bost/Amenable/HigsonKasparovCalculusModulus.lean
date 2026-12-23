module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
public import Mathlib.Analysis.CStarAlgebra.Spectrum
public import Mathlib.Topology.ContinuousMap.Weierstrass

@[expose] public noncomputable section

open Set Polynomial

namespace Bost.Amenable.HigsonKasparov

universe u

theorem norm_pow_mul_sub_le {B : Type*} [NormedRing B] {S T : B} {R : ℝ} (hR : 0 ≤ R)
    (hS : ‖S‖ ≤ R) (hT : ‖T‖ ≤ R) (n : ℕ) : ‖S^(n+1)-T^(n+1)‖ ≤ (n+1)*R^n*‖S-T‖ := by
  have hp (k : ℕ) (D : B) : ‖S^k*D‖ ≤ R^k*‖D‖ := by
    induction k generalizing D with
    | zero => rw [pow_zero,one_mul,pow_zero,one_mul]
    | succ k ih =>
      rw [pow_succ,mul_assoc,pow_succ,mul_assoc]
      exact (ih _).trans (mul_le_mul_of_nonneg_left
        ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hS (norm_nonneg _))) (pow_nonneg hR _))
  induction n with
  | zero =>
    rw [zero_add,pow_one,pow_one,Nat.cast_zero,zero_add,one_mul,pow_zero,one_mul]
  | succ n ih =>
    have he : S^(n+1+1)-T^(n+1+1) = S^(n+1)*(S-T)+(S^(n+1)-T^(n+1))*T := by
      rw [pow_succ S (n+1),pow_succ T (n+1),mul_sub,sub_mul,sub_add_sub_cancel]
    have h₁ : ‖(S^(n+1)-T^(n+1))*T‖ ≤ (n+1)*R^n*‖S-T‖*R :=
      (norm_mul_le _ _).trans (mul_le_mul ih hT (norm_nonneg _)
        (mul_nonneg (mul_nonneg (by positivity) (pow_nonneg hR _)) (norm_nonneg _)))
    rw [he]
    refine (norm_add_le _ _).trans ((add_le_add (hp (n+1) (S-T)) h₁).trans_eq ?_)
    rw [Nat.cast_succ,pow_succ]
    ring

theorem exists_aeval_lipschitz (p : ℂ[X]) {R : ℝ} (hR : 0 ≤ R) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (B : Type u) [NormedRing B] [NormedAlgebra ℂ B] (S T : B),
      ‖S‖ ≤ R → ‖T‖ ≤ R → ‖aeval S p-aeval T p‖ ≤ L*‖S-T‖ := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨L,hL,h⟩ := hp
    obtain ⟨M,hM,h'⟩ := hq
    refine ⟨L+M,add_nonneg hL hM,fun B _ _ S T hS hT => ?_⟩
    rw [map_add,map_add,add_sub_add_comm,add_mul]
    exact (norm_add_le _ _).trans (add_le_add (h B S T hS hT) (h' B S T hS hT))
  | monomial n a =>
    cases n with
    | zero =>
      refine ⟨0,le_rfl,fun B _ _ S T _ _ => ?_⟩
      rw [aeval_monomial,aeval_monomial,pow_zero,pow_zero,sub_self,norm_zero,zero_mul]
    | succ n =>
      refine ⟨‖a‖*((n+1)*R^n),mul_nonneg (norm_nonneg _) (mul_nonneg (by positivity)
        (pow_nonneg hR _)),fun B _ _ S T hS hT => ?_⟩
      rw [aeval_monomial,aeval_monomial,← Algebra.smul_def,← Algebra.smul_def,← smul_sub,
        norm_smul,mul_assoc]
      exact mul_le_mul_of_nonneg_left (norm_pow_mul_sub_le hR hS hT n) (norm_nonneg a)

theorem exists_polynomial_near (g : ℝ → ℂ) {a b : ℝ} (hg : ContinuousOn g (Icc a b)) {ε : ℝ}
    (hε : 0 < ε) : ∃ p : ℂ[X], ∀ s ∈ Icc a b, ‖g s-p.eval (s:ℂ)‖ ≤ ε := by
  obtain ⟨p,hp⟩ := exists_polynomial_near_of_continuousOn a b (fun s => (g s).re)
    (Complex.continuous_re.comp_continuousOn hg) (ε/2) (half_pos hε)
  obtain ⟨q,hq⟩ := exists_polynomial_near_of_continuousOn a b (fun s => (g s).im)
    (Complex.continuous_im.comp_continuousOn hg) (ε/2) (half_pos hε)
  refine ⟨p.map Complex.ofRealHom+Polynomial.C Complex.I*q.map Complex.ofRealHom,fun s hs => ?_⟩
  have he (r : ℝ[X]) : (r.map Complex.ofRealHom).eval (s:ℂ) = ((r.eval s : ℝ) : ℂ) :=
    eval_map_apply Complex.ofRealHom s
  rw [eval_add,eval_mul,eval_C,he,he]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im,Complex.I_mul_re,
    Complex.I_mul_im,Complex.ofReal_re,Complex.ofReal_re,Complex.ofReal_im,Complex.ofReal_im,
    neg_zero,add_zero,zero_add]
  have h₁ := (hp s hs).le
  have h₂ := (hq s hs).le
  rw [abs_sub_comm] at h₁ h₂
  linarith

theorem eq_re_and_abs_re_le_of_mem_spectrum {B : Type*} [CStarAlgebra B] {a : B}
    (ha : IsSelfAdjoint a) {R : ℝ} (hR : ‖a‖ ≤ R) {z : ℂ} (hz : z ∈ spectrum ℂ a) :
    z = (z.re:ℂ) ∧ z.re ∈ Icc (-R) R := by
  have h : z = (z.re:ℂ) := ha.mem_spectrum_eq_re hz
  have : Nontrivial B := by
    by_contra hn
    have : Subsingleton B := not_nontrivial_iff_subsingleton.mp hn
    rw [spectrum.of_subsingleton] at hz
    exact hz
  refine ⟨h,abs_le.mp ?_⟩
  exact (Complex.abs_re_le_norm z).trans ((spectrum.norm_le_norm_of_mem hz).trans hR)

theorem norm_cfc_sub_aeval_le {B : Type*} [CStarAlgebra B] {a : B} (ha : IsSelfAdjoint a)
    {R : ℝ} (hR : ‖a‖ ≤ R) {g : ℂ → ℂ} (hg : Continuous g) (p : ℂ[X]) {ε : ℝ} (hε : 0 ≤ ε)
    (hp : ∀ s ∈ Icc (-R) R, ‖g (s:ℂ)-p.eval (s:ℂ)‖ ≤ ε) : ‖cfc g a-aeval a p‖ ≤ ε := by
  have : IsStarNormal a := ha.isStarNormal
  rw [← cfc_polynomial p a,← cfc_sub g (fun z => p.eval z) a hg.continuousOn
    p.continuous.continuousOn]
  refine norm_cfc_le hε fun z hz => ?_
  obtain ⟨h,hm⟩ := eq_re_and_abs_re_le_of_mem_spectrum ha hR hz
  rw [h]
  exact hp _ hm

theorem exists_cfc_modulus {g : ℂ → ℂ} (hg : Continuous g) {R : ℝ} (hR : 0 ≤ R) {ε : ℝ}
    (hε : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧ ∀ (B : Type u) [CStarAlgebra B] (a b : B),
      IsSelfAdjoint a → IsSelfAdjoint b → ‖a‖ ≤ R → ‖b‖ ≤ R → ‖a-b‖ ≤ δ →
      ‖cfc g a-cfc g b‖ ≤ ε := by
  obtain ⟨p,hp⟩ := exists_polynomial_near (fun s : ℝ => g (s:ℂ)) (a:=-R) (b:=R)
    (hg.comp Complex.continuous_ofReal).continuousOn (show 0 < ε/4 by positivity)
  obtain ⟨L,hL,hLp⟩ := exists_aeval_lipschitz.{u} p hR
  refine ⟨ε/(2*(L+1)),by positivity,fun B _ a b ha hb haR hbR hab => ?_⟩
  have h₁ := norm_cfc_sub_aeval_le ha haR hg p (by positivity) hp
  have h₂ := norm_cfc_sub_aeval_le hb hbR hg p (by positivity) hp
  have h₃ : ‖aeval a p-aeval b p‖ ≤ ε/2 := by
    refine (hLp B a b haR hbR).trans ((mul_le_mul_of_nonneg_left hab hL).trans ?_)
    rw [mul_div_assoc',div_le_div_iff₀ (by positivity) two_pos]
    nlinarith
  have he : cfc g a-cfc g b =
      (cfc g a-aeval a p)+(aeval a p-aeval b p)-(cfc g b-aeval b p) := by abel
  rw [he]
  refine (norm_sub_le _ _).trans ?_
  have h₄ := norm_add_le (cfc g a-aeval a p) (aeval a p-aeval b p)
  linarith

theorem map_cfc_of_isometry {B₁ B₂ : Type*} [CStarAlgebra B₁] [CStarAlgebra B₂]
    (T : B₁ →⋆ₐ[ℂ] B₂) (hT : ∀ x, ‖T x‖ = ‖x‖) {a : B₁} (ha : IsSelfAdjoint a) {f : ℂ → ℂ}
    (hf : Continuous f) : T (cfc f a) = cfc f (T a) := by
  refine eq_of_forall_dist_le fun ε hε => ?_
  obtain ⟨p,hp⟩ := exists_polynomial_near (fun s : ℝ => f (s:ℂ)) (a:=-‖a‖) (b:=‖a‖)
    (hf.comp Complex.continuous_ofReal).continuousOn (half_pos hε)
  have h₁ := norm_cfc_sub_aeval_le ha le_rfl hf p (half_pos hε).le hp
  have h₂ := norm_cfc_sub_aeval_le (ha.map T) (hT a).le hf p (half_pos hε).le hp
  have h₃ : T (aeval a p) = aeval (T a) p := (aeval_algHom_apply T.toAlgHom a p).symm
  rw [dist_eq_norm]
  have he : T (cfc f a)-cfc f (T a) = T (cfc f a-aeval a p)-(cfc f (T a)-aeval (T a) p) := by
    rw [map_sub,h₃]
    abel
  rw [he]
  refine (norm_sub_le _ _).trans ?_
  rw [hT]
  linarith

end Bost.Amenable.HigsonKasparov
