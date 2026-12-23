module

public import Bost.Amenable.HigsonKasparovCalculusAsymptotics

@[expose] public noncomputable section

open Set Filter Topology Polynomial

namespace Bost.Amenable.HigsonKasparov

variable {B : Type*} [CStarAlgebra B] {ι : Type*} {l : Filter ι}

def complementRoot (z : ℂ) : ℂ := (Real.sqrt (1-z.re) : ℂ)

theorem continuous_complementRoot : Continuous complementRoot :=
  Complex.continuous_ofReal.comp
    (Real.continuous_sqrt.comp (continuous_const.sub Complex.continuous_re))

theorem isSelfAdjoint_cfc_complementRoot (a : B) : IsSelfAdjoint (cfc complementRoot a) := by
  change star (cfc complementRoot a) = _
  rw [← cfc_star]
  exact cfc_congr fun z _ => Complex.conj_ofReal _

theorem norm_cfc_complementRoot_le {a : B} (ha : IsSelfAdjoint a) (h : ‖a‖ ≤ 1) :
    ‖cfc complementRoot a‖ ≤ 2 := by
  refine norm_cfc_le zero_le_two fun z hz => ?_
  have hm := (eq_re_and_abs_re_le_of_mem_spectrum ha h hz).2
  rw [complementRoot,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),Real.sqrt_le_iff]
  exact ⟨zero_le_two,by linarith [hm.1]⟩

theorem cfc_complementRoot_mul_self {a : B} (ha : IsSelfAdjoint a) (h : ‖a‖ ≤ 1) :
    cfc complementRoot a*cfc complementRoot a = 1-a := by
  have : IsStarNormal a := ha.isStarNormal
  rw [← cfc_mul complementRoot complementRoot a continuous_complementRoot.continuousOn
    continuous_complementRoot.continuousOn]
  have he : cfc (fun z => complementRoot z*complementRoot z) a = cfc (fun z : ℂ => 1-z) a := by
    refine cfc_congr fun z hz => ?_
    obtain ⟨hz₁,hz₂⟩ := eq_re_and_abs_re_le_of_mem_spectrum ha h hz
    change (Real.sqrt (1-z.re) : ℂ)*(Real.sqrt (1-z.re) : ℂ) = 1-z
    rw [← Complex.ofReal_mul,Real.mul_self_sqrt (by linarith [hz₂.2]),Complex.ofReal_sub,
      Complex.ofReal_one,← hz₁]
  rw [he,cfc_sub (fun _ : ℂ => (1:ℂ)) (fun z => z) a continuousOn_const continuousOn_id,
    cfc_const_one ℂ a,cfc_id' ℂ a]

theorem cfc_complementRoot_zero : cfc complementRoot (0:B) = 1 := by
  have h : complementRoot 0 = 1 := by
    rw [complementRoot,Complex.zero_re,sub_zero,Real.sqrt_one,Complex.ofReal_one]
  rw [cfc_apply_zero,h,map_one]

theorem norm_one_sub_compression_le {S Q : B} (hS : ‖S‖ ≤ 2) {M : ℝ} (hQ : ‖Q‖ ≤ M) :
    ‖1-S*Q*S‖ ≤ 1+4*M := by
  have hM : 0 ≤ M := (norm_nonneg _).trans hQ
  have h₁ : ‖(1:B)‖ ≤ 1 := by
    rcases subsingleton_or_nontrivial B with h | h
    · rw [Subsingleton.elim (1:B) 0,norm_zero]
      exact zero_le_one
    · exact norm_one.le
  have h₂ : ‖S*Q*S‖ ≤ 4*M := by
    refine (norm_mul_le _ _).trans ?_
    have h₃ : ‖S*Q‖ ≤ 2*M := (norm_mul_le _ _).trans (mul_le_mul hS hQ (norm_nonneg _) zero_le_two)
    refine (mul_le_mul h₃ hS (norm_nonneg _) (by positivity)).trans_eq ?_
    ring
  exact (norm_sub_le _ _).trans (add_le_add h₁ h₂)

theorem norm_compression_sub_le {S S' Q Q' : B} (hS : ‖S‖ ≤ 2) (hS' : ‖S'‖ ≤ 2)
    (hQ : ‖Q‖ ≤ 2) (hQ' : ‖Q'‖ ≤ 2) :
    ‖(1-S'*Q'*S')-(1-S*Q*S)‖ ≤ 8*‖S'-S‖+4*‖Q'-Q‖ := by
  have he : (1-S'*Q'*S')-(1-S*Q*S) =
      -((S'-S)*Q'*S'+S*(Q'-Q)*S'+S*Q*(S'-S)) := by
    noncomm_ring
  rw [he,norm_neg]
  have h₃ (x y z : B) : ‖x*y*z‖ ≤ ‖x‖*‖y‖*‖z‖ :=
    (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
  have h₄ : ‖(S'-S)*Q'*S'‖ ≤ ‖S'-S‖*2*2 :=
    (h₃ _ _ _).trans (mul_le_mul (mul_le_mul_of_nonneg_left hQ' (norm_nonneg _)) hS'
      (norm_nonneg _) (by positivity))
  have h₅ : ‖S*(Q'-Q)*S'‖ ≤ 2*‖Q'-Q‖*2 :=
    (h₃ _ _ _).trans (mul_le_mul (mul_le_mul_of_nonneg_right hS (norm_nonneg _)) hS'
      (norm_nonneg _) (by positivity))
  have h₆ : ‖S*Q*(S'-S)‖ ≤ 2*2*‖S'-S‖ :=
    (h₃ _ _ _).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul hS hQ (norm_nonneg _) zero_le_two) (norm_nonneg _))
  refine (norm_add₃_le).trans ?_
  linarith

theorem tendsto_compression_zero {V X : ι → B} {M : ℝ} (hV : ∀ i, IsSelfAdjoint (V i))
    (hn : ∀ i, ‖V i‖ ≤ 1) (hX : ∀ i, IsSelfAdjoint (X i)) (hM : ∀ i, ‖X i‖ ≤ M)
    (h : Tendsto (fun i => X i-V i*X i) l (𝓝 0)) :
    Tendsto (fun i => cfc complementRoot (V i)*X i*cfc complementRoot (V i)) l (𝓝 0) := by
  let S := fun i => cfc complementRoot (V i)
  have hS (i : ι) : ‖S i‖ ≤ 2 := norm_cfc_complementRoot_le (hV i) (hn i)
  have h₁ : Tendsto (fun i => S i*X i) l (𝓝 0) := by
    have h₂ : Tendsto (fun i => X i*(X i-V i*X i)) l (𝓝 0) := tendsto_zero_mul_of_le hM h
    have h₃ : Tendsto (fun i => Real.sqrt ‖X i*(X i-V i*X i)‖) l (𝓝 0) := by
      have h' := (Real.continuous_sqrt.tendsto _).comp h₂.norm
      rwa [norm_zero,Real.sqrt_zero] at h'
    refine squeeze_zero_norm (fun i => Real.le_sqrt_of_sq_le (le_of_eq ?_)) h₃
    rw [pow_two,← CStarRing.norm_star_mul_self,star_mul,(hX i).star_eq,
      (isSelfAdjoint_cfc_complementRoot (V i)).star_eq]
    congr 1
    rw [mul_assoc,← mul_assoc (S i),cfc_complementRoot_mul_self (hV i) (hn i),sub_mul,one_mul]
  exact tendsto_mul_zero_of_le h₁ hS

theorem tendsto_cfc_compression {V : ι → B} {Q : B} (hV : ∀ i, IsSelfAdjoint (V i))
    (hn : ∀ i, ‖V i‖ ≤ 1) (hQ : IsSelfAdjoint Q)
    (h₁ : Tendsto (fun i => V i*Q-Q*V i) l (𝓝 0))
    (h₂ : Tendsto (fun i => V i*(Q*Q-Q)) l (𝓝 (Q*Q-Q))) {g : ℂ → ℂ} (hg : Continuous g) :
    Tendsto (fun i => cfc g (1-cfc complementRoot (V i)*Q*cfc complementRoot (V i))-
      (cfc g (V i)*Q+g 1 • (1-Q))) l (𝓝 0) := by
  let S := fun i => cfc complementRoot (V i)
  let W := fun i => 1-S i*Q*S i
  have hS (i : ι) : ‖S i‖ ≤ 2 := norm_cfc_complementRoot_le (hV i) (hn i)
  have hWs (i : ι) : IsSelfAdjoint (W i) := by
    refine (IsSelfAdjoint.one _).sub ?_
    change star (S i*Q*S i) = _
    rw [star_mul,star_mul,(isSelfAdjoint_cfc_complementRoot (V i)).star_eq,hQ.star_eq,mul_assoc]
  let R : ℝ := 1+4*‖Q‖
  have hR : 1 ≤ R := le_add_of_nonneg_right (by positivity)
  have hW (i : ι) : ‖W i‖ ≤ R := norm_one_sub_compression_le (hS i) le_rfl
  have hVR (i : ι) : ‖V i‖ ≤ R := (hn i).trans hR
  have h₃ : Tendsto (fun i => W i-(V i*Q+1-Q)) l (𝓝 0) := by
    have h := tendsto_zero_mul_of_le hS
      (tendsto_commutator_cfc hV hn h₁ continuous_complementRoot)
    refine h.congr fun i => ?_
    change S i*(S i*Q-Q*S i) = 1-S i*Q*S i-(V i*Q+1-Q)
    rw [mul_sub,← mul_assoc,cfc_complementRoot_mul_self (hV i) (hn i),← mul_assoc,sub_mul,one_mul]
    abel
  have hp (p : ℂ[X]) : Tendsto (fun i => aeval (W i) p-(aeval (V i) p*Q+p.eval 1 • (1-Q)))
      l (𝓝 0) := by
    induction p using Polynomial.induction_on with
    | C c =>
      have he (i : ι) : aeval (W i) (Polynomial.C c)-
          (aeval (V i) (Polynomial.C c)*Q+(Polynomial.C c).eval 1 • (1-Q)) = 0 := by
        rw [aeval_C,aeval_C,eval_C,← Algebra.smul_def,smul_sub,← Algebra.algebraMap_eq_smul_one,
          add_sub_cancel,sub_self]
      simp only [he]
      exact tendsto_const_nhds
    | add p q hp hq =>
      have h := hp.add hq
      rw [add_zero] at h
      refine h.congr fun i => ?_
      rw [map_add,map_add,eval_add,add_mul,add_smul]
      abel
    | monomial n c ih =>
      let r : ℂ[X] := Polynomial.C c*X^n
      obtain ⟨M,hM⟩ := norm_aeval_le_of_le (B:=B) R r
      have h₄ : Tendsto (fun i => aeval (V i) r*Q-Q*aeval (V i) r) l (𝓝 0) :=
        tendsto_commutator_aeval hVR h₁ r
      have h₅ : Tendsto (fun i => aeval (V i) r*(Q*Q-Q)-r.eval 1 • (Q*Q-Q)) l (𝓝 0) := by
        have h := (tendsto_aeval_mul_of_unit hVR h₂ r).sub_const (r.eval 1 • (Q*Q-Q))
        rwa [sub_self] at h
      have h₆ : Tendsto (fun i => (V i-1)*((Q*aeval (V i) r-aeval (V i) r*Q)*Q+
          (aeval (V i) r*(Q*Q-Q)-r.eval 1 • (Q*Q-Q)))) l (𝓝 0) := by
        refine tendsto_zero_mul_of_le (M:=1+‖(1:B)‖)
          (fun i => (norm_sub_le _ _).trans (add_le_add (hn i) le_rfl)) ?_
        have h₇ : Tendsto (fun i => Q*aeval (V i) r-aeval (V i) r*Q) l (𝓝 0) := by
          have h := h₄.neg
          rw [neg_zero] at h
          exact h.congr fun i => neg_sub _ _
        have h := (tendsto_mul_zero_of_le (y:=fun _ => Q) h₇ fun _ => le_rfl).add h₅
        rwa [add_zero] at h
      have h₈ := tendsto_zero_mul_of_le hW ih
      have h₉ := tendsto_mul_zero_of_le (y:=fun i => aeval (V i) r*Q+r.eval 1 • (1-Q))
        (M:=M*‖Q‖+‖r.eval 1 • (1-Q)‖) h₃ fun i => (norm_add_le _ _).trans
          (add_le_add ((norm_mul_le _ _).trans
            (mul_le_mul_of_nonneg_right (hM _ (hVR i)) (norm_nonneg _))) le_rfl)
      have h := (h₈.add h₉).add h₆
      rw [add_zero,add_zero] at h
      refine h.congr fun i => ?_
      have eW : aeval (W i) (Polynomial.C c*X^(n+1)) = W i*aeval (W i) r := by
        rw [pow_succ',mul_left_comm,map_mul,aeval_X]
      have eV : aeval (V i) (Polynomial.C c*X^(n+1)) = V i*aeval (V i) r := by
        rw [pow_succ',mul_left_comm,map_mul,aeval_X]
      have ee : (Polynomial.C c*X^(n+1)).eval 1 = r.eval 1 := by
        simp only [r,eval_mul,eval_pow,eval_X,one_pow]
      rw [eW,eV,ee]
      change W i*(aeval (W i) r-(aeval (V i) r*Q+r.eval 1 • (1-Q)))+
        (W i-(V i*Q+1-Q))*(aeval (V i) r*Q+r.eval 1 • (1-Q))+
        (V i-1)*((Q*aeval (V i) r-aeval (V i) r*Q)*Q+
          (aeval (V i) r*(Q*Q-Q)-r.eval 1 • (Q*Q-Q))) =
        W i*aeval (W i) r-(V i*aeval (V i) r*Q+r.eval 1 • (1-Q))
      generalize aeval (V i) r = a
      generalize aeval (W i) r = b
      generalize r.eval 1 = e
      generalize W i = w
      generalize V i = v
      simp only [mul_add,add_mul,mul_sub,sub_mul,mul_smul_comm,smul_sub,smul_add,
        one_mul,mul_one,mul_assoc]
      abel
  refine tendsto_of_approximation fun ε hε => ?_
  have hn' : (0:ℝ) < 1+‖Q‖+‖(1-Q : B)‖ := by positivity
  obtain ⟨p,hpg⟩ := exists_polynomial_near (fun s : ℝ => g (s:ℂ)) (a:=-R) (b:=R)
    (hg.comp Complex.continuous_ofReal).continuousOn (div_pos hε hn')
  refine ⟨_,hp p,Eventually.of_forall fun i => ?_⟩
  have e₁ := norm_cfc_sub_aeval_le (hWs i) (hW i) hg p (div_pos hε hn').le hpg
  have e₂ := norm_cfc_sub_aeval_le (hV i) (hVR i) hg p (div_pos hε hn').le hpg
  have e₃ : ‖g 1-p.eval 1‖ ≤ ε/(1+‖Q‖+‖(1-Q : B)‖) := by
    have h := hpg 1 ⟨by linarith,hR⟩
    rwa [Complex.ofReal_one] at h
  have he : cfc g (W i)-(cfc g (V i)*Q+g 1 • (1-Q))-
      (aeval (W i) p-(aeval (V i) p*Q+p.eval 1 • (1-Q))) =
      (cfc g (W i)-aeval (W i) p)-(cfc g (V i)-aeval (V i) p)*Q-(g 1-p.eval 1) • (1-Q) := by
    rw [sub_mul,sub_smul]
    abel
  change ‖cfc g (W i)-(cfc g (V i)*Q+g 1 • (1-Q))-_‖ ≤ ε
  rw [he]
  refine (norm_sub_le _ _).trans ((add_le_add (norm_sub_le _ _) le_rfl).trans ?_)
  refine (add_le_add (add_le_add e₁ ((norm_mul_le _ _).trans
    (mul_le_mul_of_nonneg_right e₂ (norm_nonneg _))))
    ((norm_smul_le _ _).trans (mul_le_mul_of_nonneg_right e₃ (norm_nonneg _)))).trans_eq ?_
  field_simp

end Bost.Amenable.HigsonKasparov
