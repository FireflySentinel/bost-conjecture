module

public import Bost.Analytic.EquivariantQuasicentral

@[expose] public section

noncomputable section
open OAI.Quasicentral
open scoped CStarAlgebra NNReal

namespace Bost.Analytic

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

private theorem resolvent_complement {a : A} (ha : 0 ≤ a) :
    1-OAI.Quasicentral.resolvent a=(1+a)^(-1 : ℝ) := by
  have he : OAI.Quasicentral.resolvent a=1-cfc (·⁻¹ : ℝ≥0 → ℝ≥0) (1+a) := by
    unfold OAI.Quasicentral.resolvent
    rw [cfcₙ_eq_cfc (hf0 := by simp),cfc_tsub _ _ _ (fun x _ => by simp)
      (hg := by fun_prop (disch := intro _ _; positivity)),cfc_const_one ℝ≥0 a,
      cfc_comp' (·⁻¹) (1+·) a ?_,cfc_add ..,cfc_const_one ℝ≥0 a,cfc_id' ℝ≥0 a]
    exact continuousOn_id.inv₀ (Set.forall_mem_image.mpr fun x _ => by dsimp only [id]; positivity)
  rw [he,sub_sub_cancel,CFC.rpow_neg_one_eq_cfc_inv]

private theorem exists_resolventInverse {h : A} (hh : 0 ≤ h) {t : ℝ} (ht : 0 ≤ t) :
    ∃ u : Aˣ, (u : A)=1+t • h ∧ (↑u⁻¹ : A)=1-OAI.Quasicentral.resolvent (t • h) ∧ ‖(↑u⁻¹ : A)‖ ≤ 1 := by
  have ht' : 0 ≤ t • h := smul_nonneg ht hh
  have hOne : 1 ≤ 1+t • h := le_add_of_nonneg_right ht'
  obtain ⟨u,hu⟩ := CStarAlgebra.isUnit_of_le 1 hOne
  have hu₀ : 0 ≤ (u : A) := hu.symm ▸ zero_le_one.trans hOne
  have he : (↑u⁻¹ : A)=1-OAI.Quasicentral.resolvent (t • h) := by
    rw [resolvent_complement ht',← hu,CFC.rpow_neg_one_eq_inv _ hu₀]
  have hb₀ : 0 ≤ (↑u⁻¹ : A) := by rw [← CFC.rpow_neg_one_eq_inv _ hu₀]; exact CFC.rpow_nonneg
  have hu₁ : 1 ≤ (u : A) := by rw [hu]; exact hOne
  have hb₁ : (↑u⁻¹ : A) ≤ 1 := CStarAlgebra.inv_le_one (a := u) hu₁
  exact ⟨u,hu,he,(CStarAlgebra.norm_le_one_iff_of_nonneg _ hb₀).mpr hb₁⟩

theorem norm_resolvent_commutator_le {h : A} (hh : 0 ≤ h) {t : ℝ} (ht : 0 ≤ t) (a : A) :
    ‖a*OAI.Quasicentral.resolvent (t • h)-OAI.Quasicentral.resolvent (t • h)*a‖ ≤ t*‖a*h-h*a‖ := by
  obtain ⟨u,hu,hb,hNorm⟩ := exists_resolventInverse hh ht
  let b : A := ↑u⁻¹
  let R := OAI.Quasicentral.resolvent (t • h)
  have hb' : R=1-b := by unfold R b; rw [hb,sub_sub_cancel]
  have hCommU : a*(u : A)-(u : A)*a=t • (a*h-h*a) := by
    rw [hu,mul_add,add_mul,mul_one,one_mul,mul_smul_comm,smul_mul_assoc,smul_sub]
    abel
  have hId : b*(a*(u : A)-(u : A)*a)*b=b*a-a*b := by
    calc
      _ = (b*a)*((u : A)*b)-(b*(u : A))*(a*b) := by noncomm_ring
      _ = _ := by simp only [b,Units.mul_inv,Units.inv_mul,mul_one,one_mul]
  change ‖a*R-R*a‖ ≤ _
  rw [hb',show a*(1-b)-(1-b)*a=b*a-a*b by noncomm_ring,← hId,hCommU,
    mul_smul_comm,smul_mul_assoc,norm_smul,Real.norm_of_nonneg ht]
  refine mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans ?_) ht
  exact (mul_le_mul ((norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_right hNorm (norm_nonneg _)).trans_eq (one_mul _)))
    hNorm (norm_nonneg _) (norm_nonneg _)).trans_eq (mul_one _)

theorem norm_one_sub_resolvent_mul_le {h : A} (hh : 0 ≤ h) {t : ℝ} (ht : 0 ≤ t) (x : A) :
    ‖(1-OAI.Quasicentral.resolvent (t • h))*x‖ ≤ ‖x‖/(1+t)+‖x-h*x‖ := by
  obtain ⟨u,hu,hb,hNorm⟩ := exists_resolventInverse hh ht
  let b : A := ↑u⁻¹
  have hOne : b*(u : A)=1 := Units.inv_mul u
  have hMul : b*((1+t • h)*x)=x := by rw [← hu,← mul_assoc,hOne,one_mul]
  have hSplit : (1+t) • (b*x) = x+t • (b*(x-h*x)) := by
    calc
      _ = b*((1+t • h)*x)+t • (b*(x-h*x)) := by
        simp only [add_smul,one_smul,add_mul,one_mul,smul_mul_assoc,mul_add,mul_smul_comm,mul_sub,smul_sub]
        abel
      _ = _ := congrArg (fun y => y+t • (b*(x-h*x))) hMul
  have hPos : 0 < 1+t := lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_right ht)
  rw [← hb]
  have hErr : (1+t)*‖b*x‖ ≤ ‖x‖+t*‖x-h*x‖ := by
    have hNormEq : (1+t)*‖b*x‖ = ‖(1+t) • (b*x)‖ := by rw [norm_smul,Real.norm_of_nonneg hPos.le]
    rw [hNormEq,hSplit]
    exact (norm_add_le _ _).trans (add_le_add le_rfl (by
      rw [norm_smul,Real.norm_of_nonneg ht]
      exact mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
        ((mul_le_mul_of_nonneg_right hNorm (norm_nonneg _)).trans_eq (one_mul _))) ht))
  have ht₁ : t*‖x-h*x‖ ≤ (1+t)*‖x-h*x‖ :=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (norm_nonneg (x-h*x))
  have h' : ‖b*x‖ ≤ (‖x‖+(1+t)*‖x-h*x‖)/(1+t) :=
    (le_div_iff₀ hPos).mpr ((mul_comm _ _).trans_le (hErr.trans (add_le_add le_rfl ht₁)))
  simpa only [add_div,mul_div_cancel_left₀ _ hPos.ne'] using h'

theorem norm_logarithmicAverage_commutator_le {h : A} (hh : 0 ≤ h) {C t : ℝ}
    (hC : 1 ≤ C) (ht : 0 ≤ t) {N : ℕ} (hN : 0 < N) (a : A) :
    ‖a*logarithmicAverage C t h N-logarithmicAverage C t h N*a‖ ≤ (t*C^N)*‖a*h-h*a‖ := by
  let R (k : ℕ) := OAI.Quasicentral.resolvent ((t*C^k) • h)
  let q : ℝ := (N : ℝ)⁻¹
  let M := (t*C^N)*‖a*h-h*a‖
  have hq : 0 ≤ q := inv_nonneg.mpr (Nat.cast_nonneg N)
  have hNorm (k : ℕ) (hk : k ∈ Finset.range N) : ‖a*R k-R k*a‖ ≤ M :=
    (norm_resolvent_commutator_le hh (mul_nonneg ht (pow_nonneg (zero_le_one.trans hC) _)) a).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hC (Finset.mem_range.mp hk).le) ht) (norm_nonneg _))
  change ‖a*(q • (∑ k ∈ Finset.range N, R k))-(q • (∑ k ∈ Finset.range N, R k))*a‖ ≤ M
  rw [mul_smul_comm,smul_mul_assoc,← smul_sub,Finset.mul_sum,Finset.sum_mul,← Finset.sum_sub_distrib,
    norm_smul,Real.norm_of_nonneg hq]
  refine ((mul_le_mul_of_nonneg_left (norm_sum_le _ _) hq).trans
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hNorm) hq)).trans_eq ?_
  have hN' : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
  unfold q
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,← mul_assoc,inv_mul_cancel₀ hN',one_mul]

theorem norm_one_sub_logarithmicAverage_mul_le {h : A} (hh : 0 ≤ h) {C t : ℝ}
    (hC : 1 ≤ C) (ht : 0 ≤ t) {N : ℕ} (hN : 0 < N) (x : A) :
    ‖(1-logarithmicAverage C t h N)*x‖ ≤ ‖x‖/(1+t)+‖x-h*x‖ := by
  let R (k : ℕ) := OAI.Quasicentral.resolvent ((t*C^k) • h)
  let q : ℝ := (N : ℝ)⁻¹
  let M := ‖x‖/(1+t)+‖x-h*x‖
  have hq : 0 ≤ q := inv_nonneg.mpr (Nat.cast_nonneg N)
  have hN' : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
  have hNorm (k : ℕ) : ‖(1-R k)*x‖ ≤ M := by
    have hScale : t ≤ t*C^k := (mul_one t).symm.trans_le
      (mul_le_mul_of_nonneg_left (one_le_pow₀ hC) ht)
    exact (norm_one_sub_resolvent_mul_le hh (mul_nonneg ht (pow_nonneg (zero_le_one.trans hC) _)) x).trans
      (add_le_add (div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) (add_le_add le_rfl hScale)) le_rfl)
  have hConst : q • ∑ _k ∈ Finset.range N,x = x := by
    unfold q
    rw [Finset.sum_const,Finset.card_range,← Nat.cast_smul_eq_nsmul ℝ,smul_smul,inv_mul_cancel₀ hN',one_smul]
  have hEq : (1-logarithmicAverage C t h N)*x = q • ∑ k ∈ Finset.range N,(1-R k)*x := by
    change (1-q • (∑ k ∈ Finset.range N,R k))*x = _
    simp only [sub_mul,one_mul,smul_mul_assoc,Finset.sum_mul,Finset.sum_sub_distrib,smul_sub,hConst]
  rw [hEq,norm_smul,Real.norm_of_nonneg hq]
  refine ((mul_le_mul_of_nonneg_left (norm_sum_le _ _) hq).trans
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun k _ => hNorm k)) hq)).trans_eq ?_
  unfold q
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,← mul_assoc,inv_mul_cancel₀ hN',one_mul]

end Bost.Analytic
