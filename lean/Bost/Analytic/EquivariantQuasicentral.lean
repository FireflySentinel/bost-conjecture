module

public import OAI.Analysis.JiangSu.CentralSequences.QuasicentralFinite

@[expose] public section

noncomputable section
open Filter
open scoped Topology CStarAlgebra NNReal

namespace Bost.Analytic

open OAI.Quasicentral

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

private def automorphismCLM (u : A ≃⋆ₐ[ℂ] A) : A →L[ℝ] A :=
  (u.toAlgEquiv.toLinearEquiv.toLinearMap.mkContinuous 1 (fun x =>
    (NonUnitalStarAlgHom.norm_apply_le u.toStarAlgHom.toNonUnitalStarAlgHom x).trans_eq (one_mul _).symm)).restrictScalars ℝ

private theorem automorphism_nonneg (u : A ≃⋆ₐ[ℂ] A) {x : A} (hx : 0 ≤ x) : 0 ≤ u x := by
  obtain ⟨y,rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hx
  rw [map_mul,map_star]
  exact star_mul_self_nonneg _

private theorem automorphism_mono (u : A ≃⋆ₐ[ℂ] A) : Monotone u := by
  intro x y h
  have h' := automorphism_nonneg u (sub_nonneg.mpr h)
  rwa [map_sub,sub_nonneg] at h'

private theorem automorphism_resolvent (u : A ≃⋆ₐ[ℂ] A) (a : A) (ha : 0 ≤ a) :
    u (resolvent a) = resolvent (u a) :=
  u.toStarAlgHom.toNonUnitalStarAlgHom.map_cfcₙ (fun x : ℝ≥0 => 1-(1+x)⁻¹) a
    (by fun_prop (disch := intro _ _; positivity)) (by simp) (by fun_prop) ha (automorphism_nonneg u ha)

theorem exists_automorphismDomination {ι : Type*} [Fintype ι] (u : ι → A ≃⋆ₐ[ℂ] A)
    (J : NonUnitalStarSubalgebra ℂ A) (hJ : IsClosed (J : Set A))
    (hJU : ∀ i a, a ∈ J → u i a ∈ J) (a : A) (haJ : a ∈ J) (ha : 0 ≤ a) :
    ∃ h : A, h ∈ J ∧ 0 ≤ h ∧ a ≤ h ∧ ∀ i, u i h ≤ (2*((Fintype.card ι : ℝ)+1)) • h := by
  let C : ℝ := 2*((Fintype.card ι : ℝ)+1)
  let L (i : ι) := automorphismCLM (u i)
  let avg : A →L[ℝ] A := C⁻¹ • ∑ i, L i
  have hC : 0 < C := by unfold C; positivity
  have hAvg (x : A) : avg x = C⁻¹ • ∑ i, u i x := by
    simp only [avg,smul_apply,sum_apply]
    rfl
  have hp (x : A) (hx : 0 ≤ x) : 0 ≤ avg x := by
    rw [hAvg]
    exact smul_nonneg (inv_nonneg.mpr hC.le) (Finset.sum_nonneg fun i _ => automorphism_nonneg _ hx)
  have hNorm (x : A) : ‖avg x‖ ≤ (1/2 : ℝ)*‖x‖ := by
    rw [hAvg,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hC.le)]
    calc
      _ ≤ C⁻¹ * ∑ i, ‖u i x‖ := mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hC.le)
      _ = ((Fintype.card ι : ℝ)/C)*‖x‖ := by
        have hIso (i : ι) : ‖u i x‖ = ‖x‖ :=
          NonUnitalStarAlgHom.norm_map (u i).toStarAlgHom.toNonUnitalStarAlgHom (u i).injective x
        simp only [hIso,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ((div_le_iff₀ hC).mpr (by unfold C; linarith)) (norm_nonneg _)
  let f (n : ℕ) := (avg^[n]) a
  have hf₀ (n : ℕ) : 0 ≤ f n := by
    induction n with
    | zero => exact ha
    | succ n ih =>
      change 0 ≤ (avg^[n+1]) a
      rw [Function.iterate_succ_apply']
      exact hp (f n) ih
  have hfJ (n : ℕ) : f n ∈ J := by
    induction n with
    | zero => exact haJ
    | succ n ih =>
      change (avg^[n+1]) a ∈ J
      rw [Function.iterate_succ_apply',hAvg]
      exact J.smul_mem _ (J.sum_mem fun i _ => hJU i _ ih)
  have hfN (n : ℕ) : ‖f n‖ ≤ (1/2 : ℝ)^n*‖a‖ := by
    induction n with
    | zero => simp [f]
    | succ n ih =>
      change ‖(avg^[n+1]) a‖ ≤ _
      rw [Function.iterate_succ_apply']
      exact (hNorm (f n)).trans ((mul_le_mul_of_nonneg_left ih (by norm_num)).trans_eq
        (by rw [pow_succ]; ring))
  have hf : Summable f := Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num : (1/2 : ℝ)<1)).mul_right ‖a‖) hfN
  let h := ∑' n, f n
  have hh₀ : 0 ≤ h := tsum_nonneg hf₀
  have hhJ : h ∈ J := hJ.mem_of_tendsto hf.hasSum.tendsto_sum_nat
    (Eventually.of_forall fun n => J.sum_mem fun k _ => hfJ k)
  have hh : a+avg h=h := by
    rw [avg.map_tsum hf]
    simpa only [h,f,Function.iterate_succ_apply',Function.iterate_zero,Function.id_def] using hf.tsum_eq_zero_add.symm
  have hAvgLe : avg h ≤ h := (le_add_of_nonneg_left ha).trans_eq hh
  refine ⟨h,hhJ,hh₀,(le_add_of_nonneg_right (hp h hh₀)).trans_eq hh,?_⟩
  intro i
  have hi : u i h ≤ ∑ j, u j h := Finset.single_le_sum
    (fun j _ => automorphism_nonneg (u j) hh₀) (Finset.mem_univ i)
  have hSum := smul_le_smul_of_nonneg_left hAvgLe hC.le
  rw [hAvg,smul_smul,mul_inv_cancel₀ hC.ne',one_smul] at hSum
  exact hi.trans hSum

private theorem logarithmicAverage_automorphism_le (u : A ≃⋆ₐ[ℂ] A) {C t : ℝ}
    (hC : 0 ≤ C) (ht : 0 ≤ t) {h : A} (hh : 0 ≤ h) (N : ℕ)
    (hdom : u h ≤ C • h) : u (logarithmicAverage C t h N) ≤
      logarithmicAverage C t h N + (N : ℝ)⁻¹ • (1 : A) := by
  let f (k : ℕ) := resolvent ((t*C^k) • h)
  have hs (k : ℕ) : u (f k) ≤ f (k+1) := by
    unfold f
    have htk : 0 ≤ t*C^k := mul_nonneg ht (pow_nonneg hC k)
    rw [automorphism_resolvent _ _ (smul_nonneg htk hh)]
    change resolvent (automorphismCLM u ((t*C^k) • h)) ≤ _
    rw [map_smul]
    refine (resolvent_mono (smul_nonneg htk (automorphism_nonneg u hh))
      (smul_nonneg htk (smul_nonneg hC hh)) (smul_le_smul_of_nonneg_left hdom htk)).trans_eq ?_
    congr 1
    rw [smul_smul,pow_succ,mul_assoc]
  have he : ∑ k ∈ Finset.range N, f (k+1) =
      (∑ k ∈ Finset.range N, f k) + f N - f 0 :=
    eq_sub_iff_add_eq.mpr ((Finset.sum_range_succ f N).symm.trans (Finset.sum_range_succ' f N)).symm
  have hsum : (∑ k ∈ Finset.range N, f (k+1)) ≤ (∑ k ∈ Finset.range N, f k)+(1:A) := by
    rw [he]
    exact (sub_le_self _ (resolvent_nonneg _)).trans (add_le_add le_rfl (resolvent_le_one _))
  change automorphismCLM u ((N:ℝ)⁻¹ • ∑ k ∈ Finset.range N, f k) ≤ _
  rw [map_smul,map_sum]
  calc
    _ ≤ (N:ℝ)⁻¹ • ∑ k ∈ Finset.range N, f (k+1) :=
      smul_le_smul_of_nonneg_left (Finset.sum_le_sum fun k _ => hs k) (inv_nonneg.mpr (Nat.cast_nonneg N))
    _ ≤ (N:ℝ)⁻¹ • ((∑ k ∈ Finset.range N, f k)+(1:A)) :=
      smul_le_smul_of_nonneg_left hsum (inv_nonneg.mpr (Nat.cast_nonneg N))
    _ = _ := by rw [smul_add]; rfl

theorem logarithmicAverage_automorphism_sub_norm_le (u : A ≃⋆ₐ[ℂ] A) {C t : ℝ}
    (hC : 0 ≤ C) (ht : 0 ≤ t) {h : A} (hh : 0 ≤ h) (N : ℕ)
    (hdom : u h ≤ C • h) (hdomInv : u.symm h ≤ C • h) :
    ‖u (logarithmicAverage C t h N)-logarithmicAverage C t h N‖ ≤ (N : ℝ)⁻¹ := by
  let e := logarithmicAverage C t h N
  have he := logarithmicAverage_nonneg C t h N
  have hUp : u e ≤ e+(N : ℝ)⁻¹ • (1 : A) :=
    logarithmicAverage_automorphism_le u hC ht hh N hdom
  have hLow : e ≤ u e+(N : ℝ)⁻¹ • (1 : A) := by
    have h := automorphism_mono u (logarithmicAverage_automorphism_le u.symm hC ht hh N hdomInv)
    change u (u.symm e) ≤ automorphismCLM u (e+(N : ℝ)⁻¹ • (1 : A)) at h
    have hU (x : A) : automorphismCLM u x = u x := rfl
    rwa [StarAlgEquiv.apply_symm_apply,map_add,map_smul,hU,hU,map_one] at h
  exact selfadjoint_norm_le_of_order_bounds
    ((IsSelfAdjoint.of_nonneg (automorphism_nonneg u he)).sub (.of_nonneg he))
    (inv_nonneg.mpr (Nat.cast_nonneg N))
    ((le_sub_iff_add_le).mpr ((neg_add_le_iff_le_add).mpr (by simpa [add_comm] using hLow)))
    (sub_le_iff_le_add.mpr (by simpa only [add_comm] using hUp))

theorem exists_automorphismContraction {ι : Type*} [Fintype ι] (u : ι → A ≃⋆ₐ[ℂ] A)
    (hInv : ∀ i, ∃ j, u j = (u i).symm)
    (J : NonUnitalStarSubalgebra ℂ A) (hJ : IsClosed (J : Set A))
    (hJU : ∀ i a, a ∈ J → u i a ∈ J) {e₀ : A} (he₀J : e₀ ∈ J) (he₀ : 0 ≤ e₀)
    (he₀n : ‖e₀‖ < 1) {N : ℕ} (hN : 0 < N) :
    ∃ e ∈ J, 0 ≤ e ∧ ‖e‖ < 1 ∧ e₀ ≤ e ∧ ∀ i, ‖u i e-e‖ ≤ (N : ℝ)⁻¹ := by
  let h₀ := inverseResolvent e₀
  have hh₀ : h₀ ∈ J := nnreal_cfc_mem J hJ _ he₀J he₀
  obtain ⟨h,hhJ,hh,hLower,hDom⟩ := exists_automorphismDomination u J hJ hJU h₀ hh₀ (inverseResolvent_nonneg e₀)
  let C : ℝ := 2*((Fintype.card ι : ℝ)+1)
  have hC : 1 ≤ C := by
    unfold C
    have := Nat.cast_nonneg (α := ℝ) (Fintype.card ι)
    linarith
  let e := logarithmicAverage C 1 h N
  have he₀' : e₀ ≤ resolvent h :=
    (resolvent_inverseResolvent he₀ he₀n).symm.le.trans (resolvent_mono (inverseResolvent_nonneg e₀) hh hLower)
  have heJ : e ∈ J :=
    J.smul_mem _ (J.sum_mem fun i _ => nnreal_cfc_mem J hJ _ (J.smul_mem _ hhJ) (smul_nonneg (by positivity) hh))
  have hNorm : ‖e‖ < 1 := by
    let f (i : ℕ) := resolvent ((1*C^i) • h)
    have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hRange : (Finset.range N).Nonempty := ⟨0,Finset.mem_range.mpr hN⟩
    have hSum : (∑ i ∈ Finset.range N, ‖f i‖) < N :=
      (Finset.sum_lt_sum_of_nonempty hRange fun i _ => resolvent_norm_lt_one _).trans_eq
        (by simp)
    change ‖(N : ℝ)⁻¹ • ∑ i ∈ Finset.range N, f i‖ < 1
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hN'.le)]
    exact ((mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hN'.le)).trans_lt
      (mul_lt_mul_of_pos_left hSum (inv_pos.mpr hN'))).trans_eq (inv_mul_cancel₀ hN'.ne')
  refine ⟨e,heJ,logarithmicAverage_nonneg C 1 h N,hNorm,logarithmicAverage_dominates hC hh he₀' hN,?_⟩
  intro i
  obtain ⟨j,hj⟩ := hInv i
  exact logarithmicAverage_automorphism_sub_norm_le (u i) (zero_le_one.trans hC) zero_le_one hh N
    (hDom i) (hj ▸ hDom j)

theorem exists_equivariantQuasicentralContraction {ι : Type*} [Fintype ι]
    (J : OAI.Pureness.ClosedStarIdeal A) (τ : ι → A ≃⋆ₐ[ℂ] A)
    (hτ : ∀ i a, a ∈ J.ideal → τ i a ∈ J.ideal)
    (hτinv : ∀ i a, a ∈ J.ideal → (τ i).symm a ∈ J.ideal)
    (p : A) (hpJ : p ∈ J.ideal) (hp : 0 ≤ p) (hpNorm : ‖p‖ < 1)
    (F W : Finset A) (hW : ∀ x ∈ W, x ∈ J.ideal) {ε : ℝ} (hε : 0 < ε) :
    ∃ e ∈ J.ideal, 0 ≤ e ∧ ‖e‖ < 1 ∧ p ≤ e ∧ (∀ i, ‖τ i e-e‖ < ε) ∧
      (∀ a ∈ F, ‖a*e-e*a‖ < ε) ∧ (∀ x ∈ W, ‖x-e*x‖ ≤ ε) := by
  classical
  choose u coef hExpansion hCoef using fun a : A => CStarAlgebra.exists_sum_four_unitary a
  let seed : (↥F × Fin 4) ⊕ ι → A ≃⋆ₐ[ℂ] A
    | Sum.inl (a,i) => Unitary.conjStarAlgAut ℂ A (u a i)
    | Sum.inr i => τ i
  let pair (x : ((↥F × Fin 4) ⊕ ι) × Bool) :=
    if x.2 then seed x.1 else (seed x.1).symm
  have hInv (x : ((↥F × Fin 4) ⊕ ι) × Bool) : ∃ y, pair y = (pair x).symm := by
    obtain ⟨i,b⟩ := x
    refine ⟨(i,!b),?_⟩
    cases b <;> simp [pair]
  have hIdeal (x : ((↥F × Fin 4) ⊕ ι) × Bool) (a : A) (ha : a ∈ J.idealStarAlgebra) :
      pair x a ∈ J.idealStarAlgebra := by
    change a ∈ J.ideal at ha
    change pair x a ∈ J.ideal
    rcases x with ⟨i,b⟩
    rcases i with ⟨v,k⟩ | i
    · cases b with
      | false => simpa [pair,seed,Unitary.conjStarAlgAut_symm,conjugate_apply] using
          OAI.Quasicentral.ideal_conjugate_mem J (star (u v k)) ha
      | true => exact OAI.Quasicentral.ideal_conjugate_mem J (u v k) ha
    · cases b with
      | false => exact hτinv i a ha
      | true => exact hτ i a ha
  let K : ℝ := 1+∑ a ∈ F, 2*‖a‖
  have hK₁ : 1 ≤ K := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => by positivity)
  have hK : 0 < K := zero_lt_one.trans_le hK₁
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt (div_pos hε hK)
  have hN : ((n+1 : ℕ) : ℝ)⁻¹ < ε/K := by simpa only [Nat.cast_succ,one_div] using hn
  obtain ⟨v,hvJ,hv,hvNorm,hApprox⟩ := OAI.Quasicentral.exists_strict_ideal_contraction J W hW hε
  let h := inverseResolvent p+inverseResolvent v
  let w := OAI.Quasicentral.resolvent h
  have hhP := inverseResolvent_nonneg p
  have hhV := inverseResolvent_nonneg v
  have hh : 0 ≤ h := add_nonneg hhP hhV
  have hhJ : h ∈ J.idealStarAlgebra := J.idealStarAlgebra.add_mem
    (nnreal_cfc_mem J.idealStarAlgebra J.isClosed _ hpJ hp)
    (nnreal_cfc_mem J.idealStarAlgebra J.isClosed _ hvJ hv)
  have hWJ : w ∈ J.idealStarAlgebra := nnreal_cfc_mem J.idealStarAlgebra J.isClosed _ hhJ hh
  have hpw : p ≤ w := (resolvent_inverseResolvent hp hpNorm).symm.le.trans
    (resolvent_mono hhP hh (le_add_of_nonneg_right hhV))
  have hvw : v ≤ w := (resolvent_inverseResolvent hv hvNorm).symm.le.trans
    (resolvent_mono hhV hh (le_add_of_nonneg_left hhP))
  obtain ⟨e,heJ,he,heNorm,hwe,hAlmost⟩ := exists_automorphismContraction pair hInv J.idealStarAlgebra
    J.isClosed hIdeal hWJ (resolvent_nonneg _) (resolvent_norm_lt_one _) (Nat.succ_pos n)
  refine ⟨e,heJ,he,heNorm,hpw.trans hwe,?_,?_,?_⟩
  · intro i
    exact (hAlmost (Sum.inr i,true)).trans_lt (hN.trans_le ((div_le_iff₀ hK).mpr (by nlinarith)))
  · intro a ha
    have hUnitary (i : Fin 4) : ‖(u a i : A)*e-e*(u a i : A)‖ ≤ ((n+1 : ℕ) : ℝ)⁻¹ := by
      have hIdentity : (u a i : A)*e-e*(u a i : A) =
          (conjugate (u a i) e-e)*(u a i : A) := by simp [sub_mul,mul_assoc]
      rw [hIdentity]
      exact ((Unitary.mulRight ℝ (u a i)).norm_map _).trans_le (hAlmost (Sum.inl (⟨a,ha⟩,i),true))
    have hBound : 2*‖a‖ ≤ K :=
      (Finset.single_le_sum (f := fun b : A => 2*‖b‖) (fun b _ => by positivity) ha).trans
        (le_add_of_nonneg_left zero_le_one)
    calc
      ‖a*e-e*a‖ = ‖∑ i, coef a i • ((u a i : A)*e-e*(u a i : A))‖ := by
        congr 1
        conv_lhs => rw [hExpansion a]
        simp only [Finset.sum_mul,Finset.mul_sum,smul_mul_assoc,mul_smul_comm,smul_sub,Finset.sum_sub_distrib]
      _ ≤ ∑ i, ‖coef a i‖*‖(u a i : A)*e-e*(u a i : A)‖ := by
        simpa only [norm_smul] using norm_sum_le Finset.univ (fun i : Fin 4 =>
          coef a i • ((u a i : A)*e-e*(u a i : A)))
      _ ≤ ∑ _ : Fin 4, (‖a‖/2)*((n+1 : ℕ) : ℝ)⁻¹ :=
        Finset.sum_le_sum fun i _ => mul_le_mul (hCoef a i) (hUnitary i) (norm_nonneg _) (by positivity)
      _ = 2*‖a‖*((n+1 : ℕ) : ℝ)⁻¹ := by simp; ring
      _ ≤ K*((n+1 : ℕ) : ℝ)⁻¹ := mul_le_mul_of_nonneg_right hBound (by positivity)
      _ < K*(ε/K) := mul_lt_mul_of_pos_left hN hK
      _ = ε := mul_div_cancel₀ ε hK.ne'
  · intro x hx
    have heOne := (CStarAlgebra.norm_le_one_iff_of_nonneg _ he).mp heNorm.le
    exact CStarAlgebra.norm_sub_mul_self_le x hv ⟨hvw.trans hwe,heOne⟩ hε.le (hApprox x hx).le

theorem exists_monotoneEquivariantQuasicentralSequence
    (J : OAI.Pureness.ClosedStarIdeal A) (τ : ℕ → A ≃⋆ₐ[ℂ] A)
    (hτ : ∀ i a, a ∈ J.ideal → τ i a ∈ J.ideal)
    (hτinv : ∀ i a, a ∈ J.ideal → (τ i).symm a ∈ J.ideal)
    (F W : ℕ → Finset A) (δ : ℕ → ℝ) (hδ : ∀ n, 0 < δ n)
    (hW : ∀ n x, x ∈ W n → x ∈ J.ideal) :
    ∃ u : ℕ → A, u 0 = 0 ∧ Monotone u ∧
      (∀ n, u n ∈ J.ideal ∧ 0 ≤ u n ∧ ‖u n‖ < 1) ∧
      (∀ n i, i ≤ n → ‖τ i (u (n+1))-u (n+1)‖ < δ n) ∧
      (∀ n a, a ∈ F n → ‖a*u (n+1)-u (n+1)*a‖ < δ n) ∧
      (∀ n x, x ∈ W n → ‖x-u (n+1)*x‖ ≤ δ n) := by
  classical
  let V := {x : A // x ∈ J.ideal ∧ 0 ≤ x ∧ ‖x‖ < 1}
  have hNext (n : ℕ) (p : V) : ∃ e : V, p.val ≤ e.val ∧
      (∀ i, i ≤ n → ‖τ i e.val-e.val‖ < δ n) ∧
      (∀ a ∈ F n, ‖a*e.val-e.val*a‖ < δ n) ∧
      (∀ x ∈ W n, ‖x-e.val*x‖ ≤ δ n) := by
    obtain ⟨e,heJ,he,heNorm,hpe,hEq,hF,hW'⟩ := exists_equivariantQuasicentralContraction J
      (fun i : Fin (n+1) => τ i) (fun i => hτ i) (fun i => hτinv i) p.val p.property.1 p.property.2.1
      p.property.2.2 (F n) (W n) (hW n) (hδ n)
    exact ⟨⟨e,heJ,he,heNorm⟩,hpe,fun i hi => hEq ⟨i,Nat.lt_succ_of_le hi⟩,hF,hW'⟩
  let next (n : ℕ) (x : V) := (hNext n x).choose
  let uV : ℕ → V := Nat.rec ⟨0,J.ideal.zero_mem,le_rfl,by simp⟩ next
  let u (n : ℕ) := (uV n).val
  have hStep (n : ℕ) := (hNext n (uV n)).choose_spec
  exact ⟨u,rfl,monotone_nat_of_le_succ (fun n => (hStep n).1),fun n => (uV n).property,
    fun n => (hStep n).2.1,fun n => (hStep n).2.2.1,fun n => (hStep n).2.2.2⟩

end Bost.Analytic
