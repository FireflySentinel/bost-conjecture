module

public import Bost.LocallyCompact.HaarModerateQuasicentral
public import Bost.Analytic.EquivariantQuasicentral

@[expose] public section

noncomputable section
open Set Filter MeasureTheory MeasureTheory.Measure OAI.Quasicentral
open scoped Topology CStarAlgebra NNReal

namespace Bost.Amenable.HigsonKasparov.ProperExtension

section Resolvent

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

theorem resolvent_complement {x : A} (hx : 0 ≤ x) :
    ∃ y : A, OAI.Quasicentral.resolvent x + y = 1 ∧ y * (1 + x) = 1 ∧ (1 + x) * y = 1 ∧ 0 ≤ y := by
  have hcu : Continuous (fun t : ℝ≥0 => (1 + t)⁻¹) :=
    (continuous_const.add continuous_id).inv₀ fun t =>
      (add_pos_of_pos_of_nonneg one_pos zero_le).ne'
  have hcu' : Continuous (fun t : ℝ≥0 => 1 - (1 + t)⁻¹) := continuous_const.sub hcu
  have hc := hcu.continuousOn (s := spectrum ℝ≥0 x)
  have hc' := hcu'.continuousOn (s := spectrum ℝ≥0 x)
  have h1 : OAI.Quasicentral.resolvent x = cfc (fun t : ℝ≥0 => 1 - (1 + t)⁻¹) x :=
    cfcₙ_eq_cfc (hf := hcu'.continuousOn) (hf0 := by simp)
  have h2 : cfc (fun t : ℝ≥0 => 1 + t) x = 1 + x := by
    rw [cfc_const_add 1 (fun t : ℝ≥0 => t) x, cfc_id' ℝ≥0 x, map_one]
  refine ⟨cfc (fun t : ℝ≥0 => (1 + t)⁻¹) x, ?_, ?_, ?_, cfc_nonneg_of_predicate⟩
  · rw [h1, ← cfc_add (a := x) _ _ hc' hc, ← cfc_const_one ℝ≥0 x]
    refine cfc_congr fun t _ => tsub_add_cancel_of_le ?_
    exact inv_le_one_of_one_le₀ (le_add_of_nonneg_right zero_le)
  · rw [← h2, ← cfc_mul (a := x) _ _ hc (by fun_prop), ← cfc_const_one ℝ≥0 x]
    exact cfc_congr fun t _ => inv_mul_cancel₀ (by positivity)
  · rw [← h2, ← cfc_mul (a := x) _ _ (by fun_prop) hc, ← cfc_const_one ℝ≥0 x]
    exact cfc_congr fun t _ => mul_inv_cancel₀ (by positivity)

theorem norm_resolvent_commutator_le (a : A) {x : A} (hx : 0 ≤ x) :
    ‖a * OAI.Quasicentral.resolvent x - OAI.Quasicentral.resolvent x * a‖ ≤ ‖a * x - x * a‖ := by
  obtain ⟨y, hy, hyx, hxy, hy0⟩ := resolvent_complement hx
  have he : OAI.Quasicentral.resolvent x = 1 - y := eq_sub_of_add_eq hy
  have hy1 : ‖y‖ ≤ 1 := by
    refine (CStarAlgebra.norm_le_one_iff_of_nonneg _ hy0).mpr ?_
    rw [← hy]
    exact le_add_of_nonneg_left (resolvent_nonneg x)
  have h : a * OAI.Quasicentral.resolvent x - OAI.Quasicentral.resolvent x * a = y * (a * x - x * a) * y := by
    have h1 : y * (a * (1 + x)) * y = y * a := by
      rw [← mul_assoc, mul_assoc (y * a), hxy, mul_one]
    have h2 : y * ((1 + x) * a) * y = a * y := by
      rw [← mul_assoc, hyx, one_mul]
    have h3 : a * x - x * a = a * (1 + x) - (1 + x) * a := by
      rw [mul_add, add_mul, mul_one, one_mul, add_sub_add_left_eq_sub]
    rw [h3, mul_sub, sub_mul, h1, h2, he, mul_sub, sub_mul, mul_one, one_mul]
    abel
  rw [h]
  refine (norm_mul_le _ _).trans ?_
  refine (mul_le_mul (norm_mul_le _ _) hy1 (norm_nonneg _) (by positivity)).trans ?_
  rw [mul_one]
  exact (mul_le_mul_of_nonneg_right hy1 (norm_nonneg _)).trans (one_mul _).le

theorem norm_sub_mul_le_of_resolvent_le {e h x : A} {M : ℝ} (hM : 0 ≤ M) (hh : 0 ≤ h)
    (he1 : e ≤ 1) (he : OAI.Quasicentral.resolvent (M • h) ≤ e) :
    ‖x - e * x‖ ^ 2 ≤ ‖x‖ * (‖x‖ / (1 + M) + ‖x - h * x‖) := by
  obtain ⟨y, hy, hyx, _, hy0⟩ := resolvent_complement (smul_nonneg hM hh)
  have hy1 : ‖y‖ ≤ 1 := by
    refine (CStarAlgebra.norm_le_one_iff_of_nonneg _ hy0).mpr ?_
    rw [← hy]
    exact le_add_of_nonneg_left (resolvent_nonneg _)
  have hd0 : 0 ≤ 1 - e := sub_nonneg.mpr he1
  have hdy : 1 - e ≤ y := by
    rw [eq_sub_of_add_eq' hy]
    exact sub_le_sub_left he 1
  have hd1 : 1 - e ≤ 1 := by
    refine sub_le_self 1 ?_
    exact (resolvent_nonneg _).trans he
  have hsq : (1 - e) * (1 - e) ≤ 1 - e := by
    have hs := CFC.sqrt_mul_sqrt_self (1 - e) hd0
    have hr : star (CFC.sqrt (1 - e)) = CFC.sqrt (1 - e) :=
      (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg _)).star_eq
    have h := star_left_conjugate_le_conjugate hd1 (CFC.sqrt (1 - e))
    rw [hr, mul_one, hs] at h
    set r := CFC.sqrt (1 - e) with hrdef
    calc (1 - e) * (1 - e) = r * (1 - e) * r := by
          rw [← hs]
          simp only [mul_assoc]
      _ ≤ 1 - e := h
  have hxy : ‖y * x‖ ≤ ‖x‖ / (1 + M) + ‖x - h * x‖ := by
    have hM1 : 0 < 1 + M := by linarith
    have h1 : (1 + M) • (y * x) = x + M • (y * (x - h * x)) := by
      have h2 : y * ((1 + M • h) * x) = x := by rw [← mul_assoc, hyx, one_mul]
      conv_rhs => arg 1; rw [← h2]
      rw [add_mul, one_mul, smul_mul_assoc, mul_add, mul_smul_comm, mul_sub, smul_sub, add_smul,
        one_smul]
      abel
    have h3 : (1 + M) * ‖y * x‖ ≤ ‖x‖ + M * ‖x - h * x‖ := by
      rw [← Real.norm_of_nonneg hM1.le, ← norm_smul, h1]
      refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
      rw [norm_smul, Real.norm_of_nonneg hM]
      refine mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans ?_) hM
      exact (mul_le_mul_of_nonneg_right hy1 (norm_nonneg _)).trans (one_mul _).le
    rw [div_add' _ _ _ hM1.ne', le_div_iff₀ hM1]
    nlinarith [norm_nonneg (x - h * x)]
  have h1 : star (x - e * x) * (x - e * x) ≤ star x * y * x := by
    have h2 : x - e * x = (1 - e) * x := by rw [sub_mul, one_mul]
    have h3 : star (1 - e) = 1 - e := (IsSelfAdjoint.of_nonneg hd0).star_eq
    rw [h2, star_mul, h3]
    calc star x * (1 - e) * ((1 - e) * x) = star x * ((1 - e) * (1 - e)) * x := by
          simp only [mul_assoc]
      _ ≤ star x * y * x := star_left_conjugate_le_conjugate (hsq.trans hdy) x
  have h4 := CStarAlgebra.norm_le_norm_of_le_of_nonneg h1 (star_mul_self_nonneg _)
  rw [CStarRing.norm_star_mul_self, ← pow_two] at h4
  refine h4.trans ?_
  rw [mul_assoc]
  refine (norm_mul_le _ _).trans ?_
  rw [norm_star]
  exact mul_le_mul_of_nonneg_left hxy (norm_nonneg _)

end Resolvent

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [LocallyCompactSpace G]
  [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  (α : IsometricAction ℂ G A) [α.StronglyContinuous] [α.PreservesStar]

def actionStarEquiv (g : G) : A ≃⋆ₐ[ℂ] A :=
  { α g with
    map_star' := fun a => IsometricAction.PreservesStar.map_star (α := α) g a
    map_smul' := α.map_smul g }

theorem exists_quasiInvariantUnit (J : OAI.Pureness.ClosedStarIdeal A)
    (hJ : ∀ g a, a ∈ J.ideal → α g a ∈ J.ideal) (F W : Finset A) (hW : ∀ x ∈ W, x ∈ J.ideal)
    {K : Set G} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ e : A, e ∈ J.ideal ∧ 0 ≤ e ∧ ‖e‖ ≤ 1 ∧ (∀ g ∈ K, ‖α g e - e‖ < ε) ∧
      (∀ a ∈ F, ‖a * e - e * a‖ < ε) ∧ (∀ x ∈ W, ‖x - e * x‖ < ε) := by
  classical
  borelize G
  obtain ⟨w⟩ := Bost.LocallyCompact.exists_haarModerateWeight (haar : Measure G) hK
  obtain ⟨e₀, he₀, hcomm, happrox⟩ := w.exists_quasicentralAverageSequence α J hJ F W hW
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  have hN0 : 0 < N + 1 := Nat.succ_pos N
  have hNinv : ((N + 1 : ℕ) : ℝ)⁻¹ < ε := by simpa only [Nat.cast_add, Nat.cast_one, one_div] using hN
  set C := w.factor with hC
  have hC1 : 1 ≤ C := w.factor_one_le
  have hC0 : 0 ≤ C := zero_le_one.trans hC1
  let S : ℝ := ∑ x ∈ W, ‖x‖ ^ 2
  have hS : 0 ≤ S := Finset.sum_nonneg fun x _ => sq_nonneg _
  let M : ℝ := 2 * S / ε ^ 2
  have hM : 0 ≤ M := div_nonneg (by positivity) (sq_nonneg _)
  let h₀ (n : ℕ) : A := w.averageAction α (e₀ n)
  have hF : ∀ᶠ n in atTop, ∀ a ∈ F, C ^ (N + 1) * M * ‖a * h₀ n - h₀ n * a‖ < ε := by
    rw [eventually_all_finset]
    intro a ha
    have ht := (tendsto_zero_iff_norm_tendsto_zero.mp (hcomm a ha)).const_mul (C ^ (N + 1) * M)
    rw [mul_zero] at ht
    exact ht.eventually_lt_const hε
  have hW' : ∀ᶠ n in atTop, ∀ x ∈ W, ‖x‖ * ‖x - h₀ n * x‖ < ε ^ 2 / 2 := by
    rw [eventually_all_finset]
    intro x hx
    have ht := (tendsto_iff_norm_sub_tendsto_zero.mp (happrox x hx)).const_mul ‖x‖
    rw [mul_zero] at ht
    refine (ht.eventually_lt_const (by positivity : (0 : ℝ) < ε ^ 2 / 2)).mono fun n hn => ?_
    rwa [norm_sub_rev]
  obtain ⟨n, hFn, hWn⟩ := (hF.and hW').exists
  have hh₀ : 0 ≤ h₀ n := w.averageAction_nonnegative α (he₀ n).2.1
  have hhJ : h₀ n ∈ J.ideal := w.averageAction_mem_ideal α J _ fun g => hJ g _ (he₀ n).1
  let h : A := M • h₀ n
  have hh : 0 ≤ h := smul_nonneg hM hh₀
  have hhJ' : h ∈ J.ideal := by
    change (M : ℝ) • h₀ n ∈ J.idealStarAlgebra
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
    exact J.idealStarAlgebra.smul_mem _ hhJ
  let e := logarithmicAverage C 1 h (N + 1)
  have hres (k : ℕ) : OAI.Quasicentral.resolvent h ≤ OAI.Quasicentral.resolvent ((1 * C ^ k) • h) := by
    have hk : 1 ≤ C ^ k := one_le_pow₀ hC1
    refine resolvent_mono hh (smul_nonneg (by positivity) hh) ?_
    rw [one_mul]
    calc h = (1 : ℝ) • h := (one_smul _ _).symm
      _ ≤ (C ^ k) • h := smul_le_smul_of_nonneg_right hk hh
  have hN' : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr hN0
  have hlow : OAI.Quasicentral.resolvent h ≤ e := by
    have h1 : OAI.Quasicentral.resolvent h =
        ((N + 1 : ℕ) : ℝ)⁻¹ • ∑ _k ∈ Finset.range (N + 1), OAI.Quasicentral.resolvent h := by
      rw [Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
        inv_mul_cancel₀ hN'.ne', one_smul]
    rw [h1]
    exact smul_le_smul_of_nonneg_left (Finset.sum_le_sum fun k _ => hres k)
      (inv_nonneg.mpr hN'.le)
  have he0 : 0 ≤ e := logarithmicAverage_nonneg _ _ _ _
  have he1 : e ≤ 1 := logarithmicAverage_le_one _ _ _ hN0
  have heJ : e ∈ J.ideal := by
    change ((N + 1 : ℕ) : ℝ)⁻¹ • ∑ k ∈ Finset.range (N + 1), OAI.Quasicentral.resolvent ((1 * C ^ k) • h) ∈
      J.idealStarAlgebra
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
    refine J.idealStarAlgebra.smul_mem _ (J.idealStarAlgebra.sum_mem fun k _ => ?_)
    refine nnreal_cfc_mem J.idealStarAlgebra J.isClosed _ ?_ (smul_nonneg (by positivity) hh)
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
    exact J.idealStarAlgebra.smul_mem _ hhJ'
  refine ⟨e, heJ, he0, (CStarAlgebra.norm_le_one_iff_of_nonneg _ he0).mpr he1, fun g hg => ?_,
    fun a ha => ?_, fun x hx => ?_⟩
  · have hd (u : G) (hu : α u (h₀ n) ≤ C • h₀ n) : actionStarEquiv α u h ≤ C • h := by
      have hr (z : A) : α u (M • z) = M • α u z := by
        rw [RCLike.real_smul_eq_coe_smul (K := ℂ) M z, α.map_smul,
          ← RCLike.real_smul_eq_coe_smul (K := ℂ) M]
      change α u (M • h₀ n) ≤ C • (M • h₀ n)
      rw [hr, smul_comm C M]
      exact smul_le_smul_of_nonneg_left hu hM
    have hinv : (actionStarEquiv α g).symm h ≤ C • h := by
      have hs' : (α g).symm h = α g⁻¹ h := by
        apply (α g).injective
        rw [(α g).apply_symm_apply, ← α.mul_apply, mul_inv_cancel, α.one_apply]
      have hs : (actionStarEquiv α g).symm h = actionStarEquiv α g⁻¹ h := hs'
      rw [hs]
      exact hd g⁻¹ (w.averageAction_dominates_inverse α (he₀ n).2.1 hg)
    exact (Bost.Analytic.logarithmicAverage_automorphism_sub_norm_le (actionStarEquiv α g) hC0
      zero_le_one hh (N + 1) (hd g (w.averageAction_dominates_translate α (he₀ n).2.1 hg))
      hinv).trans_lt hNinv
  · have hk (k : ℕ) (hk : k ∈ Finset.range (N + 1)) :
        ‖a * OAI.Quasicentral.resolvent ((1 * C ^ k) • h) - OAI.Quasicentral.resolvent ((1 * C ^ k) • h) * a‖ ≤
          C ^ (N + 1) * M * ‖a * h₀ n - h₀ n * a‖ := by
      refine (norm_resolvent_commutator_le a (smul_nonneg (by positivity) hh)).trans ?_
      have h1 : a * ((1 * C ^ k) • h) - ((1 * C ^ k) • h) * a =
          (C ^ k * M) • (a * h₀ n - h₀ n * a) := by
        simp only [h, one_mul, smul_smul, mul_smul_comm, smul_mul_assoc, smul_sub]
      rw [h1, norm_smul, Real.norm_of_nonneg (mul_nonneg (pow_nonneg hC0 k) hM)]
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hM) (norm_nonneg _)
      exact pow_le_pow_right₀ hC1 (Finset.mem_range.mp hk).le
    have h1 : a * e - e * a = ((N + 1 : ℕ) : ℝ)⁻¹ • ∑ k ∈ Finset.range (N + 1),
        (a * OAI.Quasicentral.resolvent ((1 * C ^ k) • h) - OAI.Quasicentral.resolvent ((1 * C ^ k) • h) * a) := by
      simp only [e, logarithmicAverage, mul_smul_comm, smul_mul_assoc, Finset.mul_sum,
        Finset.sum_mul, Finset.sum_sub_distrib, smul_sub]
    have h2 : ‖a * e - e * a‖ ≤ C ^ (N + 1) * M * ‖a * h₀ n - h₀ n * a‖ := by
      rw [h1, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hN'.le), inv_mul_le_iff₀ hN']
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hk).trans_eq ?_)
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    exact h2.trans_lt (hFn a ha)
  · have h1 := norm_sub_mul_le_of_resolvent_le (x := x) hM hh₀ he1 hlow
    have h2 : ‖x‖ * (‖x‖ / (1 + M)) < ε ^ 2 / 2 := by
      have h3 : ‖x‖ ^ 2 ≤ S := Finset.single_le_sum (f := fun x : A => ‖x‖ ^ 2)
        (fun _ _ => sq_nonneg _) hx
      have hM1 : 0 < 1 + M := by linarith
      rw [mul_div_assoc', div_lt_iff₀ hM1, ← pow_two]
      have h4 : ε ^ 2 / 2 * (1 + M) = ε ^ 2 / 2 + S := by
        simp only [M]
        field_simp
      rw [h4]
      exact h3.trans_lt (lt_add_of_pos_left _ (by positivity))
    have h5 : ‖x - e * x‖ ^ 2 < ε ^ 2 := by
      refine h1.trans_lt ?_
      rw [mul_add]
      linarith [hWn x hx]
    exact lt_of_pow_lt_pow_left₀ 2 hε.le h5

end Bost.Amenable.HigsonKasparov.ProperExtension
