module

public import Bost.Lafforgue.Banach.TensorCoeff
public import Bost.Analytic.BanachApproximateSurjection

@[expose] public section

noncomputable section

open scoped TensorProduct unitInterval
open UniformSpace Bost.Analytic Bost.Analytic.BanachPair Bost.LocallyCompact

namespace Bost.Lafforgue

section Lift

variable {V V' N : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup V']
  [NormedSpace ℂ V'] [NormedAddCommGroup N] [NormedSpace ℂ N]

theorem map_tensorSum_lift (S : V →L[ℂ] V') (pre : V' → V) (hpre : ∀ a, S (pre a) = a)
    (l : List (V' × N)) :
    TensorProduct.map S.toLinearMap (ContinuousLinearMap.id ℂ N).toLinearMap
      (tensorSum ℂ (l.map fun p => (pre p.1, p.2))) = tensorSum ℂ l := by
  induction l with
  | nil => simp
  | cons p l ih =>
    rw [List.map_cons, tensorSum_cons, tensorSum_cons, map_add, ih, TensorProduct.map_tmul]
    simp [hpre]

omit [NormedSpace ℂ V] [NormedSpace ℂ V'] [NormedSpace ℂ N] in
theorem tensorCost_lift (pre : V' → V) (K : ℝ) (hpre : ∀ a, ‖pre a‖ ≤ K * ‖a‖)
    (l : List (V' × N)) : tensorCost (l.map fun p => (pre p.1, p.2)) ≤ K * tensorCost l := by
  induction l with
  | nil => simp
  | cons p l ih =>
    rw [List.map_cons, tensorCost_cons, tensorCost_cons, mul_add]
    refine add_le_add ?_ ih
    show ‖pre p.1‖ * ‖p.2‖ ≤ K * (‖p.1‖ * ‖p.2‖)
    calc ‖pre p.1‖ * ‖p.2‖ ≤ (K * ‖p.1‖) * ‖p.2‖ :=
          mul_le_mul_of_nonneg_right (hpre p.1) (norm_nonneg _)
      _ = K * (‖p.1‖ * ‖p.2‖) := by ring

theorem exists_lift (S : V →L[ℂ] V') (K : ℝ) (hK : 0 ≤ K)
    (hpre : ∀ a, ∃ v, S v = a ∧ ‖v‖ ≤ K * ‖a‖) (w' : V' ⊗[ℂ] N) {δ : ℝ} (hδ : 0 < δ) :
    ∃ w : V ⊗[ℂ] N, TensorProduct.map S.toLinearMap (ContinuousLinearMap.id ℂ N).toLinearMap w = w' ∧
      projNorm w ≤ K * (projNorm w' + δ) := by
  choose pre hpre1 hpre2 using hpre
  obtain ⟨l, hl, hc⟩ := exists_lt_projNorm w' hδ
  refine ⟨tensorSum ℂ (l.map fun p => (pre p.1, p.2)), by rw [map_tensorSum_lift S pre hpre1, hl], ?_⟩
  calc projNorm (tensorSum ℂ (l.map fun p => (pre p.1, p.2)))
        ≤ tensorCost (l.map fun p => (pre p.1, p.2)) := projNorm_le _ rfl
    _ ≤ K * tensorCost l := tensorCost_lift pre K hpre2 l
    _ ≤ K * (projNorm w' + δ) := mul_le_mul_of_nonneg_left hc.le hK

end Lift

namespace CoeffData

section Trans

variable {𝒞 𝒞' N 𝒟 𝒟' : Type*} [NonUnitalNormedRing 𝒞] [NormedSpace ℂ 𝒞]
  [NonUnitalNormedRing 𝒞'] [NormedSpace ℂ 𝒞'] [NonUnitalNormedRing N] [NormedSpace ℂ N]
  [NonUnitalNormedRing 𝒟] [NormedSpace ℂ 𝒟] [NonUnitalNormedRing 𝒟'] [NormedSpace ℂ 𝒟']
  (D : CoeffData 𝒞 N 𝒟) (D' : CoeffData 𝒞' N 𝒟') {V V' : Type*} [NormedAddCommGroup V]
  [NormedSpace ℂ V] [NormedAddCommGroup V'] [NormedSpace ℂ V'] (ρ : 𝒞 →L[ℂ] V →L[ℂ] V)
  (ρ' : 𝒞' →L[ℂ] V' →L[ℂ] V') (S : V →L[ℂ] V') (tau : D'.J → D.J)
  (hS : ∀ t b v, D.χ (tau t) b = 0 → S (ρ b v) = 0)

include hS in
theorem sideK_trans (t : D'.J) :
    ∀ k ∈ D.sideK ρ (tau t),
      TensorProduct.map S.toLinearMap (ContinuousLinearMap.id ℂ N).toLinearMap k ∈ D'.sideK ρ' t := by
  intro k hk
  induction hk using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨b, v, n, hb, rfl⟩ := hw
    rw [TensorProduct.map_tmul, ContinuousLinearMap.coe_coe, hS t b v hb, TensorProduct.zero_tmul]
    exact zero_mem _
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx

def sideTrans : D.Side ρ →L[ℂ] D'.Side ρ' :=
  semiMap (D.sideNorm ρ) (D'.sideNorm ρ')
    (TensorProduct.map S.toLinearMap (ContinuousLinearMap.id ℂ N).toLinearMap)
    (‖S‖ * ‖ContinuousLinearMap.id ℂ N‖)
    (fun w => familyNorm_map_le _ _ _ tau (D.sideK_trans D' ρ ρ' S tau hS) (by positivity)
      (projNorm_map_le S (ContinuousLinearMap.id ℂ N)) w)

theorem sideTrans_emb (w : V ⊗[ℂ] N) :
    D.sideTrans D' ρ ρ' S tau hS (semiEmb (D.sideNorm ρ) w) =
      semiEmb (D'.sideNorm ρ')
        (TensorProduct.map S.toLinearMap (ContinuousLinearMap.id ℂ N).toLinearMap w) :=
  semiMap_emb _ _ _ _ _ _

@[simp] theorem sideTrans_tm (v : V) (n : N) :
    D.sideTrans D' ρ ρ' S tau hS (D.sideTm ρ v n) = D'.sideTm ρ' (S v) n :=
  semiMap_emb _ _ _ _ _ _

theorem sideNorm_of_bot (hbot : ∀ t, D'.sideK ρ' t = ⊥) (w : V' ⊗[ℂ] N) :
    D'.sideNorm ρ' w = projNorm w := by
  refine le_antisymm (D'.sideNorm_le ρ' w) ?_
  obtain ⟨t⟩ := D'.nonempty
  calc projNorm w = fiberNorm (D'.sideK ρ' t) w := by rw [hbot, fiberNorm_bot]
    _ ≤ familyNorm (D'.sideK ρ') w := fiberNorm_le_familyNorm _ t w

theorem sideTrans_surjective [CompleteSpace V] [CompleteSpace V'] (hsurj : Function.Surjective S)
    (hbot : ∀ t, D'.sideK ρ' t = ⊥) : Function.Surjective (D.sideTrans D' ρ ρ' S tau hS) := by
  obtain ⟨K, hK, hpre⟩ := S.exists_preimage_norm_le hsurj
  have happrox : ∀ y : D'.Side ρ', ∃ ξ : D.Side ρ, ‖ξ‖ ≤ 2 * K * ‖y‖ ∧
      ‖y - D.sideTrans D' ρ ρ' S tau hS ξ‖ ≤ 1 / 2 * ‖y‖ := by
    intro y
    rcases eq_or_ne y 0 with rfl | hy
    · exact ⟨0, by simp, by simp⟩
    have hy' : 0 < ‖y‖ := norm_pos_iff.mpr hy
    obtain ⟨w', hw'⟩ := (denseRange_semiEmb (D'.sideNorm ρ')).exists_dist_lt y
      (show 0 < ‖y‖ / 4 by positivity)
    obtain ⟨w, hw, hwn⟩ := exists_lift S K hK.le (fun a => hpre a) w'
      (show 0 < ‖y‖ / 4 by positivity)
    refine ⟨semiEmb (D.sideNorm ρ) w, ?_, ?_⟩
    · have h1 : projNorm w' ≤ ‖y‖ + ‖y‖ / 4 := by
        rw [← D'.sideNorm_of_bot ρ' hbot w', ← norm_semiEmb]
        calc ‖semiEmb (D'.sideNorm ρ') w'‖ = ‖y - (y - semiEmb (D'.sideNorm ρ') w')‖ := by
              rw [sub_sub_cancel]
          _ ≤ ‖y‖ + ‖y - semiEmb (D'.sideNorm ρ') w'‖ := norm_sub_le _ _
          _ ≤ ‖y‖ + ‖y‖ / 4 := by rw [← dist_eq_norm]; linarith
      calc ‖semiEmb (D.sideNorm ρ) w‖ = D.sideNorm ρ w := norm_semiEmb _ _
        _ ≤ projNorm w := D.sideNorm_le ρ w
        _ ≤ K * (projNorm w' + ‖y‖ / 4) := hwn
        _ ≤ K * (‖y‖ + ‖y‖ / 4 + ‖y‖ / 4) := by gcongr
        _ ≤ 2 * K * ‖y‖ := by nlinarith
    · rw [D.sideTrans_emb, hw, ← dist_eq_norm]
      linarith
  have hK2 : (0 : ℝ) < 2 * K := by positivity
  have hc : ((2 * K : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hK2.ne'
  intro y
  obtain ⟨ξ, hξ, -⟩ := exists_preimage_of_approx (((2 * K : ℝ) : ℂ) • D.sideTrans D' ρ ρ' S tau hS)
    (fun y => by
      obtain ⟨ξ, h1, h2⟩ := happrox y
      refine ⟨((2 * K : ℝ) : ℂ)⁻¹ • ξ, ?_, ?_⟩
      · rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hK2]
        calc (2 * K)⁻¹ * ‖ξ‖ ≤ (2 * K)⁻¹ * (2 * K * ‖y‖) := by gcongr
          _ = ‖y‖ := by field_simp
      · rw [_root_.smul_apply, map_smul, smul_smul, mul_inv_cancel₀ hc, one_smul]
        exact h2) y
  refine ⟨((2 * K : ℝ) : ℂ) • ξ, ?_⟩
  rw [map_smul]
  exact hξ

variable {V₂ V₂' : Type*} [NormedAddCommGroup V₂] [NormedSpace ℂ V₂] [NormedAddCommGroup V₂']
  [NormedSpace ℂ V₂'] (ρ₂ : 𝒞 →L[ℂ] V₂ →L[ℂ] V₂) (ρ₂' : 𝒞' →L[ℂ] V₂' →L[ℂ] V₂')

theorem sideTrans_sideMap (A : commSub ρ ρ) (A' : commSub ρ' ρ') (T : N →L[ℂ] N)
    (h : ∀ v, S (A.1 v) = A'.1 (S v)) :
    (D.sideTrans D' ρ ρ' S tau hS).comp (D.sideMap ρ ρ A T) =
      (D'.sideMap ρ' ρ' A' T).comp (D.sideTrans D' ρ ρ' S tau hS) :=
  D.side_ext ρ _ _ fun v n => by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, sideMap_tm, sideTrans_tm,
      sideTrans_tm, sideMap_tm, h]

theorem sideTrans_sideMap_apply (A : commSub ρ ρ) (A' : commSub ρ' ρ') (T : N →L[ℂ] N)
    (h : ∀ v, S (A.1 v) = A'.1 (S v)) (x : D.Side ρ) :
    D.sideTrans D' ρ ρ' S tau hS (D.sideMap ρ ρ A T x) =
      D'.sideMap ρ' ρ' A' T (D.sideTrans D' ρ ρ' S tau hS x) :=
  congrArg (fun F : D.Side ρ →L[ℂ] D'.Side ρ' => F x) (D.sideTrans_sideMap D' ρ ρ' S tau hS A A' T h)

variable [IsScalarTower ℂ N N] [SMulCommClass ℂ N N]

omit [IsScalarTower ℂ N N] [SMulCommClass ℂ N N] in
theorem sideTrans_sideAct (μ : N →L[ℂ] N →L[ℂ] N) (hρe : ∀ v, ρ D.e v = v)
    (hρe' : ∀ v, ρ' D'.e v = v) (hμ : ∀ m, ‖μ m‖ ≤ ‖m‖) (Φ : 𝒟 →L[ℂ] 𝒟') (Ψ : 𝒞 → 𝒞')
    (hΦ : ∀ φ m, Φ (D.ι φ m) = D'.ι (Ψ φ) m) (hSΨ : ∀ φ v, S (ρ φ v) = ρ' (Ψ φ) (S v)) (d : 𝒟) :
    (D.sideTrans D' ρ ρ' S tau hS).comp (D.sideAct ρ μ hρe hμ d) =
      (D'.sideAct ρ' μ hρe' hμ (Φ d)).comp (D.sideTrans D' ρ ρ' S tau hS) := by
  refine D.induction ?_ ?_ ?_ ?_ ?_ d
  · exact isClosed_eq (continuous_const.clm_comp (D.sideAct ρ μ hρe hμ).continuous)
      (((D'.sideAct ρ' μ hρe' hμ).continuous.comp Φ.continuous).clm_comp continuous_const)
  · simp
  · intro a b ha hb
    simp only [map_add, ContinuousLinearMap.comp_add, ContinuousLinearMap.add_comp, ha, hb]
  · intro c a ha
    simp only [map_smul, ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp, ha]
  · intro φ m
    refine D.side_ext ρ _ _ fun v n => ?_
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, sideAct_tm, sideTrans_tm,
      sideTrans_tm, hΦ, sideAct_tm, hSΨ]

end Trans

end CoeffData

section Scalar

variable {N : Type*} [NonUnitalNormedRing N] [NormedSpace ℂ N] [IsScalarTower ℂ N N]
  [SMulCommClass ℂ N N] {V' : Type*} [NormedAddCommGroup V'] [NormedSpace ℂ V']

theorem scalar_sideK_bot (ρ' : ℂ →L[ℂ] V' →L[ℂ] V') (t : (CoeffData.scalar N).J) :
    (CoeffData.scalar N).sideK ρ' t = ⊥ := by
  refine eq_bot_iff.mpr (Submodule.span_le.mpr ?_)
  rintro _ ⟨b, v, n, hb, rfl⟩
  have hb' : b = 0 := hb
  rw [hb', map_zero, _root_.zero_apply, TensorProduct.zero_tmul]
  exact (Submodule.mem_bot ℂ).mpr rfl

end Scalar

section Ker

variable {N : Type*} [NonUnitalNormedRing N] [NormedSpace ℂ N] [IsScalarTower ℂ N N]
  [SMulCommClass ℂ N N] [CompleteSpace N]
  {V V' : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup V'] [NormedSpace ℂ V'] [CompleteSpace V']
  (ρ : C(I, ℂ) →L[ℂ] V →L[ℂ] V) (ρ' : ℂ →L[ℂ] V' →L[ℂ] V') (S : V →L[ℂ] V') (t : I)
  (hS : ∀ (_ : Unit) b v, (CoeffData.path N).χ t b = 0 → S (ρ b v) = 0)
  (μ : N →L[ℂ] N →L[ℂ] N) (hρe : ∀ v, ρ (CoeffData.path N).e v = v) (hμ : ∀ m, ‖μ m‖ ≤ ‖m‖)
  (happrox : ∀ (n : N) (ε : ℝ), 0 < ε → ∃ u : N, ‖u‖ ≤ 1 ∧ ‖μ u n - n‖ < ε)

omit [CompleteSpace N] [CompleteSpace V] in
include happrox in
theorem sideTm_mem_kerSpan (φ : C(I, ℂ)) (v : V) (n : N) (hφ : φ t = 0) :
    (CoeffData.path N).sideTm ρ (ρ φ v) n ∈ (Submodule.span ℂ {x | ∃ b ∈ {b : C(I, N) | b t = 0},
      ∃ y, (CoeffData.path N).sideAct ρ μ hρe hμ b y = x}).topologicalClosure := by
  rw [← SetLike.mem_coe, ← (Submodule.isClosed_topologicalClosure _).closure_eq]
  refine Metric.mem_closure_iff.mpr fun ε hε => ?_
  obtain ⟨u, -, hu⟩ := happrox n (ε / (‖ρ φ v‖ + 1)) (by positivity)
  refine ⟨(CoeffData.path N).sideAct ρ μ hρe hμ ((CoeffData.path N).ι φ u)
    ((CoeffData.path N).sideTm ρ v n), Submodule.le_topologicalClosure _
      (Submodule.subset_span ⟨(CoeffData.path N).ι φ u, ?_, _, rfl⟩), ?_⟩
  · show (CoeffData.path N).ι φ u t = 0
    rw [CoeffData.path_ι_apply, hφ, zero_smul]
  · rw [CoeffData.sideAct_tm, dist_eq_norm, ← CoeffData.sideTm_sub_right]
    calc ‖(CoeffData.path N).sideTm ρ (ρ φ v) (n - μ u n)‖ ≤ ‖ρ φ v‖ * ‖n - μ u n‖ :=
          (CoeffData.path N).norm_sideTm_le ρ _ _
      _ ≤ ‖ρ φ v‖ * (ε / (‖ρ φ v‖ + 1)) := by
          gcongr
          rw [norm_sub_rev]
          exact hu.le
      _ < ε := by
          rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
          nlinarith [norm_nonneg (ρ φ v)]

omit [CompleteSpace V] in
include happrox in
omit [CompleteSpace N] in
theorem sideTm_mem_kerSpan_of_mem (n : N) (k : V)
    (hk : k ∈ (Submodule.span ℂ {x | ∃ b ∈ {b : C(I, ℂ) | b t = 0}, ∃ y, ρ b y = x}).topologicalClosure) :
    (CoeffData.path N).sideTm ρ k n ∈ (Submodule.span ℂ {x | ∃ b ∈ {b : C(I, N) | b t = 0},
      ∃ y, (CoeffData.path N).sideAct ρ μ hρe hμ b y = x}).topologicalClosure := by
  let F : V →L[ℂ] (CoeffData.path N).Side ρ := ((CoeffData.path N).sideTmL ρ).flip n
  have hle : (Submodule.span ℂ {x | ∃ b ∈ {b : C(I, ℂ) | b t = 0}, ∃ y, ρ b y = x}).topologicalClosure ≤
      (Submodule.span ℂ {x | ∃ b ∈ {b : C(I, N) | b t = 0},
        ∃ y, (CoeffData.path N).sideAct ρ μ hρe hμ b y = x}).topologicalClosure.comap
          F.toLinearMap := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
      ((Submodule.isClosed_topologicalClosure _).preimage F.continuous)
    rintro _ ⟨b, hb, y, rfl⟩
    exact sideTm_mem_kerSpan ρ t μ hρe hμ happrox b y n hb
  exact hle hk

include happrox in
omit [CompleteSpace N] in
theorem sideTrans_ker (hsurj : Function.Surjective S)
    (hker : ∀ k, S k = 0 →
      k ∈ (Submodule.span ℂ {x | ∃ b ∈ {b : C(I, ℂ) | b t = 0}, ∃ y, ρ b y = x}).topologicalClosure)
    (ξ : (CoeffData.path N).Side ρ)
    (hξ : (CoeffData.path N).sideTrans (CoeffData.scalar N) ρ ρ' S (fun _ => t) hS ξ = 0) :
    ξ ∈ (Submodule.span ℂ {x | ∃ b ∈ {b : C(I, N) | b t = 0},
      ∃ y, (CoeffData.path N).sideAct ρ μ hρe hμ b y = x}).topologicalClosure := by
  set T := (CoeffData.path N).sideTrans (CoeffData.scalar N) ρ ρ' S (fun _ => t) hS
  have hex := rTensor_exact N (LinearMap.exact_subtype_ker_map S.toLinearMap) hsurj
  have b3 : ∀ w : V ⊗[ℂ] N,
      TensorProduct.map S.toLinearMap (ContinuousLinearMap.id ℂ N).toLinearMap w = 0 →
      semiEmb ((CoeffData.path N).sideNorm ρ) w ∈ (Submodule.span ℂ {x | ∃ b ∈ {b : C(I, N) | b t = 0},
        ∃ y, (CoeffData.path N).sideAct ρ μ hρe hμ b y = x}).topologicalClosure := by
    intro w hw
    obtain ⟨w₀, rfl⟩ := (hex w).mp hw
    clear hw
    induction w₀ with
    | tmul k n =>
      exact sideTm_mem_kerSpan_of_mem ρ t μ hρe hμ happrox n k.1 (hker k.1 k.2)
    | add a b ha hb =>
      rw [map_add, map_add]
      exact add_mem ha hb
  obtain ⟨K, hK, hpre⟩ := S.exists_preimage_norm_le hsurj
  have hA : 0 < 1 + K * (‖T‖ + 1) := add_pos_of_pos_of_nonneg one_pos (by positivity)
  rw [← SetLike.mem_coe, ← (Submodule.isClosed_topologicalClosure _).closure_eq]
  refine Metric.mem_closure_iff.mpr fun ε hε => ?_
  obtain ⟨δ, hδ, hδε⟩ : ∃ δ : ℝ, 0 < δ ∧ δ * (1 + K * (‖T‖ + 1)) < ε :=
    ⟨ε / (2 * (1 + K * (‖T‖ + 1))), by positivity, by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith⟩
  obtain ⟨w, hw⟩ := (denseRange_semiEmb ((CoeffData.path N).sideNorm ρ)).exists_dist_lt ξ hδ
  have h1 : ‖T (semiEmb ((CoeffData.path N).sideNorm ρ) w)‖ ≤ ‖T‖ * δ := by
    have he : T (semiEmb ((CoeffData.path N).sideNorm ρ) w) =
        T (semiEmb ((CoeffData.path N).sideNorm ρ) w - ξ) := by
      rw [map_sub, hξ, sub_zero]
    rw [he]
    calc ‖T (semiEmb ((CoeffData.path N).sideNorm ρ) w - ξ)‖
          ≤ ‖T‖ * ‖semiEmb ((CoeffData.path N).sideNorm ρ) w - ξ‖ := T.le_opNorm _
      _ ≤ ‖T‖ * δ := by
          gcongr
          rw [← dist_eq_norm, dist_comm]
          exact hw.le
  have h2 : projNorm (TensorProduct.map S.toLinearMap (ContinuousLinearMap.id ℂ N).toLinearMap w) ≤
      ‖T‖ * δ := by
    rw [← (CoeffData.scalar N).sideNorm_of_bot ρ' (scalar_sideK_bot ρ'),
      ← norm_semiEmb, ← (CoeffData.path N).sideTrans_emb]
    exact h1
  obtain ⟨v, hv, hvn⟩ := exists_lift S K hK.le (fun a => hpre a)
    (TensorProduct.map S.toLinearMap (ContinuousLinearMap.id ℂ N).toLinearMap w) hδ
  refine ⟨semiEmb ((CoeffData.path N).sideNorm ρ) (w - v), b3 (w - v) (by rw [map_sub, hv, sub_self]),
    ?_⟩
  calc dist ξ (semiEmb ((CoeffData.path N).sideNorm ρ) (w - v))
        ≤ dist ξ (semiEmb ((CoeffData.path N).sideNorm ρ) w) +
          dist (semiEmb ((CoeffData.path N).sideNorm ρ) w)
            (semiEmb ((CoeffData.path N).sideNorm ρ) (w - v)) := dist_triangle _ _ _
    _ ≤ δ + K * (‖T‖ * δ + δ) := by
        refine add_le_add hw.le ?_
        rw [dist_eq_norm, ← map_sub, sub_sub_cancel, norm_semiEmb]
        exact ((CoeffData.path N).sideNorm_le ρ v).trans (hvn.trans (by gcongr))
    _ = δ * (1 + K * (‖T‖ + 1)) := by ring
    _ < ε := hδε

end Ker

end Bost.Lafforgue
