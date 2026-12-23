module

public import Bost.LocallyCompact.CosetFitResponse
public import Bost.LocallyCompact.SoftMaximumJets

@[expose] public section

noncomputable section
open Set Function
open scoped Classical ContDiff

namespace Bost.LocallyCompact

variable {I J : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

omit [Nonempty J] in
private theorem norm_one_single (i : J) : (∑ j, |(Pi.single i (1:ℝ) : J → ℝ) j|) = 1 := by
  simp [Pi.single_apply,apply_ite abs]

private theorem fderiv_softMaximumGradient_apply (Λ : ℝ) (w a u : I → ℝ) :
    fderiv ℝ (fun z => softMaximumGradient Λ z a) w u =
      Λ*covarianceForm (softWeights Λ w) (signedCoordinate u) (signedCoordinate a) := by
  have ht : HasDerivAt (fun t : ℝ => w+t • u) u 0 := by
    simpa using (((hasDerivAt_id (0:ℝ)).smul_const u).const_add w)
  have hg := ((contDiff_softMaximumGradient Λ a).differentiable (by simp)) w
  have h := hg.hasFDerivAt.comp_hasDerivAt_of_eq 0 ht (by simp)
  exact h.unique (hasDerivAt_softMaximumGradient_line Λ w u a)

omit [Nonempty I] [Nonempty J] in
private theorem iteratedFDeriv_normalized_coord {q : (I → ℝ) → J → ℝ} (hq : ContDiff ℝ ∞ q)
    (x : I → ℝ) (j : J) (k : ℕ) : iteratedFDeriv ℝ k (fun y => q y j/q x j) x =
      (q x j)⁻¹ • (ContinuousLinearMap.proj j : (J → ℝ) →L[ℝ] ℝ).compContinuousMultilinearMap
        (iteratedFDeriv ℝ k q x) := by
  let P : (J → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj j
  have hc : ContDiffAt ℝ k (P ∘ q) x := (P.contDiff.comp (hq.of_le (by simp))).contDiffAt
  have he : (fun y => q y j/q x j) = fun y => (q x j)⁻¹ • (P ∘ q) y := by
    ext y
    exact div_eq_inv_mul _ _
  rw [he,iteratedFDeriv_const_smul_apply' hc,P.iteratedFDeriv_comp_left (hq.contDiffAt.of_le (by simp)) le_rfl]

private theorem norm_iteratedFDeriv_fitScore_le {Λ D : ℝ} (hΛ : 0 < Λ) (hD : 1 ≤ D)
    (T : (J → ℝ) →ₗ[ℝ] (I → ℝ)) (hT : ∀ (v : J → ℝ) i, |T v i| ≤ ∑ j, |v j|)
    (x : I → ℝ) {k : ℕ} (hk : 1 ≤ k)
    (hlower : ∀ j, ‖iteratedFDeriv ℝ k (fun y => entropyMinimizer Λ T y j / entropyMinimizer Λ T x j) x‖ ≤ D^k) :
    ‖iteratedFDeriv ℝ k (fun y => T (entropyMinimizer Λ T y)-y) x‖ ≤ (D+1)^k := by
  let q := entropyMinimizer Λ T
  let L : (J → ℝ) →L[ℝ] (I → ℝ) := ⟨T,T.continuous_of_finiteDimensional⟩
  have hq := contDiff_entropyMinimizer hΛ T
  have hprob := entropyMinimizer_mem Λ T x
  have hpos := entropy_fit_pos hΛ T x (q x) hprob (entropyMinimizer_isMinOn Λ T x)
  have hq' : ‖iteratedFDeriv ℝ k (L ∘ q) x‖ ≤ D^k := by
    rw [L.iteratedFDeriv_comp_left (hq.contDiffAt.of_le (by simp : (k:ℕ∞ω) ≤ ∞)) le_rfl]
    refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v => ?_
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    change |T (iteratedFDeriv ℝ k q x v) i| ≤ _
    refine (hT _ _).trans ?_
    have hv (j : J) : |iteratedFDeriv ℝ k q x v j| ≤ (q x j)*(D^k*∏ i, ‖v i‖) := by
      have h := ContinuousMultilinearMap.le_of_opNorm_le (hlower j) v
      rw [iteratedFDeriv_normalized_coord hq] at h
      change |(q x j)⁻¹*iteratedFDeriv ℝ k q x v j| ≤ _ at h
      rw [abs_mul,abs_of_nonneg (inv_nonneg.mpr (hpos j).le),← div_eq_inv_mul] at h
      exact (div_le_iff₀ (hpos j)).mp h |>.trans_eq (mul_comm _ _)
    exact (Finset.sum_le_sum fun j _ => hv j).trans_eq (by rw [← Finset.sum_mul,hprob.2,one_mul])
  have hident : ‖iteratedFDeriv ℝ k (id : (I → ℝ) → (I → ℝ)) x‖ ≤ if k = 1 then 1 else 0 := by
    split_ifs with he
    · subst k
      refine ContinuousMultilinearMap.opNorm_le_bound (by norm_num) fun v => ?_
      rw [iteratedFDeriv_one_apply,fderiv_id,ContinuousLinearMap.id_apply,Fin.prod_univ_one,one_mul]
    · exact le_of_eq (congrArg norm (iteratedFDeriv_linear_eq_zero (ContinuousLinearMap.id ℝ (I → ℝ)) (by omega) x) |>.trans (norm_zero))
  have hs := iteratedFDeriv_sub_apply
    ((L.contDiff.comp (hq.of_le (by simp : (k:ℕ∞ω) ≤ ∞))).contDiffAt) (contDiff_id.contDiffAt (x := x))
  change ‖iteratedFDeriv ℝ k (L ∘ q - id) x‖ ≤ _
  rw [hs]
  refine (norm_sub_le _ _).trans ((add_le_add hq' hident).trans ?_)
  by_cases he : k = 1
  · simp [he]
  · simp only [he,ite_false,add_zero]
    exact pow_le_pow_left₀ (by linarith) (by linarith) _

theorem entropyMinimizer_relative_jet_step {m : ℕ} (hm : 2 ≤ m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {I J : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
      {Λ D : ℝ}, 1 ≤ Λ → 1 ≤ D →
      ∀ (T : (J → ℝ) →ₗ[ℝ] (I → ℝ)), (∀ (v : J → ℝ) i, |T v i| ≤ ∑ j, |v j|) →
      ∀ (x : I → ℝ), (∀ k, 1 ≤ k → k < m → ∀ j,
        ‖iteratedFDeriv ℝ k (fun y => entropyMinimizer Λ T y j/entropyMinimizer Λ T x j) x‖ ≤ D^k) →
      ∀ i, ‖iteratedFDeriv ℝ m (fun y => entropyMinimizer Λ T y i/entropyMinimizer Λ T x i) x‖ ≤
        C*(1+Λ)^(m+3)*(D+1)^m := by
  choose A hA hA' using exists_softMaximumGradient_iteratedFDeriv_bound
  let Cg := ∑ k ∈ Finset.range (m+1), A k
  let Cl := ∑ k ∈ Finset.range (m+1), ‖iteratedFDeriv ℝ k Real.log 1‖
  let Cp : ℝ := Fintype.card (OrderedFinpartition m)
  have hCg : 0 ≤ Cg := Finset.sum_nonneg fun k _ => hA k
  have hCl : 0 ≤ Cl := by unfold Cl; positivity
  have hCp : 0 ≤ Cp := by unfold Cp; positivity
  refine ⟨6*Cp*(Cg+Cl),by positivity,fun {I J} _ _ _ _ {Λ D} hΛ hD T hT x hlower i => ?_⟩
  let q := entropyMinimizer Λ T
  let w := fun y => T (q y)-y
  let r := fun (j : J) y => q y j/q x j
  let a := fun (j : J) => T (Pi.single j 1)
  let g := fun (j : J) z => softMaximumGradient Λ z (a j)
  let F := fun (j : J) y => g j (w y)+Real.log (r j y)/Λ
  let e : J := Classical.arbitrary J
  have hΛ' : 0 < Λ := zero_lt_one.trans_le hΛ
  have hq := contDiff_entropyMinimizer hΛ' T
  have hqm (y : I → ℝ) := entropyMinimizer_mem Λ T y
  have hqmin (y : I → ℝ) := entropyMinimizer_isMinOn Λ T y
  have hpos (y : I → ℝ) := entropy_fit_pos hΛ' T y (q y) (hqm y) (hqmin y)
  have hrx (j : J) : r j x = 1 := div_self (hpos x j).ne'
  have hlog (j : J) : ContDiffAt ℝ ∞ Real.log (r j x) := Real.contDiffAt_log.mpr (by rw [hrx]; norm_num)
  let L : (J → ℝ) →L[ℝ] (I → ℝ) := ⟨T,T.continuous_of_finiteDimensional⟩
  have hw : ContDiff ℝ ∞ w := (L.contDiff.comp hq).sub contDiff_id
  have hG (j : J) : ContDiff ℝ ∞ (g j) := contDiff_softMaximumGradient ..
  have hR (j : J) : ContDiff ℝ ∞ (r j) := ((contDiff_pi.mp hq) j).div_const _
  have hFw (j : J) : ContDiffAt ℝ ∞ (F j) x :=
    ((hG j).comp hw).contDiffAt.add (((hlog j).comp x (hR j).contDiffAt).div_const Λ)
  have hconst (j : J) : F j - F e = fun _ => F j x - F e x := by
    funext y
    have hstat (z : I → ℝ) := scoreFitEquations_eq_zero_of_min hΛ' T z (q z) (hqm z) (hqmin z) e
    have hscore (z : I → ℝ) := sub_eq_zero.mp (congrFun (congrArg Prod.fst (hstat z)) j)
    have hsingle (z : I → ℝ) (k : J) : (∑ p, Real.log (q z p) * (Pi.single k 1 : J → ℝ) p) =
        Real.log (q z k) := by simp [Pi.single_apply,mul_ite]
    simp only [scoreFitGradient_apply,hsingle] at hscore
    change g j (w y) + Real.log (r j y)/Λ - (g e (w y) + Real.log (r e y)/Λ) =
      g j (w x) + Real.log (r j x)/Λ - (g e (w x) + Real.log (r e x)/Λ)
    simp only [hrx,Real.log_one,zero_div,add_zero,r,Real.log_div (hpos y _).ne' (hpos x _).ne',sub_div]
    have hx : g j (w x) + Real.log (q x j)/Λ = g e (w x) + Real.log (q x e)/Λ := hscore x
    have hy : g j (w y) + Real.log (q y j)/Λ = g e (w y) + Real.log (q y e)/Λ := hscore y
    linarith only [hx,hy]
  have hEq (j : J) : iteratedFDeriv ℝ m (F j) x = iteratedFDeriv ℝ m (F e) x := by
    have hh := iteratedFDeriv_sub_apply ((hFw j).of_le (by simp : (m:ℕ∞ω) ≤ ∞)) ((hFw e).of_le (by simp))
    rw [hconst,iteratedFDeriv_const_of_ne (by omega : m ≠ 0)] at hh
    exact sub_eq_zero.mp hh.symm
  have hgBound (j : J) (k : ℕ) (hk : k ≤ m) :
      ‖iteratedFDeriv ℝ k (g j) (w x)‖ ≤ Cg*(1+Λ)^m := by
    have ha : ‖a j‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => (hT _ _).trans_eq (norm_one_single j)
    have hAk : A k ≤ Cg := Finset.single_le_sum (fun s _ => hA s) (Finset.mem_range.mpr (by omega))
    refine (hA' k Λ (w x) (a j)).trans ?_
    rw [abs_of_pos hΛ']
    have hΛm := (pow_le_pow_left₀ hΛ'.le (by linarith : Λ ≤ 1+Λ) k).trans
      (pow_le_pow_right₀ (by linarith : 1 ≤ 1+Λ) hk)
    simpa only [mul_one] using mul_le_mul (mul_le_mul hAk ha (norm_nonneg _) hCg) hΛm (by positivity) (by positivity : 0 ≤ Cg*1)
  have hGRem (j : J) := norm_iteratedFDeriv_comp_remainder_le (by omega : 1 ≤ m)
    ((hG j).contDiffAt (x := w x)) hw.contDiffAt (Cg := Cg*(1+Λ)^m) (D := D+1) (by positivity) (by linarith)
    (fun k _ hk => hgBound j k hk) (fun k hk hk' => norm_iteratedFDeriv_fitScore_le hΛ' hD T hT x hk (hlower k hk hk'))
  have hLRem (j : J) := norm_iteratedFDeriv_comp_remainder_le (by omega : 1 ≤ m) (hlog j) (hR j).contDiffAt
    (Cg := Cl) (D := D+1) hCl (by linarith)
    (fun k _ hk => by
      rw [hrx]
      exact Finset.single_le_sum (f := fun k => ‖iteratedFDeriv ℝ k Real.log 1‖)
        (fun _ _ => norm_nonneg _) (Finset.mem_range.mpr (by omega)))
    (fun k hk hk' => (hlower k hk hk' j).trans (pow_le_pow_left₀ (by linarith) (by linarith) _))
  have hcoord (j : J) : iteratedFDeriv ℝ m (r j) x =
      (q x j)⁻¹ • (ContinuousLinearMap.proj j : (J → ℝ) →L[ℝ] ℝ).compContinuousMultilinearMap
        (iteratedFDeriv ℝ m q x) := iteratedFDeriv_normalized_coord hq x j m
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v => ?_
  let V := iteratedFDeriv ℝ m q x v
  let B := (Cg+Cl)*(1+Λ)^m
  let M := (∏ k, ‖v k‖)
  let Grem (j : J) := iteratedFDeriv ℝ m (g j ∘ w) x -
    (fderiv ℝ (g j) (w x)).compContinuousMultilinearMap (iteratedFDeriv ℝ m w x)
  let Lrem (j : J) := iteratedFDeriv ℝ m (Real.log ∘ r j) x -
    (fderiv ℝ Real.log (r j x)).compContinuousMultilinearMap (iteratedFDeriv ℝ m (r j) x)
  let force (j : J) := -(Grem j v+Lrem j v/Λ)
  have hforce (j : J) : |force j| ≤ Cp*B*(D+1)^m*M := by
    have hg'' : |Grem j v| ≤ Cp*(Cg*(1+Λ)^m)*(D+1)^m*M := ContinuousMultilinearMap.le_of_opNorm_le (hGRem j) v
    have hl'' : |Lrem j v| ≤ Cp*Cl*(D+1)^m*M := ContinuousMultilinearMap.le_of_opNorm_le (hLRem j) v
    have hld : |Lrem j v/Λ| ≤ Cp*Cl*(D+1)^m*M := by
      rw [abs_div,abs_of_pos hΛ']
      exact (div_le_self (abs_nonneg _) hΛ).trans hl''
    rw [show |force j| = |Grem j v+Lrem j v/Λ| from abs_neg _]
    refine (abs_add_le _ _).trans ((add_le_add hg'' hld).trans ?_)
    have hh : Cl ≤ Cl*(1+Λ)^m := le_mul_of_one_le_right hCl (one_le_pow₀ (by linarith))
    change _ ≤ Cp*((Cg+Cl)*(1+Λ)^m)*(D+1)^m*M
    rw [add_mul, mul_add Cp, add_mul, add_mul]
    gcongr
  have hV : ∑ j, V j = 0 := by
    let A : (J → ℝ) →L[ℝ] ℝ := ∑ j, ContinuousLinearMap.proj j
    have ht : A ∘ q = fun _ => (1:ℝ) := funext fun y => by simpa [A,Function.comp_def] using (hqm y).2
    have hI := A.iteratedFDeriv_comp_left ((hq.contDiffAt (x := x)).of_le (by simp : (m:ℕ∞ω) ≤ ∞)) le_rfl
    rw [ht,iteratedFDeriv_const_of_ne (by omega : m ≠ 0)] at hI
    simpa [A,V] using (congrArg (fun M : ContinuousMultilinearMap ℝ (fun _ : Fin m => I → ℝ) ℝ => M v) hI).symm
  have hW' : iteratedFDeriv ℝ m w x v = T V := by
    change iteratedFDeriv ℝ m (L ∘ q-id) x v = _
    have hid : iteratedFDeriv ℝ m (id : (I → ℝ) → I → ℝ) x = 0 :=
      iteratedFDeriv_linear_eq_zero (ContinuousLinearMap.id ℝ (I → ℝ)) hm x
    rw [iteratedFDeriv_sub_apply ((L.contDiff.comp (hq.of_le (by simp : (m:ℕ∞ω) ≤ ∞))).contDiffAt) contDiff_id.contDiffAt,
      hid,sub_zero,
      L.iteratedFDeriv_comp_left (hq.contDiffAt.of_le (by simp)) le_rfl]
    rfl
  have heq (j : J) : iteratedFDeriv ℝ m (F j) x v =
      Λ*covarianceForm (softWeights Λ (w x)) (signedCoordinate (T V)) (signedCoordinate (a j))+(V j/q x j)/Λ-force j := by
    have H : iteratedFDeriv ℝ m (F j) x = iteratedFDeriv ℝ m (g j ∘ w) x +
        Λ⁻¹ • iteratedFDeriv ℝ m (Real.log ∘ r j) x := by
      have hl : ContDiffAt ℝ m (Real.log ∘ r j) x := ((hlog j).comp x (hR j).contDiffAt).of_le (by simp)
      have hg : ContDiffAt ℝ m (g j ∘ w) x := (((hG j).comp hw).of_le (by simp)).contDiffAt
      have hL : ContDiffAt ℝ m (fun y => Λ⁻¹ • (Real.log ∘ r j) y) x := contDiff_const.contDiffAt.mul hl
      have he : F j = (g j ∘ w) + (fun y => Λ⁻¹ • (Real.log ∘ r j) y) := by ext y; unfold F; exact congrArg (_+·) (div_eq_inv_mul _ _)
      rw [he,iteratedFDeriv_add_apply hg hL,iteratedFDeriv_const_smul_apply' hl]
    rw [H]
    simp only [force,Grem,Lrem,add_apply,sub_apply,
      smul_apply,ContinuousLinearMap.compContinuousMultilinearMap_coe,Function.comp_apply,
      hW',g,fderiv_softMaximumGradient_apply,hrx,(Real.hasDerivAt_log (by norm_num : (1:ℝ) ≠ 0)).hasFDerivAt.fderiv,hcoord,
      ContinuousLinearMap.toSpanSingleton_apply,inv_one,smul_eq_mul,mul_one,ContinuousLinearMap.proj_apply,V,div_eq_mul_inv]
    ring
  have hres (j : J) : Λ*covarianceForm (softWeights Λ (w x)) (signedCoordinate (T V)) (signedCoordinate (a j)) +
      (V j/q x j)/Λ = iteratedFDeriv ℝ m (F e) x v+force j := by
    linarith only [heq j, congrArg (fun Q : ContinuousMultilinearMap ℝ (fun _ : Fin m => I → ℝ) ℝ => Q v) (hEq j)]
  rw [hcoord]
  change |(q x i)⁻¹*V i| ≤ _
  rw [← div_eq_inv_mul]
  refine ((forcedFitResponse hΛ' (by positivity) T hT (w x) (q x) V force (hpos x) (hqm x).2 hV hforce
    (iteratedFDeriv ℝ m (F e) x v) hres).2 i).trans ?_
  have haux : 2*Λ*(1+2*Λ^2) ≤ 6*(1+Λ)^3 := by
    nlinarith [sq_nonneg Λ,pow_nonneg hΛ'.le 3]
  change 2*Λ*(1+2*Λ^2)*(Cp*((Cg+Cl)*(1+Λ)^m)*(D+1)^m*M) ≤
    (6*Cp*(Cg+Cl))*(1+Λ)^(m+3)*(D+1)^m*M
  rw [pow_add]
  exact (mul_le_mul_of_nonneg_right haux (by positivity)).trans_eq (by ring)

private theorem norm_first_iteratedFDeriv_fit {Λ : ℝ} (hΛ : 1 ≤ Λ)
    (T : (J → ℝ) →ₗ[ℝ] (I → ℝ)) (hT : ∀ (v : J → ℝ) i, |T v i| ≤ ∑ j, |v j|)
    (x : I → ℝ) (i : J) :
    ‖iteratedFDeriv ℝ 1 (fun y => entropyMinimizer Λ T y i/entropyMinimizer Λ T x i) x‖ ≤ 12*(1+Λ)^4 := by
  let q := entropyMinimizer Λ T
  have hΛ' : 0 < Λ := zero_lt_one.trans_le hΛ
  have hq := contDiff_entropyMinimizer hΛ' T
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v => ?_
  let p := fun t : ℝ => x+t • v 0
  have hline : HasDerivAt p (v 0) 0 := by
    simpa only [p,id_eq,one_smul] using ((hasDerivAt_id (0:ℝ)).smul_const (v 0)).const_add x
  have h₀ : p 0 = x := by simp [p]
  have hd := hq.differentiable (by simp) x
  have hF : HasFDerivAt q (fderiv ℝ q x) (p 0) := by rw [h₀]; exact hd.hasFDerivAt
  have hq' : HasDerivAt (q ∘ p) (fderiv ℝ q x (v 0)) 0 := hF.comp_hasDerivAt 0 hline
  have h := entropy_fit_relative_of_hasDerivAt hΛ' (norm_nonneg (v 0)) T hT hline hq'
    (fun t => entropyMinimizer_mem Λ T (p t)) (fun t => entropyMinimizer_isMinOn Λ T (p t))
    (fun j => by simpa only [Real.norm_eq_abs] using norm_le_pi_norm (v 0) j) i
  change |fderiv ℝ q x (v 0) i/q (p 0) i| ≤ _ at h
  rw [h₀] at h
  rw [iteratedFDeriv_normalized_coord hq,Fin.prod_univ_one]
  change |(q x i)⁻¹*(iteratedFDeriv ℝ 1 q x v) i| ≤ 12*(1+Λ)^4*‖v 0‖
  rw [iteratedFDeriv_one_apply,← div_eq_inv_mul]
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  have hg : Λ^2 ≤ (1+Λ)^2 := pow_le_pow_left₀ hΛ'.le (by linarith) _
  have hf : 1+2*Λ^2 ≤ 3*(1+Λ)^2 := by nlinarith [sq_nonneg Λ]
  have he := mul_le_mul hg hf (by positivity : 0 ≤ 1+2*Λ^2) (by positivity : 0 ≤ (1+Λ)^2)
  calc
    _ = 4*(Λ^2*(1+2*Λ^2)) := by ring
    _ ≤ 4*((1+Λ)^2*(3*(1+Λ)^2)) := mul_le_mul_of_nonneg_left he (by norm_num)
    _ = _ := by ring

theorem exists_entropyMinimizer_relative_jet_bound (m : ℕ) :
    ∃ C : ℝ, ∃ d : ℕ, 1 ≤ C ∧ ∀ {I J : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
      {Λ : ℝ}, 1 ≤ Λ →
      ∀ (T : (J → ℝ) →ₗ[ℝ] (I → ℝ)), (∀ (v : J → ℝ) i, |T v i| ≤ ∑ j, |v j|) →
      ∀ (x : I → ℝ) (i : J), ‖iteratedFDeriv ℝ m (fun y => entropyMinimizer Λ T y i/entropyMinimizer Λ T x i) x‖ ≤
        C*(1+Λ)^d := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hz : m = 0
    · subst m
      refine ⟨1,0,le_rfl,fun {I J} _ _ _ _ {Λ} hΛ T _ x i => ?_⟩
      have hq := entropy_fit_pos (zero_lt_one.trans_le hΛ) T x (entropyMinimizer Λ T x)
        (entropyMinimizer_mem Λ T x) (entropyMinimizer_isMinOn Λ T x) i
      rw [norm_iteratedFDeriv_zero,div_self hq.ne',norm_one,pow_zero,mul_one]
    by_cases ho : m = 1
    · subst m
      exact ⟨12,4,by norm_num,fun {I J} _ _ _ _ {Λ} hΛ T hT x i => norm_first_iteratedFDeriv_fit hΛ T hT x i⟩
    have hm : 2 ≤ m := by omega
    obtain ⟨A,hA,hstep⟩ := entropyMinimizer_relative_jet_step hm
    have hprev (j : Fin m) := ih j j.isLt
    choose C e hC hC' using hprev
    let C₀ := 1+∑ j, C j
    let D₀ := ∑ j, e j
    have hC₀ : 1 ≤ C₀ := le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => (hC j).trans' zero_le_one)
    refine ⟨1+A*(C₀+1)^m,m+3+D₀*m,le_add_of_nonneg_right (by positivity),
      fun {I J} _ _ _ _ {Λ} hΛ T hT x i => ?_⟩
    let D := C₀*(1+Λ)^D₀
    have hbase : 1 ≤ 1+Λ := by linarith
    have hD : 1 ≤ D := one_le_mul_of_one_le_of_one_le hC₀ (one_le_pow₀ hbase)
    have hlower : ∀ k, 1 ≤ k → k < m → ∀ j,
        ‖iteratedFDeriv ℝ k (fun y => entropyMinimizer Λ T y j/entropyMinimizer Λ T x j) x‖ ≤ D^k := by
      intro k hk hk' j
      let r : Fin m := ⟨k,hk'⟩
      have hCe : C r ≤ C₀ := (Finset.single_le_sum (f := C) (fun b _ => zero_le_one.trans (hC b))
        (Finset.mem_univ r)).trans (le_add_of_nonneg_left zero_le_one)
      have heD : e r ≤ D₀ := Finset.single_le_sum (f := e) (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
      refine (hC' r hΛ T hT x j).trans ?_
      exact (mul_le_mul hCe (pow_le_pow_right₀ hbase heD) (by positivity) (zero_le_one.trans hC₀)).trans
        (by change D ≤ D^k; exact (pow_one D).symm.le.trans (pow_le_pow_right₀ hD hk))
    refine (hstep hΛ hD T hT x hlower i).trans ?_
    have hD' : D+1 ≤ (C₀+1)*(1+Λ)^D₀ := by
      rw [add_mul,one_mul]
      exact add_le_add_right (one_le_pow₀ hbase) _
    have hDm := pow_le_pow_left₀ (by linarith) hD' m
    refine (mul_le_mul_of_nonneg_left hDm (by positivity : 0 ≤ A*(1+Λ)^(m+3))).trans ?_
    calc
      _ = (A*(C₀+1)^m)*(1+Λ)^(m+3+D₀*m) := by
        rw [mul_pow,← pow_mul,pow_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by positivity)

end Bost.LocallyCompact
