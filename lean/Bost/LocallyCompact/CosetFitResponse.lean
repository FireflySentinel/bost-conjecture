module

public import Bost.LocallyCompact.CosetHigherFit

@[expose] public section

noncomputable section
open Set
open scoped Classical

namespace Bost.LocallyCompact

theorem abs_probabilityMean_le {J : Type*} [Fintype J] (q u : J → ℝ) (hq : ∀ i, 0 ≤ q i)
    (hqs : ∑ i, q i = 1) {U : ℝ} (hu : ∀ i, |u i| ≤ U) :
    |∑ i, q i*u i| ≤ U := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ = ∑ i, q i*|u i| := by simp only [abs_mul,abs_of_nonneg (hq _)]
    _ ≤ ∑ i, q i*U := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hu i) (hq i)
    _ = U := by rw [← Finset.sum_mul,hqs,one_mul]

theorem abs_covarianceForm_le {J : Type*} [Fintype J] (q u v : J → ℝ) (hq : ∀ i, 0 ≤ q i)
    (hqs : ∑ i, q i = 1) {U V : ℝ} (hU : 0 ≤ U) (hu : ∀ i, |u i| ≤ U) (hv : ∀ i, |v i| ≤ V) :
    |covarianceForm q u v| ≤ 2*U*V := by
  have hm := abs_probabilityMean_le q (fun i => u i*v i) hq hqs
    (fun i => by rw [abs_mul]; exact mul_le_mul (hu i) (hv i) (abs_nonneg _) hU)
  have hn := mul_le_mul (abs_probabilityMean_le q u hq hqs hu) (abs_probabilityMean_le q v hq hqs hv)
    (abs_nonneg _) hU
  change |(∑ i, q i*u i*v i)-(∑ i, q i*u i)*(∑ i, q i*v i)| ≤ _
  simp_rw [mul_assoc (q _)]
  apply (abs_sub _ _).trans
  rw [abs_mul]
  linarith only [hm,hn]

variable {I J : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

omit [Nonempty J] in
theorem forcedFitResponse {Λ R : ℝ} (hΛ : 0 < Λ) (hR : 0 ≤ R)
    (T : (J → ℝ) →ₗ[ℝ] (I → ℝ)) (hT : ∀ (v : J → ℝ) i, |T v i| ≤ ∑ j, |v j|)
    (w : I → ℝ) (q v f : J → ℝ) (hq : ∀ i, 0 < q i) (hqs : ∑ i, q i = 1)
    (hv : ∑ i, v i = 0) (hf : ∀ i, |f i| ≤ R) (c : ℝ)
    (he : ∀ i, Λ*covarianceForm (softWeights Λ w) (signedCoordinate (T v))
          (signedCoordinate (T (Pi.single i 1)))+(v i/q i)/Λ = c+f i) :
    (∑ i, |v i|) ≤ Λ*R ∧ ∀ i, |v i/q i| ≤ 2*Λ*(1+2*Λ^2)*R := by
  let θ := softWeights Λ w
  let P : (I → ℝ) →ₗ[ℝ] (I × Bool → ℝ) :=
    { toFun := signedCoordinate
      map_add' x y := by ext ⟨i,b⟩; cases b <;> simp [signedCoordinate,add_comm]
      map_smul' a x := by ext ⟨i,b⟩; cases b <;> simp [signedCoordinate] }
  let C := covarianceForm θ (P (T v)) ∘ₗ P ∘ₗ T
  have hCv : C v = covarianceForm θ (P (T v)) (P (T v)) := rfl
  have hC (i : J) : Λ*C (Pi.single i 1)+(v i/q i)/Λ = c+f i := he i
  have hsingle : (∑ i : J, v i • Pi.single i 1) = v := by
    classical
    ext i
    simp [Pi.single_apply,mul_ite]
  have hsum : (∑ i, v i*C (Pi.single i 1)) = C v := by
    simp_rw [← smul_eq_mul,← map_smul C,← map_sum C,hsingle]
  have hey := Finset.sum_congr (s₁ := (Finset.univ : Finset J)) rfl (fun i _ => congrArg (v i*·) (hC i))
  have hlin (i : J) : v i*(Λ*C (Pi.single i 1)+(v i/q i)/Λ) =
    Λ*(v i*C (Pi.single i 1))+((v i)^2/q i)/Λ := by ring
  simp only [hlin,mul_add,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_div,hsum] at hey
  have hE : Λ*C v + (∑ i, (v i)^2/q i)/Λ = ∑ i, v i*f i := by
    simpa only [mul_comm _ c,← Finset.mul_sum,hv,mul_zero,zero_add] using hey
  have hpos : 0 ≤ Λ*C v := by
    rw [hCv]
    exact mul_nonneg hΛ.le (covarianceForm_nonneg θ (softWeights_nonneg Λ w) (softWeights_sum Λ w) _)
  have hv₁ := norm_one_le_of_entropic_response hΛ hR q v f hq hqs hpos hf hE
  refine ⟨hv₁,fun i => ?_⟩
  have hscore (j : J) : |Λ*C (Pi.single j 1)| ≤ 2*Λ^2*R := by
    have hu (a : I × Bool) : |P (T v) a| ≤ Λ*R := by
      rcases a with ⟨r,s⟩
      cases s <;> simpa [P,signedCoordinate] using (hT v r).trans hv₁
    have hg (a : I × Bool) : |P (T (Pi.single j 1)) a| ≤ 1 := by
      classical
      have hg' (i : I) : |T (Pi.single j 1) i| ≤ 1 :=
        (hT _ _).trans_eq (by simp [Pi.single_apply,apply_ite abs])
      rcases a with ⟨r,s⟩
      cases s <;> simpa [P,signedCoordinate] using hg' r
    exact (show |Λ*C (Pi.single j 1)| ≤ Λ*(2*(Λ*R)*1) from by
      rw [abs_mul,abs_of_pos hΛ]
      exact mul_le_mul_of_nonneg_left (abs_covarianceForm_le θ _ _ (softWeights_nonneg _ _) (softWeights_sum _ _)
        (mul_nonneg hΛ.le hR) hu hg) hΛ.le).trans_eq (by ring)
  exact (relative_le_of_entropic_response hΛ q v f _ hq hqs hv hf hscore c hC i).trans_eq (by ring)

theorem entropy_fit_relative_of_hasDerivAt {Λ K : ℝ} (hΛ : 0 < Λ) (hK : 0 ≤ K)
    (T : (J → ℝ) →ₗ[ℝ] (I → ℝ)) (hT : ∀ (v : J → ℝ) i, |T v i| ≤ ∑ j, |v j|)
    {p : ℝ → (I → ℝ)} {q : ℝ → (J → ℝ)} {x : ℝ} {dp : I → ℝ} {dq : J → ℝ}
    (hp : HasDerivAt p dp x) (hq : HasDerivAt q dq x)
    (hprob : ∀ t, q t ∈ probabilityWeights J)
    (hmin : ∀ t, IsMinOn (entropicObjective Λ T (p t)) (probabilityWeights J) (q t))
    (hdir : ∀ i, |dp i| ≤ K) :
    ∀ i, |dq i/q x i| ≤ 4*Λ^2*(1+2*Λ^2)*K := by
  classical
  let θ := softWeights Λ (T (q x)-p x)
  let g (i : J) : J → ℝ := Pi.single i (1:ℝ)
  let F (i : J) := Λ*covarianceForm θ (signedCoordinate dp) (signedCoordinate (T (g i)))
  let S (i : J) := Λ*covarianceForm θ (signedCoordinate (T dq)) (signedCoordinate (T (g i)))+(dq i/q x i)/Λ
  let L : (J → ℝ) →L[ℝ] (I → ℝ) := ⟨T,T.continuous_of_finiteDimensional⟩
  let e : J := Classical.arbitrary J
  have hi (i : J) : HasDerivAt (fun t => q t i) (dq i) x :=
    (ContinuousLinearMap.proj i : (J → ℝ) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt x hq
  have hz : ∑ i, dq i = 0 :=
    (((funext fun t => (hprob t).2) ▸ HasDerivAt.fun_sum (u := (Finset.univ : Finset J))
      (fun i _ => hi i) : HasDerivAt (fun _ : ℝ => (1:ℝ)) _ x)).unique (hasDerivAt_const x 1)
  have hpos := entropy_fit_pos hΛ T (p x) (q x) (hprob x) (hmin x)
  have hchart : HasDerivAt (fun t => T (q t)-p t) (T dq-dp) x :=
    (L.hasFDerivAt.comp_hasDerivAt x hq).sub hp
  have hd (i : J) : HasDerivAt (fun t => softMaximumGradient Λ (T (q t)-p t) (T (g i)) + Real.log (q t i)/Λ) (S i-F i) x := by
    have H := (hasDerivAt_softMaximumGradient_comp Λ (T (g i)) hchart).add (((hi i).log (hpos i).ne').div_const Λ)
    have he : signedCoordinate (T dq-dp) = signedCoordinate (T dq)-signedCoordinate dp := by
      ext ⟨j,s⟩; cases s <;> simp [signedCoordinate] ; ring
    rw [he,map_sub,LinearMap.sub_apply,mul_sub] at H
    convert H using 1 ; unfold S F θ ; ring
  have hzero (i : J) (t : ℝ) :
      softMaximumGradient Λ (T (q t)-p t) (T (g i)) + Real.log (q t i)/Λ =
        softMaximumGradient Λ (T (q t)-p t) (T (g e)) + Real.log (q t e)/Λ := by
    have h := sub_eq_zero.mp (congrFun (congrArg Prod.fst
      (scoreFitEquations_eq_zero_of_min hΛ T (p t) (q t) (hprob t) (hmin t) e)) i)
    simpa [scoreFitGradient_apply,Pi.single_apply,mul_ite,g] using h
  have hresponse (i : J) : S i = (S e-F e)+F i := by
    have hh := hd i
    rw [funext (hzero i)] at hh
    have h := hh.unique (hd e)
    linarith only [h]
  have hF (i : J) : |F i| ≤ 2*Λ*K := by
    have h₁ (j : I × Bool) : |signedCoordinate dp j| ≤ K := by
      rcases j with ⟨j,s⟩; cases s <;> simpa [signedCoordinate] using hdir j
    have h₂ (j : I × Bool) : |signedCoordinate (T (g i)) j| ≤ 1 := by
      have h (j : I) : |T (g i) j| ≤ 1 := (hT _ _).trans_eq (by simp [g,Pi.single_apply,apply_ite abs])
      rcases j with ⟨j,s⟩; cases s <;> simpa [signedCoordinate] using h j
    dsimp only [F]
    rw [abs_mul,abs_of_pos hΛ]
    exact (mul_le_mul_of_nonneg_left (abs_covarianceForm_le θ _ _ (softWeights_nonneg _ _) (softWeights_sum _ _)
      hK h₁ h₂) hΛ.le).trans_eq (by ring)
  intro i
  exact ((forcedFitResponse hΛ (by positivity) T hT (T (q x)-p x) (q x) dq F hpos (hprob x).2 hz hF
    (S e-F e) hresponse).2 i).trans_eq (by ring)

end Bost.LocallyCompact
