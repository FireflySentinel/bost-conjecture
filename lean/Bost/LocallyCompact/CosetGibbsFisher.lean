module

public import Bost.LocallyCompact.CosetGibbs
public import Mathlib.Analysis.Calculus.Deriv.Pow

@[expose] public section

noncomputable section

namespace Bost.LocallyCompact

variable {J : Type*} [Fintype J]

def normalizeSquares (a : J → ℝ) (j : J) : ℝ := (a j)^2/(∑ i, (a i)^2)

def normalizeSquaresDerivative (a da : J → ℝ) (j : J) : ℝ :=
  let Z := ∑ i, (a i)^2
  let C := ∑ i, a i*da i
  (2*a j/Z)*(da j-(C/Z)*a j)

theorem hasDerivAt_normalizeSquares {a : ℝ → J → ℝ} {da : J → ℝ} {x : ℝ}
    (h : ∀ j, HasDerivAt (fun t => a t j) (da j) x) (hZ : 0 < ∑ j, (a x j)^2) (i : J) :
    HasDerivAt (fun t => normalizeSquares (a t) i) (normalizeSquaresDerivative (a x) da i) x := by
  have hden := HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => (h j).pow 2)
  have hb := ((h i).pow 2).div hden hZ.ne'
  unfold normalizeSquares normalizeSquaresDerivative
  convert hb using 1
  simp only [Nat.reduceSubDiff, pow_one, Nat.cast_ofNat, Pi.pow_apply]
  have ht (j : J) : (2:ℝ)*a x j*da j = 2*(a x j*da j) := by ring
  simp_rw [ht, ← Finset.mul_sum]
  field_simp [hZ.ne']

theorem normalizeSquares_fisher (a da : J → ℝ) (hZ : 0 < ∑ j, (a j)^2) :
    (∑ j, (normalizeSquaresDerivative a da j)^2 / normalizeSquares a j) ≤
      4/(∑ j, (a j)^2) * ∑ j, (da j)^2 := by
  let Z := ∑ j, (a j)^2
  let C := ∑ j, a j*da j
  let r := C/Z
  have ht (j : J) : (normalizeSquaresDerivative a da j)^2 / normalizeSquares a j ≤
      (4/Z) * (da j-r*a j)^2 := by
    by_cases hj : a j = 0
    · simp only [normalizeSquaresDerivative,normalizeSquares,hj,mul_zero,zero_div,zero_mul,
        zero_pow (by decide : 2 ≠ 0)]
      exact mul_nonneg (div_nonneg (by norm_num) hZ.le) (sq_nonneg _)
    · change ((2*a j/Z)*(da j-r*a j))^2/((a j)^2/Z) ≤ _
      apply le_of_eq
      field_simp
      ring
  have hs : (∑ j, (da j-r*a j)^2) = (∑ j, (da j)^2) - C^2/Z := by
    have he (j : J) : (da j-r*a j)^2 = (da j)^2-2*r*(a j*da j)+r^2*(a j)^2 := by ring
    simp_rw [he, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    change (∑ j, (da j)^2)-2*r*C+r^2*Z = _
    dsimp only [r]
    field_simp
    ring
  calc
    _ ≤ ∑ j, (4/Z)*(da j-r*a j)^2 := Finset.sum_le_sum fun j _ => ht j
    _ = (4/Z)*((∑ j, (da j)^2)-C^2/Z) := by rw [← Finset.mul_sum,hs]
    _ ≤ _ := mul_le_mul_of_nonneg_left (sub_le_self _ (div_nonneg (sq_nonneg _) hZ.le))
      (div_nonneg (by norm_num) hZ.le)

def gibbsAmplitude {I : Type*} (Λ c : ℝ) (f E : I → ℝ) : Unit ⊕ I → ℝ
  | .inl _ => 1
  | .inr i => f i * Real.exp (Λ*(E i-c)/2)

theorem normalizeSquares_gibbsAmplitude {I : Type*} [Fintype I]
    (Λ c : ℝ) (f E : I → ℝ) :
    normalizeSquares (gibbsAmplitude Λ c f E) = gibbsProbability Λ c f E := by
  have he (j : Unit ⊕ I) : (gibbsAmplitude Λ c f E j)^2 = gibbsRaw Λ c f E j := by
    cases j with
    | inl _ => simp [gibbsAmplitude,gibbsRaw]
    | inr i =>
      rw [gibbsAmplitude,gibbsRaw,mul_pow,pow_two (Real.exp _),← Real.exp_add]
      congr 2
      ring
  funext j
  simp only [normalizeSquares,gibbsProbability,gibbsNormalizer,he]

def gibbsAmplitudeDerivative {I : Type*} (Λ c : ℝ) (f E df dE : I → ℝ) : Unit ⊕ I → ℝ
  | .inl _ => 0
  | .inr i => df i * Real.exp (Λ*(E i-c)/2) + gibbsAmplitude Λ c f E (.inr i)*(Λ/2*dE i)

theorem hasDerivAt_gibbsAmplitude {I : Type*} (Λ c : ℝ) {E f : ℝ → I → ℝ} {df dE : I → ℝ}
    {x : ℝ} (hf : ∀ i, HasDerivAt (fun t => f t i) (df i) x)
    (hE : ∀ i, HasDerivAt (fun t => E t i) (dE i) x) (j : Unit ⊕ I) :
    HasDerivAt (fun t => gibbsAmplitude Λ c (f t) (E t) j)
      (gibbsAmplitudeDerivative Λ c (f x) (E x) df dE j) x := by
  cases j with
  | inl _ => exact hasDerivAt_const x 1
  | inr i =>
    have h := (hf i).mul (((((hE i).sub_const c).const_mul Λ).div_const 2).exp)
    change HasDerivAt (fun t => f t i * Real.exp (Λ*(E t i-c)/2)) _ x at h
    change HasDerivAt (fun t => f t i * Real.exp (Λ*(E t i-c)/2)) _ x
    convert h using 1
    simp only [gibbsAmplitudeDerivative,gibbsAmplitude]
    ring

theorem gibbsAmplitude_fisher_le {I : Type*} [Fintype I] {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (b c : ℝ) (f E df dE : I → ℝ) (S : Finset I) {B K : ℝ} (hB : 0 ≤ B) (hK : 0 ≤ K)
    (hdf : ∀ i, |df i| ≤ B*K) (hdE : ∀ i, |dE i| ≤ K)
    (hs : ∀ i, df i ≠ 0 → i ∈ S ∧ E i ≤ b) :
    let a := gibbsAmplitude Λ c f E
    let da := gibbsAmplitudeDerivative Λ c f E df dE
    (∑ j, (normalizeSquaresDerivative a da j)^2 / normalizeSquares a j) ≤
      8*((S.card:ℝ)*(B*K)^2*Real.exp (Λ*(b-c))+(Λ*K/2)^2) := by
  classical
  let a := gibbsAmplitude Λ c f E
  let da := gibbsAmplitudeDerivative Λ c f E df dE
  let R := (S.card:ℝ)*(B*K)^2*Real.exp (Λ*(b-c))
  let V := Λ*K/2
  let Z := ∑ j, (a j)^2
  have hZ : 1 ≤ Z := by
    calc
      1 = (a (.inl ()))^2 := by simp only [a,gibbsAmplitude,one_pow]
      _ ≤ Z := Finset.single_le_sum (s := (Finset.univ : Finset (Unit ⊕ I)))
        (f := fun j => (a j)^2) (fun j _ => sq_nonneg _) (Finset.mem_univ (Sum.inl ()))
  have hZpos : 0 < Z := zero_lt_one.trans_le hZ
  let C := fun i => (df i * Real.exp (Λ*(E i-c)/2))^2
  have hC : (∑ i, C i) ≤ R := by
    have he : (∑ i, C i) = ∑ i ∈ S, C i := by
      refine (Finset.sum_subset (Finset.subset_univ S) fun i _ hi => ?_).symm
      have hz : df i = 0 := by by_contra h; exact hi (hs i h).1
      simp only [C,hz,zero_mul,zero_pow (by decide : 2 ≠ 0)]
    rw [he]
    calc
      _ ≤ ∑ _ ∈ S, (B*K)^2*Real.exp (Λ*(b-c)) := by
        refine Finset.sum_le_sum fun i _ => ?_
        by_cases hz : df i = 0
        · simp only [C,hz,zero_mul,zero_pow (by decide : 2 ≠ 0)]
          exact mul_nonneg (sq_nonneg _) (Real.exp_nonneg _)
        · have hpow : (df i)^2 ≤ (B*K)^2 := by
            simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (mul_nonneg hB hK)).mpr (hdf i)
          change (df i * Real.exp (Λ*(E i-c)/2))^2 ≤ _
          rw [mul_pow,pow_two (Real.exp _),← Real.exp_add]
          exact mul_le_mul hpow (Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_left (hs i hz).2 hΛ]))
            (Real.exp_nonneg _) (sq_nonneg _)
      _ = R := by simp only [Finset.sum_const,nsmul_eq_mul,R]; ring
  have hV (i : I) : (Λ/2*dE i)^2 ≤ V^2 := by
    have hh : |Λ/2*dE i| ≤ V := by
      rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ Λ/2)]
      simpa only [V] using (mul_le_mul_of_nonneg_left (hdE i) (by positivity : 0 ≤ Λ/2)) |>.trans_eq (by ring)
    have hv : 0 ≤ V := by dsimp [V]; positivity
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hv).mpr hh
  have hA : (∑ j, (da j)^2) ≤ 2*R+2*V^2*Z := by
    have hpoint (j : Unit ⊕ I) : (da j)^2 ≤
        2*Sum.elim (fun _ => 0) C j+(2*V^2)*(a j)^2 := by
      cases j with
      | inl j => simpa only [da,gibbsAmplitudeDerivative,zero_pow (by decide : 2 ≠ 0),Sum.elim_inl,
          mul_zero,zero_add] using mul_nonneg (mul_nonneg (by norm_num : 0 ≤ (2:ℝ)) (sq_nonneg V)) (sq_nonneg (a (.inl j)))
      | inr i =>
        have hh := mul_le_mul_of_nonneg_left (hV i) (sq_nonneg (a (.inr i)))
        simp only [da,gibbsAmplitudeDerivative,Sum.elim_inr,C]
        nlinarith only [hh,sq_nonneg (df i*Real.exp (Λ*(E i-c)/2)-a (.inr i)*(Λ/2*dE i))]
    refine (Finset.sum_le_sum fun j _ => hpoint j).trans ?_
    simp only [Finset.sum_add_distrib,← Finset.mul_sum]
    rw [Fintype.sum_sum_type (f := Sum.elim (fun _ : Unit => 0) C)]
    simp only [Sum.elim_inl,Sum.elim_inr,Finset.sum_const_zero,zero_add]
    exact add_le_add (mul_le_mul_of_nonneg_left hC (by norm_num : 0 ≤ (2:ℝ))) le_rfl
  change (∑ j, (normalizeSquaresDerivative a da j)^2/normalizeSquares a j) ≤ 8*(R+V^2)
  calc
    _ ≤ 4/Z * ∑ j, (da j)^2 := normalizeSquares_fisher a da hZpos
    _ ≤ 4/Z*(2*R+2*V^2*Z) := mul_le_mul_of_nonneg_left hA (by positivity)
    _ ≤ 8*(R+V^2) := by
      have hR : 0 ≤ R := by dsimp [R]; positivity
      have hR' := mul_le_mul_of_nonneg_right hZ hR
      rw [div_mul_eq_mul_div]
      apply (div_le_iff₀ hZpos).mpr
      nlinarith only [hR']

theorem fisher_product (D dD : ℝ) (Q dQ : J → ℝ)
    (hQ : ∀ j, 0 < Q j) (hs : ∑ j, Q j = 1) (hd : ∑ j, dQ j = 0) :
    (∑ j, (dD*Q j+D*dQ j)^2/(D*Q j)) =
      dD^2/D+D*(∑ j, (dQ j)^2/Q j) := by
  by_cases h : D = 0
  · simp [h]
  have he (j : J) : (dD*Q j+D*dQ j)^2/(D*Q j) =
      (dD^2/D)*Q j+(2*dD)*dQ j + D*((dQ j)^2/Q j) := by
    field_simp [h,(hQ j).ne']
    ring
  simp_rw [he,Finset.sum_add_distrib,← Finset.mul_sum,hs,hd,mul_one,mul_zero,add_zero]

end Bost.LocallyCompact
