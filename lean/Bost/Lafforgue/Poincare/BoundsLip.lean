module

public import Bost.Lafforgue.Poincare.BoundsAE

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace Bost.Lafforgue

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ V] in
theorem sch_lip_norm_wedge1 {k : ℕ} (a : V →L[ℝ] ℝ) (b : Alt V k) :
    ‖wedge1 a b‖ ≤ (k + 1) * (‖a‖ * ‖b‖) := by
  have h := ContinuousAlternatingMap.norm_alternatizeUncurryFin_le (a.smulRight b)
  rw [ContinuousLinearMap.norm_smulRight_apply] at h
  exact h

omit [FiniteDimensional ℝ V] in
theorem sch_lip_wedge1_sub {k : ℕ} (a a' : V →L[ℝ] ℝ) (b b' : Alt V k) :
    ‖wedge1 a b - wedge1 a' b'‖ ≤ (k + 1) * (‖a - a'‖ * ‖b‖ + ‖a'‖ * ‖b - b'‖) := by
  have h1 : a.smulRight b - a'.smulRight b' = (a - a').smulRight b + a'.smulRight (b - b') := by
    ext v : 1
    simp only [sub_apply, add_apply,
      ContinuousLinearMap.smulRight_apply, sub_smul, smul_sub]
    abel
  have h2 : wedge1 a b - wedge1 a' b' = ContinuousAlternatingMap.alternatizeUncurryFin
      ((a - a').smulRight b + a'.smulRight (b - b')) := by
    rw [← h1]
    simp only [wedge1, ← ContinuousAlternatingMap.alternatizeUncurryFinCLM_apply, map_sub]
  rw [h2]
  refine (ContinuousAlternatingMap.norm_alternatizeUncurryFin_le _).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine le_trans (norm_add_le ((a - a').smulRight b) (a'.smulRight (b - b'))) (le_of_eq ?_)
  rw [ContinuousLinearMap.norm_smulRight_apply, ContinuousLinearMap.norm_smulRight_apply]

omit [FiniteDimensional ℝ V] in
theorem sch_lip_smul_compCLM {k : ℕ} (r : ℝ) (A : Alt V k) (L : V →L[ℝ] V) :
    (r • A).compContinuousLinearMap L = r • A.compContinuousLinearMap L := by
  ext v
  simp

variable {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]

namespace Chart

variable (C : Chart V Q)

noncomputable def schLipF (η : TForm V) (k : ℕ) (y : V) : Alt V k :=
  (η k y).compContinuousLinearMap ((C.frame y).symm : V →L[ℝ] V)

def SchLipP (η : TForm V) (M : ℝ) : Prop :=
  ∀ k, k < Module.finrank ℝ V + 1 → ∀ y y' : V, ‖C.schLipF η k y‖ ≤ M ∧
    (C.dist y y' ≤ 1 → ‖C.schLipF η k y - C.schLipF η k y'‖ ≤ M * C.dist y y')

theorem sch_lip_constForm (ε : ℂ) : C.SchLipP (constForm ε) ‖ε‖ := by
  intro k _ y y'
  have hd0 := C.sch_dist_nonneg y y'
  cases k with
  | zero =>
    have h : ∀ z : V, C.schLipF (constForm ε) 0 z =
        ContinuousAlternatingMap.constOfIsEmpty ℝ V (Fin 0) ε := by
      intro z
      ext v
      simp [schLipF, constForm]
    rw [h y, h y', sub_self, norm_zero, ContinuousAlternatingMap.norm_constOfIsEmpty]
    exact ⟨le_rfl, fun _ => mul_nonneg (norm_nonneg _) hd0⟩
  | succ k =>
    have h : ∀ z : V, C.schLipF (constForm ε) (k + 1) z = 0 := fun z => sch_zero_compCLM _
    rw [h y, h y', sub_self, norm_zero]
    exact ⟨norm_nonneg _, fun _ => mul_nonneg (norm_nonneg _) hd0⟩

end Chart

variable [MeasurableSpace V] [BorelSpace V]

namespace Chart

variable (C : Chart V Q)

theorem sch_lip_wedge : ∃ A : ℝ, 0 ≤ A ∧ ∀ (x : V) (η : TForm V) (M : ℝ), 0 ≤ M →
    C.SchLipP η M → C.SchLipP (TForm.wedge (C.dtau x) η) (A * M) := by
  obtain ⟨Lb, hLb0, hLb⟩ := C.sch_dtau_frame_lip
  obtain ⟨B, hB0, hB⟩ := C.sch_dtau_frame_le
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = (Module.finrank ℝ V : ℝ) + 1 := ⟨_, rfl⟩
  have hN0 : 0 ≤ N := by rw [hN]; positivity
  refine ⟨N * (Lb + B), mul_nonneg hN0 (add_nonneg hLb0 hB0), fun x η M hM hη => ?_⟩
  intro k hk y y'
  have hd0 := C.sch_dist_nonneg y y'
  cases k with
  | zero =>
    have h : ∀ z : V, C.schLipF (TForm.wedge (C.dtau x) η) 0 z = 0 := fun z => sch_zero_compCLM _
    rw [h y, h y', sub_self, norm_zero]
    have hA : 0 ≤ N * (Lb + B) * M := mul_nonneg (mul_nonneg hN0 (add_nonneg hLb0 hB0)) hM
    exact ⟨hA, fun _ => mul_nonneg hA hd0⟩
  | succ k =>
    have hk' : k < Module.finrank ℝ V + 1 := by omega
    have hkN : (k : ℝ) + 1 ≤ N := by
      rw [hN]
      exact_mod_cast (show k + 1 ≤ Module.finrank ℝ V + 1 by omega)
    have h : ∀ z : V, C.schLipF (TForm.wedge (C.dtau x) η) (k + 1) z =
        wedge1 ((C.dtau x z).comp ((C.frame z).symm : V →L[ℝ] V)) (C.schLipF η k z) :=
      fun z => sch_wedge1_compCLM _ _ _
    obtain ⟨h1, h2⟩ := hη k hk' y y'
    obtain ⟨h1', -⟩ := hη k hk' y' y
    rw [h y, h y']
    constructor
    · calc ‖wedge1 ((C.dtau x y).comp ((C.frame y).symm : V →L[ℝ] V)) (C.schLipF η k y)‖
          ≤ ((k : ℝ) + 1) *
              (‖(C.dtau x y).comp ((C.frame y).symm : V →L[ℝ] V)‖ * ‖C.schLipF η k y‖) :=
            sch_lip_norm_wedge1 _ _
        _ ≤ N * (B * M) :=
            mul_le_mul hkN (mul_le_mul (hB x y) h1 (norm_nonneg _) hB0) (by positivity) hN0
        _ ≤ N * (Lb + B) * M := by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) hM) hN0
    · intro hyy
      calc ‖wedge1 ((C.dtau x y).comp ((C.frame y).symm : V →L[ℝ] V)) (C.schLipF η k y) -
            wedge1 ((C.dtau x y').comp ((C.frame y').symm : V →L[ℝ] V)) (C.schLipF η k y')‖
          ≤ ((k : ℝ) + 1) *
              (‖(C.dtau x y).comp ((C.frame y).symm : V →L[ℝ] V) -
                  (C.dtau x y').comp ((C.frame y').symm : V →L[ℝ] V)‖ * ‖C.schLipF η k y‖ +
                ‖(C.dtau x y').comp ((C.frame y').symm : V →L[ℝ] V)‖ *
                  ‖C.schLipF η k y - C.schLipF η k y'‖) :=
            sch_lip_wedge1_sub _ _ _ _
        _ ≤ N * (Lb * C.dist y y' * M + B * (M * C.dist y y')) :=
            mul_le_mul hkN
              (add_le_add (mul_le_mul (hLb x y y' hyy) h1 (norm_nonneg _) (mul_nonneg hLb0 hd0))
                (mul_le_mul (hB x y') (h2 hyy) (norm_nonneg _) hB0))
              (by positivity) hN0
        _ = N * (Lb + B) * M * C.dist y y' := by ring

theorem sch_lip_wedges (j : ℕ) : ∃ A : ℝ, 0 ≤ A ∧ ∀ (xs : Fin (j + 1) → V) (η : TForm V)
    (M : ℝ), 0 ≤ M → C.SchLipP η M → C.SchLipP (C.wedges j xs η) (A * M) := by
  obtain ⟨A0, hA00, hA0⟩ := C.sch_lip_wedge
  induction j with
  | zero => exact ⟨1, zero_le_one, fun xs η M _ h => by simpa [wedges] using h⟩
  | succ j ih =>
    obtain ⟨A, hA0', hA⟩ := ih
    refine ⟨A * A0, mul_nonneg hA0' hA00, fun xs η M hM h => ?_⟩
    have := hA (Fin.init xs) _ (A0 * M) (mul_nonneg hA00 hM)
      (hA0 (xs (Fin.last (j + 1))) η M hM h)
    rw [← mul_assoc] at this
    exact this

theorem sch_lip_smulFun : ∃ A : ℝ, 0 ≤ A ∧ ∀ (x : V) (η : TForm V) (M : ℝ), 0 ≤ M →
    C.SchLipP η M → C.SchLipP (TForm.smulFun (C.tauW x) η) (A * M) := by
  obtain ⟨Lt, hLt0, hLt⟩ := C.sch_tauW_lip
  obtain ⟨Ct, hCt0, hCt⟩ := C.sch_tauW_le
  refine ⟨Lt + Ct, add_nonneg hLt0 hCt0, fun x η M hM hη => ?_⟩
  intro k hk y y'
  have hd0 := C.sch_dist_nonneg y y'
  have h : ∀ z : V, C.schLipF (TForm.smulFun (C.tauW x) η) k z =
      C.tauW x z • C.schLipF η k z := fun z => sch_lip_smul_compCLM _ _ _
  have ht : ∀ z, |C.tauW x z| ≤ Ct := fun z => by
    rw [abs_of_nonneg (C.tauW_nonneg x z)]
    exact hCt x z
  obtain ⟨h1, h2⟩ := hη k hk y y'
  rw [h y, h y']
  constructor
  · rw [norm_smul, Real.norm_eq_abs]
    calc |C.tauW x y| * ‖C.schLipF η k y‖ ≤ Ct * M := mul_le_mul (ht y) h1 (norm_nonneg _) hCt0
      _ ≤ (Lt + Ct) * M := mul_le_mul_of_nonneg_right (by linarith) hM
  · intro hyy
    have e : C.tauW x y • C.schLipF η k y - C.tauW x y' • C.schLipF η k y' =
        (C.tauW x y - C.tauW x y') • C.schLipF η k y +
          C.tauW x y' • (C.schLipF η k y - C.schLipF η k y') := by
      ext v
      simp only [ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.add_apply,
        ContinuousAlternatingMap.smul_apply, Complex.real_smul, Complex.ofReal_sub]
      ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    calc |C.tauW x y - C.tauW x y'| * ‖C.schLipF η k y‖ +
          |C.tauW x y'| * ‖C.schLipF η k y - C.schLipF η k y'‖
        ≤ Lt * C.dist y y' * M + Ct * (M * C.dist y y') :=
          add_le_add (mul_le_mul (hLt x y y') h1 (norm_nonneg _) (mul_nonneg hLt0 hd0))
            (mul_le_mul (ht y') (h2 hyy) (norm_nonneg _) hCt0)
      _ = (Lt + Ct) * M * C.dist y y' := by ring

theorem sch_lip_form (j : ℕ) : ∃ A : ℝ, 0 ≤ A ∧ ∀ (xs : Fin (j + 1) → V) (ε : ℂ),
    C.SchLipP (TForm.smulFun (C.tauW (xs 0)) (C.wedges j xs (constForm ε))) (A * ‖ε‖) := by
  obtain ⟨A1, hA1, h1⟩ := C.sch_lip_wedges j
  obtain ⟨A2, hA2, h2⟩ := C.sch_lip_smulFun
  refine ⟨A2 * A1, mul_nonneg hA2 hA1, fun xs ε => ?_⟩
  have := h2 (xs 0) _ _ (mul_nonneg hA1 (norm_nonneg ε))
    (h1 xs _ _ (norm_nonneg ε) (C.sch_lip_constForm ε))
  rwa [← mul_assoc] at this

noncomputable def schLipEps : (j : ℕ) → (Fin (j + 1) → V) → TForm V → ℂ
  | 0, xs, ω => C.epsAt (xs 0) ω
  | j + 1, xs, ω => C.epsAt (xs (Fin.last (j + 1))) (C.chain j (Fin.init xs) ω)

theorem sch_lip_termE_eq (j : ℕ) (xs : Fin (j + 1) → V) (ω : TForm V) :
    C.termE j xs ω =
      TForm.smulFun (C.tauW (xs 0)) (C.wedges j xs (constForm (C.schLipEps j xs ω))) := by
  cases j <;> rfl

theorem sch_lip_enorm_eps (j : ℕ) (xs : Fin (j + 1) → V) (ω : TForm V) (y : V) :
    ‖C.schLipEps j xs ω‖ₑ ≤
      (Module.finrank ℝ V + 1 : ℝ≥0∞) ^ j * C.schChain C.schQ j xs (C.schNrm ω) y := by
  cases j with
  | zero =>
    rw [pow_zero, one_mul]
    exact C.sch_enorm_epsAt (xs 0) ω y
  | succ j =>
    have hN : (Module.finrank ℝ V + 1 : ℝ≥0∞) ^ (j + 1) ≠ ∞ := ENNReal.pow_ne_top (by simp)
    calc ‖C.schLipEps (j + 1) xs ω‖ₑ ≤
          C.schQ (xs (Fin.last (j + 1))) (C.schNrm (C.chain j (Fin.init xs) ω)) y :=
          C.sch_enorm_epsAt _ _ y
      _ ≤ C.schQ (xs (Fin.last (j + 1))) (fun z => (Module.finrank ℝ V + 1 : ℝ≥0∞) ^ (j + 1) *
            C.schChain C.schP j (Fin.init xs) (C.schNrm ω) z) y :=
          C.sch_fr_Q_mono _ (fun z => C.sch_nrm_chain j (Fin.init xs) ω z) y
      _ = _ := by
          rw [C.sch_fr_Q_const_mul _ hN]
          rfl

theorem sch_lip_termE_zero {j : ℕ} {xs : Fin (j + 1) → V} {y : V} (ω : TForm V) (k : ℕ)
    (h : xs ∉ C.schS j y (Real.sqrt 2)) : C.termE j xs ω k y = 0 := by
  obtain ⟨K, -, hK⟩ := C.sch_nrm_termE
  have h0 : C.schNrm (C.termE j xs ω) y = 0 := by
    refine le_antisymm ((hK j xs ω y).trans ?_) zero_le
    rw [indicator_of_notMem h, mul_zero]
  have h1 := C.sch_enorm_le_nrm (C.termE j xs ω) k y
  rw [h0, mul_zero] at h1
  have h2 : ENNReal.ofReal ‖C.termE j xs ω k y‖ = 0 := by
    rw [ofReal_norm]
    exact le_antisymm h1 zero_le
  exact norm_le_zero_iff.1 (ENNReal.ofReal_eq_zero.1 h2)

theorem sch_lip_termE_diff (j : ℕ) : ∃ A : ℝ, 0 ≤ A ∧ ∀ (xs : Fin (j + 1) → V) (ω : TForm V)
    (k : ℕ), k < Module.finrank ℝ V + 1 → ∀ y y' : V, C.dist y y' ≤ 1 →
      ‖C.schLipF (C.termE j xs ω) k y - C.schLipF (C.termE j xs ω) k y'‖ₑ ≤
        ENNReal.ofReal (A * C.dist y y') *
          (C.schS j y (Real.sqrt 2 + 1)).indicator (fun xs => ‖C.schLipEps j xs ω‖ₑ) xs := by
  obtain ⟨A, hA0, hA⟩ := C.sch_lip_form j
  refine ⟨A, hA0, fun xs ω k hk y y' hyy => ?_⟩
  have hd0 := C.sch_dist_nonneg y y'
  by_cases hS : xs ∈ C.schS j y (Real.sqrt 2 + 1)
  · rw [indicator_of_mem hS, C.sch_lip_termE_eq j xs ω]
    have h := ((hA xs (C.schLipEps j xs ω)) k hk y y').2 hyy
    rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (mul_nonneg hA0 hd0)]
    exact ENNReal.ofReal_le_ofReal (le_of_le_of_eq h (by ring))
  · obtain ⟨i, hi⟩ : ∃ i, Real.sqrt 2 + 1 < C.dist (xs i) y := by
      by_contra hc
      push Not at hc
      exact hS hc
    have hy : xs ∉ C.schS j y (Real.sqrt 2) := fun hm => by
      have : C.dist (xs i) y ≤ Real.sqrt 2 :=
        (show ∀ i, C.dist (xs i) y ≤ Real.sqrt 2 from hm) i
      linarith
    have hy' : xs ∉ C.schS j y' (Real.sqrt 2) := fun hm => by
      have h1 : C.dist (xs i) y' ≤ Real.sqrt 2 :=
        (show ∀ i, C.dist (xs i) y' ≤ Real.sqrt 2 from hm) i
      have h2 := C.dist_triangle (xs i) y' y
      have h3 := C.dist_comm y y'
      linarith
    have e1 : C.schLipF (C.termE j xs ω) k y = 0 := by
      show (C.termE j xs ω k y).compContinuousLinearMap _ = 0
      rw [C.sch_lip_termE_zero ω k hy]
      exact sch_zero_compCLM _
    have e2 : C.schLipF (C.termE j xs ω) k y' = 0 := by
      show (C.termE j xs ω k y').compContinuousLinearMap _ = 0
      rw [C.sch_lip_termE_zero ω k hy']
      exact sch_zero_compCLM _
    rw [e1, e2, sub_self, sch_enorm_zero]
    exact zero_le

theorem sch_lip_integrable_termE {ω : TForm V} (hω : ∀ k, StronglyMeasurable (ω k))
    (hloc : ∀ c R, ∫⁻ z in C.schBall c R, C.schNrm ω z ∂C.vol < ∞) (j k : ℕ) (y : V) :
    Integrable (fun xs => C.termE j xs ω k y) (Measure.pi fun _ : Fin (j + 1) => C.vol) := by
  obtain ⟨K, hK, hKb⟩ := C.sch_nrm_termE
  obtain ⟨E, R, hE, hb⟩ := C.sch_T_Q_le j (Real.sqrt 2)
  have hm : StronglyMeasurable fun xs : Fin (j + 1) → V => C.termE j xs ω k y := by
    have h1 : Measurable fun xs : Fin (j + 1) → V => (xs, y) :=
      measurable_id.prodMk measurable_const
    simpa only [Function.comp_def] using (C.sch_sm_termE ω hω j k).comp_measurable h1
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  have hfr : ‖(C.frame y : V →L[ℝ] V)‖ₑ ^ k * K ^ (j + 1) ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.pow_ne_top enorm_ne_top) (ENNReal.pow_ne_top hK)
  show ∫⁻ xs, ‖C.termE j xs ω k y‖ₑ ∂(Measure.pi fun _ : Fin (j + 1) => C.vol) < ∞
  calc ∫⁻ xs, ‖C.termE j xs ω k y‖ₑ ∂(Measure.pi fun _ : Fin (j + 1) => C.vol)
      ≤ ∫⁻ xs, ‖(C.frame y : V →L[ℝ] V)‖ₑ ^ k * K ^ (j + 1) *
          (C.schS j y (Real.sqrt 2)).indicator
            (fun xs => C.schChain C.schQ j xs (C.schNrm ω) y) xs
          ∂(Measure.pi fun _ : Fin (j + 1) => C.vol) := by
        refine lintegral_mono fun xs => ?_
        rw [mul_assoc]
        exact (C.sch_enorm_le_nrm _ k y).trans (mul_le_mul_right (hKb j xs ω y) _)
    _ = ‖(C.frame y : V →L[ℝ] V)‖ₑ ^ k * K ^ (j + 1) *
          ∫⁻ xs, (C.schS j y (Real.sqrt 2)).indicator
            (fun xs => C.schChain C.schQ j xs (C.schNrm ω) y) xs
          ∂(Measure.pi fun _ : Fin (j + 1) => C.vol) := lintegral_const_mul' _ _ hfr
    _ < ∞ := ENNReal.mul_lt_top hfr.lt_top ((hb _ (C.sch_measurable_nrm hω) y).trans_lt
        (ENNReal.mul_lt_top hE.lt_top (hloc y R)))

theorem sch_lip_integrable_F {ω : TForm V} (hω : ∀ k, StronglyMeasurable (ω k))
    (hloc : ∀ c R, ∫⁻ z in C.schBall c R, C.schNrm ω z ∂C.vol < ∞) (j k : ℕ) (y : V) :
    Integrable (fun xs => C.schLipF (C.termE j xs ω) k y)
      (Measure.pi fun _ : Fin (j + 1) => C.vol) :=
  (ContinuousAlternatingMap.compContinuousLinearMapCLM ((C.frame y).symm : V →L[ℝ] V) :
    Alt V k →L[ℝ] Alt V k).integrable_comp (C.sch_lip_integrable_termE hω hloc j k y)

theorem sch_lip_F_Eloc {ω : TForm V} (hω : ∀ k, StronglyMeasurable (ω k))
    (hloc : ∀ c R, ∫⁻ z in C.schBall c R, C.schNrm ω z ∂C.vol < ∞) (k : ℕ) (z : V) :
    C.schLipF (C.Eloc ω) k z = ∑ j ∈ Finset.range (Module.finrank ℝ V + 1),
      ∫ xs, C.schLipF (C.termE j xs ω) k z ∂(Measure.pi fun _ : Fin (j + 1) => C.vol) := by
  set L := (ContinuousAlternatingMap.compContinuousLinearMapCLM ((C.frame z).symm : V →L[ℝ] V) :
    Alt V k →L[ℝ] Alt V k)
  have h1 : C.schLipF (C.Eloc ω) k z = L (∑ j ∈ Finset.range (Module.finrank ℝ V + 1),
      ∫ xs, C.termE j xs ω k z ∂(Measure.pi fun _ : Fin (j + 1) => C.vol)) := rfl
  rw [h1, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← L.integral_comp_comm (C.sch_lip_integrable_termE hω hloc j k z)]
  rfl

theorem sch_lip_F_diff {ω : TForm V} (hω : ∀ k, StronglyMeasurable (ω k))
    (hloc : ∀ c R, ∫⁻ z in C.schBall c R, C.schNrm ω z ∂C.vol < ∞) (k : ℕ) (y y' : V) :
    ‖C.schLipF (C.Eloc ω) k y - C.schLipF (C.Eloc ω) k y'‖ₑ ≤
      ∑ j ∈ Finset.range (Module.finrank ℝ V + 1), ∫⁻ xs,
        ‖C.schLipF (C.termE j xs ω) k y - C.schLipF (C.termE j xs ω) k y'‖ₑ
          ∂(Measure.pi fun _ : Fin (j + 1) => C.vol) := by
  rw [C.sch_lip_F_Eloc hω hloc k y, C.sch_lip_F_Eloc hω hloc k y', ← Finset.sum_sub_distrib]
  refine le_trans (enorm_sum_le (Finset.range (Module.finrank ℝ V + 1)) (fun j =>
    (∫ xs, C.schLipF (C.termE j xs ω) k y ∂(Measure.pi fun _ : Fin (j + 1) => C.vol)) -
    (∫ xs, C.schLipF (C.termE j xs ω) k y' ∂(Measure.pi fun _ : Fin (j + 1) => C.vol))))
    (Finset.sum_le_sum fun j _ => ?_)
  rw [← integral_sub (C.sch_lip_integrable_F hω hloc j k y)
    (C.sch_lip_integrable_F hω hloc j k y')]
  exact enorm_integral_le_lintegral_enorm _

theorem sch_lip_main : ∃ c r : ℝ, ∀ f : V → Lam V, StronglyMeasurable f →
    LocallyIntegrable f C.vol → ∀ y y' : V, C.dist y y' ≤ 1 →
      ‖C.Eraw f y - C.Eraw f y'‖ ≤ c * C.dist y y' * ∫ z in C.schBall y r, ‖f z‖ ∂C.vol := by
  choose A hA0 hA using fun j => C.sch_lip_termE_diff j
  choose E R hE hER using fun j => C.sch_T_Q_le j (Real.sqrt 2 + 1)
  obtain ⟨Ku, hKu, hKub⟩ := C.sch_nrm_unfrm
  choose Kf hKf0 hKf using fun k => sch_toFib_bound (V := V) k
  have hNt : (Module.finrank ℝ V + 1 : ℝ≥0∞) ≠ ∞ := by simp
  obtain ⟨M, hM⟩ : ∃ M : ℝ≥0∞, M = ∑ j ∈ Finset.range (Module.finrank ℝ V + 1),
      ENNReal.ofReal (A j) * (Module.finrank ℝ V + 1 : ℝ≥0∞) ^ j * E j * Ku := ⟨_, rfl⟩
  have hMt : M ≠ ∞ := by
    rw [hM]
    exact ENNReal.sum_ne_top.2 fun j _ => ENNReal.mul_ne_top (ENNReal.mul_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top hNt)) (hE j)) hKu
  obtain ⟨Rr, hRr⟩ : ∃ Rr : ℝ, ∀ j ∈ Finset.range (Module.finrank ℝ V + 1), R j ≤ Rr :=
    ⟨∑ j ∈ Finset.range (Module.finrank ℝ V + 1), |R j|, fun j hj => (le_abs_self (R j)).trans
      (Finset.single_le_sum (f := fun j => |R j|) (fun _ _ => abs_nonneg _) hj)⟩
  refine ⟨(∑ k : Fin (Module.finrank ℝ V + 1), Kf k) * M.toReal, Rr,
    fun f hfm hf y y' hyy => ?_⟩
  set ω := C.unfrm f with hω
  have hωm : ∀ k, StronglyMeasurable (ω k) := C.sch_sm_unfrm hfm
  have hloc : ∀ c R, ∫⁻ z in C.schBall c R, C.schNrm ω z ∂C.vol < ∞ := by
    intro c R
    calc ∫⁻ z in C.schBall c R, C.schNrm ω z ∂C.vol
        ≤ ∫⁻ z in C.schBall c R, Ku * ‖f z‖ₑ ∂C.vol := lintegral_mono fun z => hKub f z
      _ = Ku * ∫⁻ z in C.schBall c R, ‖f z‖ₑ ∂C.vol := lintegral_const_mul' _ _ hKu
      _ < ∞ := ENNReal.mul_lt_top hKu.lt_top
          (hf.integrableOn_isCompact (C.sch_isCompact_ball c R)).2
  have hd0 := C.sch_dist_nonneg y y'
  set J := ∫ z in C.schBall y Rr, ‖f z‖ ∂C.vol with hJ
  have hJ0 : 0 ≤ J := integral_nonneg fun _ => norm_nonneg _
  have hJe : ∫⁻ z in C.schBall y Rr, ‖f z‖ₑ ∂C.vol = ENNReal.ofReal J :=
    (ofReal_integral_norm_eq_lintegral_enorm
      (hf.integrableOn_isCompact (C.sch_isCompact_ball y Rr))).symm
  have hF : ∀ k : ℕ, k < Module.finrank ℝ V + 1 →
      ‖C.schLipF (C.Eloc ω) k y - C.schLipF (C.Eloc ω) k y'‖ ≤ M.toReal * C.dist y y' * J := by
    intro k hk
    have he : ‖C.schLipF (C.Eloc ω) k y - C.schLipF (C.Eloc ω) k y'‖ₑ ≤
        M * ENNReal.ofReal (C.dist y y') * ENNReal.ofReal J := by
      refine (C.sch_lip_F_diff hωm hloc k y y').trans ?_
      rw [hM, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_le_sum fun j hj => ?_
      calc ∫⁻ xs, ‖C.schLipF (C.termE j xs ω) k y - C.schLipF (C.termE j xs ω) k y'‖ₑ
            ∂(Measure.pi fun _ : Fin (j + 1) => C.vol)
          ≤ ∫⁻ xs, ENNReal.ofReal (A j * C.dist y y') * (Module.finrank ℝ V + 1 : ℝ≥0∞) ^ j *
              (C.schS j y (Real.sqrt 2 + 1)).indicator
                (fun xs => C.schChain C.schQ j xs (C.schNrm ω) y) xs
              ∂(Measure.pi fun _ : Fin (j + 1) => C.vol) := by
            refine lintegral_mono fun xs => (hA j xs ω k hk y y' hyy).trans ?_
            rw [mul_assoc]
            refine mul_le_mul_right ?_ _
            by_cases hS : xs ∈ C.schS j y (Real.sqrt 2 + 1)
            · rw [indicator_of_mem hS, indicator_of_mem hS]
              exact C.sch_lip_enorm_eps j xs ω y
            · rw [indicator_of_notMem hS, indicator_of_notMem hS, mul_zero]
        _ = ENNReal.ofReal (A j * C.dist y y') * (Module.finrank ℝ V + 1 : ℝ≥0∞) ^ j *
              ∫⁻ xs, (C.schS j y (Real.sqrt 2 + 1)).indicator
                (fun xs => C.schChain C.schQ j xs (C.schNrm ω) y) xs
              ∂(Measure.pi fun _ : Fin (j + 1) => C.vol) :=
            lintegral_const_mul' _ _
              (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top hNt))
        _ ≤ ENNReal.ofReal (A j * C.dist y y') * (Module.finrank ℝ V + 1 : ℝ≥0∞) ^ j *
              (E j * ∫⁻ z in C.schBall y (R j), C.schNrm ω z ∂C.vol) :=
            mul_le_mul_right (hER j _ (C.sch_measurable_nrm hωm) y) _
        _ ≤ ENNReal.ofReal (A j * C.dist y y') * (Module.finrank ℝ V + 1 : ℝ≥0∞) ^ j *
              (E j * (Ku * ENNReal.ofReal J)) := by
            refine mul_le_mul_right (mul_le_mul_right ?_ _) _
            rw [← hJe, ← lintegral_const_mul' _ _ hKu]
            refine (lintegral_mono_set fun z hz => ?_).trans (lintegral_mono fun z => hKub f z)
            exact le_trans (show C.dist y z ≤ R j from hz) (hRr j hj)
        _ = ENNReal.ofReal (A j) * (Module.finrank ℝ V + 1 : ℝ≥0∞) ^ j * E j * Ku *
              ENNReal.ofReal (C.dist y y') * ENNReal.ofReal J := by
            rw [ENNReal.ofReal_mul (hA0 j)]
            ring
    have hr : M * ENNReal.ofReal (C.dist y y') * ENNReal.ofReal J =
        ENNReal.ofReal (M.toReal * C.dist y y' * J) := by
      rw [ENNReal.ofReal_mul (mul_nonneg ENNReal.toReal_nonneg hd0),
        ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hMt]
    rw [hr, ← ofReal_norm] at he
    exact (ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg (mul_nonneg ENNReal.toReal_nonneg hd0) hJ0)).1 he
  calc ‖C.Eraw f y - C.Eraw f y'‖
      ≤ ∑ k : Fin (Module.finrank ℝ V + 1), ‖(C.Eraw f y - C.Eraw f y') k‖ :=
        sch_norm_piLp_le_sum _
    _ ≤ ∑ k : Fin (Module.finrank ℝ V + 1), Kf k * (M.toReal * C.dist y y' * J) := by
        refine Finset.sum_le_sum fun k _ => ?_
        have hk : (C.Eraw f y - C.Eraw f y') k =
            toFib V k (C.schLipF (C.Eloc ω) k y - C.schLipF (C.Eloc ω) k y') := by
          rw [map_sub]
          rfl
        rw [hk]
        exact (hKf k _).trans (mul_le_mul_of_nonneg_left (hF k k.2) (hKf0 k))
    _ = (∑ k : Fin (Module.finrank ℝ V + 1), Kf k) * M.toReal * C.dist y y' * J := by
        simp only [Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ => by ring

theorem sch_Eraw_lipschitz : ∃ c r : ℝ, ∀ (f : V → Lam V) (_hf : LocallyIntegrable f C.vol)
    (y y' : V), C.dist y y' ≤ 1 →
    ‖C.Eraw f y - C.Eraw f y'‖ ≤ c * C.dist y y' * ∫ z in {z | C.dist y z ≤ r}, ‖f z‖ ∂C.vol := by
  obtain ⟨c, r, h⟩ := C.sch_lip_main
  refine ⟨c, r, fun f hf y y' hyy => ?_⟩
  have hae := hf.aestronglyMeasurable
  have e1 : C.Eraw f = C.Eraw (hae.mk f) := C.sch_Eraw_congr_ae hae.ae_eq_mk
  have e2 : ∫ z in {z | C.dist y z ≤ r}, ‖f z‖ ∂C.vol =
      ∫ z in {z | C.dist y z ≤ r}, ‖hae.mk f z‖ ∂C.vol :=
    integral_congr_ae ((hae.ae_eq_mk.fun_comp norm).filter_mono ae_restrict_le)
  rw [e1, e2]
  exact h _ hae.stronglyMeasurable_mk (hf.congr hae.ae_eq_mk) y y' hyy

end Chart

end Bost.Lafforgue
