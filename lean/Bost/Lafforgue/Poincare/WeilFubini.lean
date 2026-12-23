module

public import Bost.Lafforgue.Poincare.WeilAlgChain
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Constructions.Pi

@[expose] public section

open Set Filter Topology MeasureTheory

namespace Bost.Lafforgue

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ V] in
theorem smulRight_add_left_wf {k : ℕ} (a b : V →L[ℝ] ℝ) (u : Alt V k) :
    (a + b).smulRight u = a.smulRight u + b.smulRight u := by
  ext v : 1
  simp only [add_apply, ContinuousLinearMap.smulRight_apply]
  exact add_smul (M := Alt V k) (a v) (b v) u

omit [FiniteDimensional ℝ V] in
theorem smulRight_smul_left_wf {k : ℕ} (c : ℝ) (a : V →L[ℝ] ℝ) (u : Alt V k) :
    (c • a).smulRight u = c • a.smulRight u := by
  ext v : 1
  simp only [smul_apply, ContinuousLinearMap.smulRight_apply]
  exact smul_assoc (α := Alt V k) c (a v) u

omit [FiniteDimensional ℝ V] in
theorem wedge1_add_left (a b : V →L[ℝ] ℝ) {k : ℕ} (η : Alt V k) :
    wedge1 (a + b) η = wedge1 a η + wedge1 b η := by
  rw [wedge1_eq_wa, wedge1_eq_wa, wedge1_eq_wa, smulRight_add_left_wf, map_add]

omit [FiniteDimensional ℝ V] in
theorem wedge1_smul_left (c : ℝ) (a : V →L[ℝ] ℝ) {k : ℕ} (η : Alt V k) :
    wedge1 (c • a) η = c • wedge1 a η := by
  rw [wedge1_eq_wa, wedge1_eq_wa, smulRight_smul_left_wf, map_smul]

omit [FiniteDimensional ℝ V] in
theorem wedge1_add_right (a : V →L[ℝ] ℝ) {k : ℕ} (η η' : Alt V k) :
    wedge1 a (η + η') = wedge1 a η + wedge1 a η' := by
  rw [wedge1_eq_wa, wedge1_eq_wa, wedge1_eq_wa, smulRight_add_wa, map_add]

omit [FiniteDimensional ℝ V] in
theorem wedge1_smul_right (c : ℝ) (a : V →L[ℝ] ℝ) {k : ℕ} (η : Alt V k) :
    wedge1 a (c • η) = c • wedge1 a η := by
  rw [wedge1_eq_wa, wedge1_eq_wa, smulRight_smul_wa, map_smul]

noncomputable def wedgeBil (k : ℕ) : (V →L[ℝ] ℝ) →ₗ[ℝ] Alt V k →ₗ[ℝ] Alt V (k + 1) :=
  LinearMap.mk₂ ℝ (fun a η => wedge1 a η) (fun a b η => wedge1_add_left a b η)
    (fun c a η => wedge1_smul_left c a η) (fun a η η' => wedge1_add_right a η η')
    (fun c a η => wedge1_smul_right c a η)

omit [FiniteDimensional ℝ V] in
theorem wedgeBil_apply (k : ℕ) (a : V →L[ℝ] ℝ) (η : Alt V k) : wedgeBil k a η = wedge1 a η := by
  simp only [wedgeBil, LinearMap.mk₂_apply]

omit [FiniteDimensional ℝ V] in
theorem wedge1_zero_right (a : V →L[ℝ] ℝ) (k : ℕ) : wedge1 a (0 : Alt V k) = 0 := by
  rw [← wedgeBil_apply, map_zero]

omit [FiniteDimensional ℝ V] in
theorem wedge1_zero_left (k : ℕ) (η : Alt V k) : wedge1 (0 : V →L[ℝ] ℝ) η = 0 := by
  rw [← wedgeBil_apply, map_zero, LinearMap.zero_apply]

namespace TForm

theorem wedgeList_succ_apply (m : ℕ) (αs : Fin (m + 1) → V → V →L[ℝ] ℝ) (η : TForm V) :
    wedgeList (m + 1) αs η = wedge (αs 0) (wedgeList m (Fin.tail αs) η) := rfl

theorem wedgeList_lt (m : ℕ) (αs : Fin m → V → V →L[ℝ] ℝ) (η : TForm V) {k : ℕ} (hk : k < m)
    (y : V) : wedgeList m αs η k y = 0 := by
  induction m generalizing k with
  | zero => omega
  | succ m ih =>
    rw [wedgeList_succ_apply]
    cases k with
    | zero => rfl
    | succ k =>
      show wedge1 (αs 0 y) (wedgeList m (Fin.tail αs) η k y) = 0
      rw [ih _ (by omega), wedge1_zero_right]

theorem wedge_eq_zero_of_inner (α : V → V →L[ℝ] ℝ) (η : TForm V) (y : V)
    (h : ∀ k, η k y = 0) (k : ℕ) : wedge α η k y = 0 := by
  cases k with
  | zero => rfl
  | succ k =>
    show wedge1 (α y) (η k y) = 0
    rw [h k, wedge1_zero_right]

theorem wedge_eq_zero_of_left (α : V → V →L[ℝ] ℝ) (η : TForm V) (y : V) (h : α y = 0) (k : ℕ) :
    wedge α η k y = 0 := by
  cases k with
  | zero => rfl
  | succ k =>
    show wedge1 (α y) (η k y) = 0
    rw [h, wedge1_zero_left]

theorem wedgeList_eq_zero_of_slot (m : ℕ) (αs : Fin m → V → V →L[ℝ] ℝ) (η : TForm V) (l : Fin m)
    (y : V) (h : αs l y = 0) (k : ℕ) : wedgeList m αs η k y = 0 := by
  induction m generalizing k with
  | zero => exact l.elim0
  | succ m ih =>
    rw [wedgeList_succ_apply]
    cases l using Fin.cases with
    | zero => exact wedge_eq_zero_of_left _ _ _ h k
    | succ l =>
      exact wedge_eq_zero_of_inner _ _ _ (fun k' => ih (Fin.tail αs) l h k') k

theorem wedgeList_slot (m : ℕ) (αs : Fin m → V → V →L[ℝ] ℝ) (l : Fin m) (η : TForm V) (k : ℕ)
    (y : V) : ∃ L : (V →L[ℝ] ℝ) →ₗ[ℝ] Alt V k, ∀ β : V → V →L[ℝ] ℝ,
      wedgeList m (Function.update αs l β) η k y = L (β y) := by
  induction m generalizing k with
  | zero => exact l.elim0
  | succ m ih =>
    cases l using Fin.cases with
    | zero =>
      cases k with
      | zero => exact ⟨0, fun β => rfl⟩
      | succ k =>
        refine ⟨(wedgeBil k).flip (wedgeList m (Fin.tail αs) η k y), fun β => ?_⟩
        rw [wedgeList_succ_apply, Fin.tail_update_zero]
        show wedge1 (Function.update αs 0 β 0 y) _ = _
        rw [Function.update_self, LinearMap.flip_apply, wedgeBil_apply]
    | succ l =>
      cases k with
      | zero => exact ⟨0, fun β => rfl⟩
      | succ k =>
        obtain ⟨L, hL⟩ := ih (Fin.tail αs) l k
        refine ⟨(wedgeBil k (αs 0 y)).comp L, fun β => ?_⟩
        rw [wedgeList_succ_apply, Fin.tail_update_succ]
        show wedge1 (Function.update αs l.succ β 0 y) _ = _
        rw [Function.update_of_ne (Fin.succ_ne_zero l).symm, hL, LinearMap.comp_apply,
          wedgeBil_apply]

variable {P P' : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup P']
  [NormedSpace ℝ P']

theorem sum_smul_apply {ι : Type} (s : Finset ι) (c : ι → ℝ) (F : ι → TForm V) (k : ℕ) (y : V) :
    (∑ i ∈ s, c i • F i) k y = ∑ i ∈ s, c i • F i k y := by
  simp only [Finset.sum_apply, Pi.smul_apply]

theorem JSmooth.comp' {Ω : P → TForm V} (hΩ : JSmooth Ω) {φ : P' → P}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) : JSmooth fun p => Ω (φ p) :=
  hΩ.comp hφ

theorem JSmooth.continuous_eval {Ω : P → TForm V} (hΩ : JSmooth Ω) (k : ℕ) (y : V) :
    Continuous fun p => Ω p k y := by
  have h := (hΩ k).continuous.comp
    (continuous_id.prodMk (continuous_const : Continuous fun _ : P => y))
  exact h

end TForm

theorem step_wf {M : Type} [AddCommGroup M] [Module ℝ M] (j : ℕ) (X Y B E : M)
    (S : Fin (j + 1) → M)
    (hXY : X + Y = B + ∑ i : Fin (j + 1), ((-1 : ℝ) ^ (i : ℕ)) • S i - ((-1 : ℝ) ^ j) • E)
    (hS : ∀ l : Fin j, S l.succ = 0) :
    ((-1 : ℝ) ^ j) • X + ((-1 : ℝ) ^ j) • Y = ((-1 : ℝ) ^ j) • B + ((-1 : ℝ) ^ j) • S 0 - E := by
  rw [← smul_add, hXY, Fin.sum_univ_succ]
  simp [hS, smul_sub, smul_add, smul_smul, ← mul_pow]

theorem telescope_wf {M : Type} [AddCommGroup M] [Module ℝ M] (n : ℕ) (Q R A : ℕ → M) (w : M)
    (hA0 : A 0 = w) (hA : ∀ j, A (j + 1) = Q j) (hQ : Q n = 0) :
    ∑ j ∈ Finset.range (n + 1), (((-1 : ℝ) ^ j) • Q j + ((-1 : ℝ) ^ j) • A j - R j) =
      w - ∑ j ∈ Finset.range (n + 1), R j := by
  have hQs : ∑ j ∈ Finset.range (n + 1), ((-1 : ℝ) ^ j) • Q j =
      ∑ j ∈ Finset.range n, ((-1 : ℝ) ^ j) • Q j := by
    rw [Finset.sum_range_succ, hQ, smul_zero, add_zero]
  have hAs : ∑ j ∈ Finset.range (n + 1), ((-1 : ℝ) ^ j) • A j =
      w - ∑ j ∈ Finset.range n, ((-1 : ℝ) ^ j) • Q j := by
    rw [Finset.sum_range_succ', hA0, pow_zero, one_smul]
    simp only [hA, pow_succ, mul_neg_one, neg_smul, Finset.sum_neg_distrib]
    abel
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hQs, hAs]
  abel

theorem integrable_sum_wf {α E ι : Type} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] (s : Finset ι) (f : ι → α → E) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun a => ∑ i ∈ s, f i a) μ :=
  integrable_finsetSum s hf

variable [MeasurableSpace V] [BorelSpace V]
  {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]

namespace Chart

variable (C : Chart V Q)

instance weilFub_sigmaFinite_vol : SigmaFinite C.vol := by
  unfold vol
  infer_instance

omit [MeasurableSpace V] [BorelSpace V] in
theorem far_of_not_mem (j : ℕ) (y : V) (xs : Fin j → V)
    (h : xs ∉ Set.univ.pi fun _ : Fin j => {x : V | C.dist x y ≤ 2}) :
    ∃ i, 2 < C.dist (xs i) y ^ 2 := by
  simp only [Set.mem_univ_pi, Set.mem_ofPred_eq, not_forall, not_le] at h
  obtain ⟨i, hi⟩ := h
  exact ⟨i, by nlinarith⟩

theorem integrable_of_near {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (j : ℕ) (y : V)
    (F : (Fin j → V) → E) (hF : Continuous F)
    (h0 : ∀ xs, (∃ i, 2 < C.dist (xs i) y ^ 2) → F xs = 0) :
    Integrable F (Measure.pi fun _ : Fin j => C.vol) := by
  refine hF.integrable_of_hasCompactSupport (HasCompactSupport.intro
    (isCompact_univ_pi fun _ => C.isCompact_dist_le y 2) ?_)
  intro xs hxs
  exact h0 xs (C.far_of_not_mem j y xs hxs)

theorem integrable_dtau (y : V) : Integrable (fun a => C.dtau a y) C.vol := by
  have hc : Continuous fun a => C.dtau a y := by
    have h := C.continuous_dtau.comp
      (continuous_id.prodMk (continuous_const : Continuous fun _ : V => y))
    exact h
  refine hc.integrable_of_hasCompactSupport (HasCompactSupport.intro (C.isCompact_dist_le y 2) ?_)
  intro a ha
  simp only [Set.mem_ofPred_eq, not_le] at ha
  exact C.dtau_eq_zero a y (by nlinarith)

theorem integral_pi_insertNth {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (j : ℕ)
    (i : Fin (j + 1)) (F : (Fin (j + 1) → V) → E)
    (hF : Integrable F (Measure.pi fun _ : Fin (j + 1) => C.vol)) :
    ∫ xs, F xs ∂(Measure.pi fun _ : Fin (j + 1) => C.vol) =
      ∫ rest, ∫ a, F (i.insertNth a rest) ∂C.vol ∂(Measure.pi fun _ : Fin j => C.vol) := by
  have hmp : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (j + 1) => V) i)
      (Measure.pi fun _ : Fin (j + 1) => C.vol)
      (C.vol.prod (Measure.pi fun _ : Fin j => C.vol)) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (j + 1) => C.vol) i
  have hs := hmp.symm
  rw [← hs.integral_comp' F]
  have hint : Integrable (F ∘ (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (j + 1) => V) i).symm)
      (C.vol.prod (Measure.pi fun _ : Fin j => C.vol)) :=
    (hs.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mpr hF
  refine (integral_prod_symm _ hint).trans ?_
  simp only [Function.comp_apply, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
    Equiv.coe_fn_mk]

theorem integral_pi_one {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (F : V → E) :
    ∫ xs, F (xs 0) ∂(Measure.pi fun _ : Fin 1 => C.vol) = ∫ a, F a ∂C.vol := by
  rw [← (measurePreserving_funUnique C.vol (Fin 1)).integral_comp' F]
  simp only [MeasurableEquiv.funUnique_apply, Fin.default_eq_zero]
  rfl

theorem smulFun_wedges_far (j : ℕ) (xs : Fin (j + 1) → V) (η : TForm V) (y : V)
    (h : ∃ i, 2 < C.dist (xs i) y ^ 2) (k : ℕ) :
    TForm.smulFun (C.tauW (xs 0)) (C.wedges j xs η) k y = 0 := by
  obtain ⟨i, hi⟩ := h
  show C.tauW (xs 0) y • C.wedges j xs η k y = 0
  cases i using Fin.cases with
  | zero =>
    rw [C.tauW_eq_zero' _ _ hi.le]
    exact zero_smul ℝ (C.wedges j xs η k y)
  | succ l =>
    rw [C.wedges_eq, TForm.wedgeList_eq_zero_of_slot _ _ _ l y (C.dtau_eq_zero _ _ hi)]
    exact smul_zero (A := Alt V k) (C.tauW (xs 0) y)

theorem wedge_wedges_far (j : ℕ) (xs : Fin (j + 1) → V) (η : TForm V) (y : V)
    (h : ∃ i, 2 < C.dist (xs i) y ^ 2) (k : ℕ) :
    TForm.wedge (C.dtau (xs 0)) (C.wedges j xs η) k y = 0 := by
  obtain ⟨i, hi⟩ := h
  cases i using Fin.cases with
  | zero => exact TForm.wedge_eq_zero_of_left _ _ _ (C.dtau_eq_zero _ _ hi) k
  | succ l =>
    refine TForm.wedge_eq_zero_of_inner _ _ _ (fun k' => ?_) k
    rw [C.wedges_eq]
    exact TForm.wedgeList_eq_zero_of_slot _ _ _ l y (C.dtau_eq_zero _ _ hi) k'

omit [MeasurableSpace V] [BorelSpace V] in
theorem far_eventually (j : ℕ) (xs : Fin j → V) (y : V) (h : ∃ i, 2 < C.dist (xs i) y ^ 2) :
    ∀ᶠ y' in 𝓝 y, ∃ i, 2 < C.dist (xs i) y' ^ 2 := by
  obtain ⟨i, hi⟩ := h
  have hc : Continuous fun y' => C.dist (xs i) y' ^ 2 := (C.continuous_dist_right (xs i)).pow 2
  filter_upwards [continuousAt_const.eventually_lt hc.continuousAt hi] with y' hy'
  exact ⟨i, hy'⟩

omit [MeasurableSpace V] [BorelSpace V] in
theorem d_eq_zero_of_far {j : ℕ} (xs : Fin j → V) (F : TForm V) (y : V)
    (hF : ∀ y', (∃ i, 2 < C.dist (xs i) y' ^ 2) → ∀ k, F k y' = 0)
    (h : ∃ i, 2 < C.dist (xs i) y ^ 2) (k : ℕ) : F.d k y = 0 := by
  cases k with
  | zero => rfl
  | succ k =>
    show extDeriv (F k) y = 0
    have hev : F k =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [C.far_eventually j xs y h] with y' hy'
      exact hF y' hy' k
    rw [hev.extDeriv_eq]
    simp only [extDeriv, fderiv_const_apply]
    exact au_zero_wa

section Pieces

variable {ω : TForm V}

noncomputable def pieceA (ω : TForm V) (j : ℕ) (i : Fin (j + 1)) (xs : Fin (j + 1) → V) :
    TForm V :=
  TForm.smulFun (C.tauW (xs 0)) (C.wedges j xs (C.chain' j (i.removeNth xs) ω))

noncomputable def pieceB (ω : TForm V) (j : ℕ) (xs : Fin (j + 1) → V) : TForm V :=
  TForm.wedge (C.dtau (xs 0)) (C.wedges j xs (C.chain j xs ω))

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem contDiff_coord (m : ℕ) (i : Fin m) :
    ContDiff ℝ (⊤ : ℕ∞) fun q : (Fin m → V) × V => q.1 i :=
  (contDiff_apply ℝ (fun _ : Fin m => V) i).comp contDiff_fst

theorem contDiff_tauW_coord (m : ℕ) (i : Fin m) :
    ContDiff ℝ (⊤ : ℕ∞) fun q : (Fin m → V) × V => C.tauW (q.1 i) q.2 := by
  have e : (fun q : (Fin m → V) × V => C.tauW (q.1 i) q.2) =
      (fun q : V × V => C.tauW q.1 q.2) ∘ (fun q : (Fin m → V) × V => (q.1 i, q.2)) := rfl
  rw [e]
  exact C.contDiff_tauW'.comp ((contDiff_coord m i).prodMk contDiff_snd)

theorem contDiff_dtau_coord (m : ℕ) (i : Fin m) :
    ContDiff ℝ (⊤ : ℕ∞) fun q : (Fin m → V) × V => C.dtau (q.1 i) q.2 := by
  have e : (fun q : (Fin m → V) × V => C.dtau (q.1 i) q.2) =
      (fun q : V × V => C.dtau q.1 q.2) ∘ (fun q : (Fin m → V) × V => (q.1 i, q.2)) := rfl
  rw [e]
  exact C.contDiff_dtau.comp ((contDiff_coord m i).prodMk contDiff_snd)

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem contDiff_removeNth (j : ℕ) (i : Fin (j + 1)) :
    ContDiff ℝ (⊤ : ℕ∞) (Fin.removeNth i : (Fin (j + 1) → V) → Fin j → V) :=
  contDiff_pi.2 fun l => contDiff_apply ℝ (fun _ : Fin (j + 1) => V) (i.succAbove l)

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem contDiff_init (j : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (Fin.init : (Fin (j + 1) → V) → Fin j → V) :=
  contDiff_pi.2 fun l => contDiff_apply ℝ (fun _ : Fin (j + 1) => V) l.castSucc

theorem jsmooth_wedges_smulFun (j : ℕ) {Ω : (Fin (j + 1) → V) → TForm V}
    (hΩ : TForm.JSmooth Ω) :
    TForm.JSmooth fun xs => TForm.smulFun (C.tauW (xs 0)) (C.wedges j xs (Ω xs)) := by
  have h := TForm.JSmooth.smulFun (f := fun (xs : Fin (j + 1) → V) (y : V) => C.tauW (xs 0) y)
    (C.contDiff_tauW_coord (j + 1) 0)
    (TForm.JSmooth.wedgeList j
      (αs := fun (xs : Fin (j + 1) → V) (i : Fin j) (y : V) => C.dtau (xs i.succ) y)
      (fun i => C.contDiff_dtau_coord (j + 1) i.succ) hΩ)
  simp_rw [C.wedges_eq]
  exact h

theorem jsmooth_wedges_wedge (j : ℕ) {Ω : (Fin (j + 1) → V) → TForm V}
    (hΩ : TForm.JSmooth Ω) :
    TForm.JSmooth fun xs => TForm.wedge (C.dtau (xs 0)) (C.wedges j xs (Ω xs)) := by
  have h := TForm.JSmooth.wedge (α := fun (xs : Fin (j + 1) → V) (y : V) => C.dtau (xs 0) y)
    (C.contDiff_dtau_coord (j + 1) 0)
    (TForm.JSmooth.wedgeList j
      (αs := fun (xs : Fin (j + 1) → V) (i : Fin j) (y : V) => C.dtau (xs i.succ) y)
      (fun i => C.contDiff_dtau_coord (j + 1) i.succ) hΩ)
  simp_rw [C.wedges_eq]
  exact h

theorem jsmooth_chain (j : ℕ) (hω : ω.Smooth) :
    TForm.JSmooth fun xs : Fin (j + 1) → V => C.chain j xs ω := by
  simp_rw [C.chain_eq]
  exact C.jsmooth_chain' (j + 1) hω

theorem jsmooth_termK (j : ℕ) (hω : ω.Smooth) :
    TForm.JSmooth fun xs : Fin (j + 1) → V => C.termK j xs ω := by
  show TForm.JSmooth fun xs : Fin (j + 1) → V =>
    TForm.smulFun (C.tauW (xs 0)) (C.wedges j xs (C.chain j xs ω))
  exact C.jsmooth_wedges_smulFun j (C.jsmooth_chain j hω)

theorem jsmooth_pieceA (j : ℕ) (i : Fin (j + 1)) (hω : ω.Smooth) :
    TForm.JSmooth (C.pieceA ω j i) := by
  have h1 : TForm.JSmooth fun xs : Fin (j + 1) → V => C.chain' j (i.removeNth xs) ω :=
    (C.jsmooth_chain' j hω).comp' (contDiff_removeNth j i)
  exact C.jsmooth_wedges_smulFun j h1

theorem jsmooth_pieceB (j : ℕ) (hω : ω.Smooth) : TForm.JSmooth (C.pieceB ω j) :=
  C.jsmooth_wedges_wedge j (C.jsmooth_chain j hω)

theorem jsmooth_termE (j : ℕ) (hω : ω.Smooth) :
    TForm.JSmooth fun xs : Fin (j + 1) → V => C.termE j xs ω := by
  have hc : ContDiff ℝ (⊤ : ℕ∞) fun xs : Fin (j + 1) → V =>
      C.epsAt (xs (Fin.last j)) (C.chain' j (Fin.init xs) ω) := by
    have h := C.contDiff_epsAt (C.jsmooth_chain' j hω)
    have e : (fun xs : Fin (j + 1) → V =>
          C.epsAt (xs (Fin.last j)) (C.chain' j (Fin.init xs) ω)) =
        (fun q : (Fin j → V) × V => C.epsAt q.2 (C.chain' j q.1 ω)) ∘
          (fun xs : Fin (j + 1) → V => (Fin.init xs, xs (Fin.last j))) := rfl
    rw [e]
    exact h.comp ((contDiff_init j).prodMk
      (contDiff_apply ℝ (fun _ : Fin (j + 1) => V) (Fin.last j)))
  have h2 := C.jsmooth_wedges_smulFun j (TForm.jsmooth_constForm hc)
  simp_rw [C.termE_eq]
  exact h2

theorem integrable_pieceA (j : ℕ) (i : Fin (j + 1)) (hω : ω.Smooth) (k : ℕ) (y : V) :
    Integrable (fun xs => C.pieceA ω j i xs k y) (Measure.pi fun _ : Fin (j + 1) => C.vol) :=
  C.integrable_of_near _ y _ ((C.jsmooth_pieceA j i hω).continuous_eval k y)
    fun xs h => C.smulFun_wedges_far j xs _ y h k

theorem integrable_pieceB (j : ℕ) (hω : ω.Smooth) (k : ℕ) (y : V) :
    Integrable (fun xs => C.pieceB ω j xs k y) (Measure.pi fun _ : Fin (j + 1) => C.vol) :=
  C.integrable_of_near _ y _ ((C.jsmooth_pieceB j hω).continuous_eval k y)
    fun xs h => C.wedge_wedges_far j xs _ y h k

theorem integrable_termK (j : ℕ) (hω : ω.Smooth) (k : ℕ) (y : V) :
    Integrable (fun xs => C.termK j xs ω k y) (Measure.pi fun _ : Fin (j + 1) => C.vol) :=
  C.integrable_of_near _ y _ ((C.jsmooth_termK j hω).continuous_eval k y)
    fun xs h => C.smulFun_wedges_far j xs _ y h k

theorem integrable_termE (j : ℕ) (hω : ω.Smooth) (k : ℕ) (y : V) :
    Integrable (fun xs => C.termE j xs ω k y) (Measure.pi fun _ : Fin (j + 1) => C.vol) := by
  refine C.integrable_of_near _ y _ ((C.jsmooth_termE j hω).continuous_eval k y) ?_
  intro xs h
  rw [C.termE_eq]
  exact C.smulFun_wedges_far j xs _ y h k

theorem integrable_d_termK (j : ℕ) (hω : ω.Smooth) (k : ℕ) (y : V) :
    Integrable (fun xs => (C.termK j xs ω).d k y) (Measure.pi fun _ : Fin (j + 1) => C.vol) := by
  refine C.integrable_of_near _ y _ ((C.jsmooth_termK j hω).d.continuous_eval k y) ?_
  intro xs h
  exact C.d_eq_zero_of_far xs _ y (fun y' h' k' => C.smulFun_wedges_far j xs _ y' h' k') h k

theorem integral_pieceA_zero_zero (k : ℕ) (y : V) :
    ∫ xs, C.pieceA ω 0 0 xs k y ∂(Measure.pi fun _ : Fin 1 => C.vol) = ω k y := by
  have h : ∀ xs : Fin 1 → V, C.pieceA ω 0 0 xs k y = C.tauW (xs 0) y • ω k y := fun xs => rfl
  calc ∫ xs, C.pieceA ω 0 0 xs k y ∂(Measure.pi fun _ : Fin 1 => C.vol)
      = ∫ xs, C.tauW (xs 0) y • ω k y ∂(Measure.pi fun _ : Fin 1 => C.vol) :=
        integral_congr_ae (Eventually.of_forall h)
    _ = (∫ xs, C.tauW (xs 0) y ∂(Measure.pi fun _ : Fin 1 => C.vol)) • ω k y :=
        integral_smul_const _ _
    _ = (∫ a, C.tauW a y ∂C.vol) • ω k y :=
        congrArg (fun r : ℝ => r • ω k y) (C.integral_pi_one fun a => C.tauW a y)
    _ = ω k y := by
        rw [C.integral_tauW_left]
        exact one_smul ℝ (ω k y)

theorem pieceA_cons (ω : TForm V) (j : ℕ) (a : V) (rest : Fin (j + 1) → V) (k : ℕ) (y : V) :
    C.pieceA ω (j + 1) 0 (Fin.cons a rest) k y = C.tauW a y • C.pieceB ω j rest k y := by
  simp only [pieceA, pieceB, Fin.removeNth_zero, Fin.cons_zero, Fin.cons_succ,
    C.wedges_eq, C.chain_eq, TForm.wedgeList_succ_apply, Fin.tail_def]
  rfl

theorem integral_pieceA_succ_zero (j : ℕ) (hω : ω.Smooth) (k : ℕ) (y : V) :
    ∫ xs, C.pieceA ω (j + 1) 0 xs k y ∂(Measure.pi fun _ : Fin (j + 1 + 1) => C.vol) =
      ∫ xs, C.pieceB ω j xs k y ∂(Measure.pi fun _ : Fin (j + 1) => C.vol) := by
  rw [C.integral_pi_insertNth (j + 1) 0 _ (C.integrable_pieceA (j + 1) 0 hω k y)]
  congr 1
  funext rest
  have h : ∀ a : V, C.pieceA ω (j + 1) 0 (Fin.insertNth 0 a rest) k y =
      C.tauW a y • C.pieceB ω j rest k y := by
    intro a
    rw [Fin.insertNth_zero']
    exact C.pieceA_cons ω j a rest k y
  calc ∫ a, C.pieceA ω (j + 1) 0 (Fin.insertNth 0 a rest) k y ∂C.vol
      = ∫ a, C.tauW a y • C.pieceB ω j rest k y ∂C.vol :=
        integral_congr_ae (Eventually.of_forall h)
    _ = (∫ a, C.tauW a y ∂C.vol) • C.pieceB ω j rest k y := integral_smul_const _ _
    _ = C.pieceB ω j rest k y := by
        rw [C.integral_tauW_left]
        exact one_smul ℝ _

theorem pieceA_insertNth_succ (ω : TForm V) (j : ℕ) (l : Fin j) (rest : Fin j → V) (k : ℕ)
    (y : V) : ∃ c : ℝ, ∃ L : (V →L[ℝ] ℝ) →ₗ[ℝ] Alt V k, ∀ a : V,
      C.pieceA ω j l.succ (Fin.insertNth l.succ a rest) k y = c • L (C.dtau a y) := by
  set f : Fin (j + 1) → V := Fin.insertNth l.succ 0 rest with hf
  obtain ⟨L, hL⟩ := TForm.wedgeList_slot j (fun m : Fin j => C.dtau (f m.succ)) l
    (C.chain' j rest ω) k y
  refine ⟨C.tauW (f 0) y, L, fun a => ?_⟩
  have hins : Fin.insertNth l.succ a rest = Function.update f l.succ a := by
    rw [hf, Fin.update_insertNth]
  have hlist : (fun m : Fin j => C.dtau (Function.update f l.succ a m.succ)) =
      Function.update (fun m : Fin j => C.dtau (f m.succ)) l (C.dtau a) := by
    funext m
    by_cases hm : m = l
    · subst hm
      simp
    · rw [Function.update_of_ne hm, Function.update_of_ne]
      exact fun h => hm (Fin.succ_injective _ h)
  have h0 : Function.update f l.succ a 0 = f 0 :=
    Function.update_of_ne (Fin.succ_ne_zero l).symm _ _
  have hrm : Fin.removeNth l.succ (Fin.insertNth l.succ a rest : Fin (j + 1) → V) = rest :=
    Fin.removeNth_insertNth (α := fun _ : Fin (j + 1) => V) l.succ a rest
  rw [pieceA, hrm, hins, C.wedges_eq, hlist]
  show C.tauW (Function.update f l.succ a 0) y •
    TForm.wedgeList j (Function.update (fun m : Fin j => C.dtau (f m.succ)) l (C.dtau a))
      (C.chain' j rest ω) k y = _
  rw [hL, h0]

theorem integral_pieceA_succ (j : ℕ) (l : Fin j) (hω : ω.Smooth) (k : ℕ) (y : V) :
    ∫ xs, C.pieceA ω j l.succ xs k y ∂(Measure.pi fun _ : Fin (j + 1) => C.vol) = 0 := by
  rw [C.integral_pi_insertNth j l.succ _ (C.integrable_pieceA j l.succ hω k y)]
  have hz : ∀ rest : Fin j → V,
      ∫ a, C.pieceA ω j l.succ (Fin.insertNth l.succ a rest) k y ∂C.vol = 0 := by
    intro rest
    obtain ⟨c, L, hL⟩ := C.pieceA_insertNth_succ ω j l rest k y
    have hL0 : ∫ a, L (C.dtau a y) ∂C.vol = 0 := by
      calc ∫ a, L (C.dtau a y) ∂C.vol
          = ∫ a, (LinearMap.toContinuousLinearMap L) (C.dtau a y) ∂C.vol := by
            simp only [LinearMap.coe_toContinuousLinearMap']
        _ = (LinearMap.toContinuousLinearMap L) (∫ a, C.dtau a y ∂C.vol) :=
            ContinuousLinearMap.integral_comp_comm _ (C.integrable_dtau y)
        _ = 0 := by rw [C.integral_dtau, map_zero]
    calc ∫ a, C.pieceA ω j l.succ (Fin.insertNth l.succ a rest) k y ∂C.vol
        = ∫ a, c • L (C.dtau a y) ∂C.vol := integral_congr_ae (Eventually.of_forall hL)
      _ = c • ∫ a, L (C.dtau a y) ∂C.vol := integral_smul _ _
      _ = 0 := by
          rw [hL0]
          exact smul_zero (A := Alt V k) c
  simp_rw [hz]
  exact integral_zero _ _

theorem pieceB_top (ω : TForm V) (xs : Fin (Module.finrank ℝ V + 1) → V) (k : ℕ) (y : V) :
    C.pieceB ω (Module.finrank ℝ V) xs k y = 0 := by
  by_cases hk : Module.finrank ℝ V < k
  · exact alt_eq_zero_of_lt hk _
  · cases k with
    | zero => rfl
    | succ k =>
      show wedge1 (C.dtau (xs 0) y) (C.wedges _ xs (C.chain _ xs ω) k y) = 0
      rw [C.wedges_eq, TForm.wedgeList_lt _ _ _ (show k < Module.finrank ℝ V by omega),
        wedge1_zero_right]

theorem integral_pieceB_top (k : ℕ) (y : V) :
    ∫ xs, C.pieceB ω (Module.finrank ℝ V) xs k y
      ∂(Measure.pi fun _ : Fin (Module.finrank ℝ V + 1) => C.vol) = 0 := by
  simp_rw [C.pieceB_top ω]
  exact integral_zero _ _

end Pieces

end Chart

end Bost.Lafforgue
