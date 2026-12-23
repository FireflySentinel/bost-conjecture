module

public import Bost.Lafforgue.Poincare.WeilFubini

@[expose] public section

open Set Filter Topology MeasureTheory

namespace Bost.Lafforgue

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]

theorem add_zero_mid_wf {M : Type} [AddCommGroup M] (a b : M) : a + b = a + 0 + b := by
  rw [add_zero]

theorem cancel_wf {M : Type} [AddCommGroup M] (a w e e' : M) (h1 : a + 0 = w - e)
    (h2 : 0 + a = w - e') : e = e' := by
  rw [add_zero] at h1
  rw [zero_add, h1] at h2
  exact sub_right_injective h2

theorem assemble_wf {M : Type} [AddCommGroup M] (p q r s w e f : M) (h1 : p + q = w - e)
    (h2 : r + s = e - f) : q + s + (p + r + f) = w := by
  calc q + s + (p + r + f) = (p + q) + (r + s) + f := by abel
    _ = w := by rw [h1, h2]; abel

namespace Chart

variable (C : Chart V Q) {ω : TForm V}

theorem integral_termK_d_add (j : ℕ) (hω : ω.Smooth) (k : ℕ) (y : V) :
    (∫ xs, (C.termK j xs ω).d k y ∂(Measure.pi fun _ : Fin (j + 1) => C.vol)) +
      (∫ xs, C.termK j xs ω.d k y ∂(Measure.pi fun _ : Fin (j + 1) => C.vol)) =
    (∫ xs, C.pieceB ω j xs k y ∂(Measure.pi fun _ : Fin (j + 1) => C.vol)) +
      ∑ i : Fin (j + 1), ((-1 : ℝ) ^ (i : ℕ)) •
        (∫ xs, C.pieceA ω j i xs k y ∂(Measure.pi fun _ : Fin (j + 1) => C.vol)) -
      ((-1 : ℝ) ^ j) • (∫ xs, C.termE j xs ω k y ∂(Measure.pi fun _ : Fin (j + 1) => C.vol)) := by
  have hpt : ∀ xs : Fin (j + 1) → V, (C.termK j xs ω).d k y + C.termK j xs ω.d k y =
      C.pieceB ω j xs k y + ∑ i : Fin (j + 1), ((-1 : ℝ) ^ (i : ℕ)) • C.pieceA ω j i xs k y -
        ((-1 : ℝ) ^ j) • C.termE j xs ω k y := by
    intro xs
    calc (C.termK j xs ω).d k y + C.termK j xs ω.d k y
        = ((C.termK j xs ω).d + C.termK j xs ω.d) k y := rfl
      _ = (TForm.wedge (C.dtau (xs 0)) (C.wedges j xs (C.chain j xs ω)) +
            ∑ i : Fin (j + 1), ((-1 : ℝ) ^ (i : ℕ)) •
              TForm.smulFun (C.tauW (xs 0)) (C.wedges j xs (C.chain' j (i.removeNth xs) ω)) -
            ((-1 : ℝ) ^ j) • C.termE j xs ω) k y := by rw [C.d_termK_add j xs hω]
      _ = C.pieceB ω j xs k y + (∑ i : Fin (j + 1), ((-1 : ℝ) ^ (i : ℕ)) •
              TForm.smulFun (C.tauW (xs 0)) (C.wedges j xs (C.chain' j (i.removeNth xs) ω))) k y -
            ((-1 : ℝ) ^ j) • C.termE j xs ω k y := rfl
      _ = _ := by
        rw [TForm.sum_smul_apply]
        rfl
  have iB := C.integrable_pieceB j hω k y
  have iAs : ∀ i : Fin (j + 1), Integrable
      (fun xs => ((-1 : ℝ) ^ (i : ℕ)) • C.pieceA ω j i xs k y)
      (Measure.pi fun _ : Fin (j + 1) => C.vol) :=
    fun i => (C.integrable_pieceA j i hω k y).smul ((-1 : ℝ) ^ (i : ℕ))
  have iS : Integrable
      (fun xs => ∑ i : Fin (j + 1), ((-1 : ℝ) ^ (i : ℕ)) • C.pieceA ω j i xs k y)
      (Measure.pi fun _ : Fin (j + 1) => C.vol) :=
    integrable_sum_wf Finset.univ
      (fun (i : Fin (j + 1)) xs => ((-1 : ℝ) ^ (i : ℕ)) • C.pieceA ω j i xs k y) fun i _ => iAs i
  have iE : Integrable (fun xs => ((-1 : ℝ) ^ j) • C.termE j xs ω k y)
      (Measure.pi fun _ : Fin (j + 1) => C.vol) :=
    (C.integrable_termE j hω k y).smul ((-1 : ℝ) ^ j)
  have eS : ∫ xs, ∑ i : Fin (j + 1), ((-1 : ℝ) ^ (i : ℕ)) • C.pieceA ω j i xs k y
        ∂(Measure.pi fun _ : Fin (j + 1) => C.vol) =
      ∑ i : Fin (j + 1), ((-1 : ℝ) ^ (i : ℕ)) •
        (∫ xs, C.pieceA ω j i xs k y ∂(Measure.pi fun _ : Fin (j + 1) => C.vol)) := by
    rw [integral_finsetSum _ fun i _ => iAs i]
    exact Finset.sum_congr rfl fun i _ => integral_smul _ _
  calc (∫ xs, (C.termK j xs ω).d k y ∂(Measure.pi fun _ : Fin (j + 1) => C.vol)) +
        (∫ xs, C.termK j xs ω.d k y ∂(Measure.pi fun _ : Fin (j + 1) => C.vol))
      = ∫ xs, ((C.termK j xs ω).d k y + C.termK j xs ω.d k y)
          ∂(Measure.pi fun _ : Fin (j + 1) => C.vol) :=
        (integral_add (C.integrable_d_termK j hω k y)
          (C.integrable_termK j (TForm.smooth_d hω) k y)).symm
    _ = ∫ xs, (C.pieceB ω j xs k y +
          ∑ i : Fin (j + 1), ((-1 : ℝ) ^ (i : ℕ)) • C.pieceA ω j i xs k y -
          ((-1 : ℝ) ^ j) • C.termE j xs ω k y) ∂(Measure.pi fun _ : Fin (j + 1) => C.vol) :=
        integral_congr_ae (Eventually.of_forall hpt)
    _ = (∫ xs, (C.pieceB ω j xs k y +
          ∑ i : Fin (j + 1), ((-1 : ℝ) ^ (i : ℕ)) • C.pieceA ω j i xs k y)
            ∂(Measure.pi fun _ : Fin (j + 1) => C.vol)) -
          ∫ xs, ((-1 : ℝ) ^ j) • C.termE j xs ω k y
            ∂(Measure.pi fun _ : Fin (j + 1) => C.vol) :=
        integral_sub (iB.add iS) iE
    _ = _ := by
        rw [integral_add iB iS, eS, integral_smul]

theorem Kloc_homotopy' (hω : ω.IsTest) : (C.Kloc ω).d + C.Kloc ω.d = ω - C.Eloc ω := by
  have hs : ω.Smooth := fun k => (hω k).1
  rw [C.d_Kloc hω]
  funext k y
  have h1 : ∀ j ∈ Finset.range (Module.finrank ℝ V + 1),
      ((-1 : ℝ) ^ j) •
          (∫ xs, (C.termK j xs ω).d k y ∂(Measure.pi fun _ : Fin (j + 1) => C.vol)) +
        ((-1 : ℝ) ^ j) •
          (∫ xs, C.termK j xs ω.d k y ∂(Measure.pi fun _ : Fin (j + 1) => C.vol)) =
      ((-1 : ℝ) ^ j) •
          (∫ xs, C.pieceB ω j xs k y ∂(Measure.pi fun _ : Fin (j + 1) => C.vol)) +
        ((-1 : ℝ) ^ j) •
          (∫ xs, C.pieceA ω j 0 xs k y ∂(Measure.pi fun _ : Fin (j + 1) => C.vol)) -
        ∫ xs, C.termE j xs ω k y ∂(Measure.pi fun _ : Fin (j + 1) => C.vol) :=
    fun j _ => step_wf j _ _ _ _
      (fun i => ∫ xs, C.pieceA ω j i xs k y ∂(Measure.pi fun _ : Fin (j + 1) => C.vol))
      (C.integral_termK_d_add j hs k y) (fun l => C.integral_pieceA_succ j l hs k y)
  have h2 := telescope_wf (Module.finrank ℝ V)
    (fun j => ∫ xs, C.pieceB ω j xs k y ∂(Measure.pi fun _ : Fin (j + 1) => C.vol))
    (fun j => ∫ xs, C.termE j xs ω k y ∂(Measure.pi fun _ : Fin (j + 1) => C.vol))
    (fun j => ∫ xs, C.pieceA ω j 0 xs k y ∂(Measure.pi fun _ : Fin (j + 1) => C.vol)) (ω k y)
    (C.integral_pieceA_zero_zero k y) (fun j => C.integral_pieceA_succ_zero j hs k y)
    (C.integral_pieceB_top k y)
  calc ((fun k y => ∑ j ∈ Finset.range (Module.finrank ℝ V + 1), ((-1 : ℝ) ^ j) •
          ∫ xs, (C.termK j xs ω).d k y ∂(Measure.pi fun _ : Fin (j + 1) => C.vol)) +
          C.Kloc ω.d) k y
      = ∑ j ∈ Finset.range (Module.finrank ℝ V + 1),
          (((-1 : ℝ) ^ j) •
            (∫ xs, (C.termK j xs ω).d k y ∂(Measure.pi fun _ : Fin (j + 1) => C.vol)) +
          ((-1 : ℝ) ^ j) •
            (∫ xs, C.termK j xs ω.d k y ∂(Measure.pi fun _ : Fin (j + 1) => C.vol))) := by
        rw [Finset.sum_add_distrib]
        rfl
    _ = ∑ j ∈ Finset.range (Module.finrank ℝ V + 1),
          (((-1 : ℝ) ^ j) •
            (∫ xs, C.pieceB ω j xs k y ∂(Measure.pi fun _ : Fin (j + 1) => C.vol)) +
          ((-1 : ℝ) ^ j) •
            (∫ xs, C.pieceA ω j 0 xs k y ∂(Measure.pi fun _ : Fin (j + 1) => C.vol)) -
          ∫ xs, C.termE j xs ω k y ∂(Measure.pi fun _ : Fin (j + 1) => C.vol)) :=
        Finset.sum_congr rfl h1
    _ = ω k y - ∑ j ∈ Finset.range (Module.finrank ℝ V + 1),
          ∫ xs, C.termE j xs ω k y ∂(Measure.pi fun _ : Fin (j + 1) => C.vol) := h2
    _ = (ω - C.Eloc ω) k y := rfl

omit [MeasurableSpace V] [BorelSpace V] in
theorem isTest_d_wf {ω : TForm V} (hω : ω.IsTest) : ω.d.IsTest := by
  intro k
  cases k with
  | zero =>
    refine ⟨?_, HasCompactSupport.zero⟩
    show ContDiff ℝ _ fun _ : V => (0 : Alt V 0)
    exact contDiff_const
  | succ k =>
    have h1 := (contDiff_infty_iff_fderiv.1 (hω k).1).2
    refine ⟨?_, ?_⟩
    · show ContDiff ℝ _ fun A =>
        ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ V ℂ (fderiv ℝ (ω k) A)
      exact (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ V ℂ).contDiff.comp h1
    · show HasCompactSupport fun A =>
        ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ V ℂ (fderiv ℝ (ω k) A)
      exact ((hω k).2.fderiv (𝕜 := ℝ)).comp_left (map_zero _)

theorem avgHom_zero_wf (x : V) : C.avgHom x (0 : TForm V) = 0 := by
  have h0 := C.avgHom_smul' x 0 0
  have e1 : (0 : ℝ) • (0 : TForm V) = 0 := by
    funext k y
    exact zero_smul ℝ ((0 : TForm V) k y)
  have e2 : (0 : ℝ) • C.avgHom x 0 = 0 := by
    funext k y
    exact zero_smul ℝ (C.avgHom x 0 k y)
  rw [e1, e2] at h0
  exact h0

theorem chain_zero_wf (j : ℕ) (xs : Fin (j + 1) → V) : C.chain j xs (0 : TForm V) = 0 := by
  induction j with
  | zero => exact C.avgHom_zero_wf (xs 0)
  | succ j ih =>
    show C.avgHom (xs (Fin.last (j + 1))) (C.chain j (Fin.init xs) 0) = 0
    rw [ih]
    exact C.avgHom_zero_wf _

theorem Kloc_zero_wf : C.Kloc (0 : TForm V) = 0 := by
  funext k y
  have h : ∀ j, (fun xs : Fin (j + 1) → V => C.termK j xs 0 k y) = fun _ => (0 : Alt V k) := by
    intro j
    funext xs
    show TForm.smulFun (C.tauW (xs 0)) (C.wedges j xs (C.chain j xs 0)) k y = 0
    rw [C.chain_zero_wf, C.wedges_eq, TForm.wedgeList_zero_wa, TForm.smulFun_zero_wa]
    try rfl
  show ∑ j ∈ Finset.range (Module.finrank ℝ V + 1), ((-1 : ℝ) ^ j) •
    ∫ xs, C.termK j xs 0 k y ∂(Measure.pi fun _ : Fin (j + 1) => C.vol) = 0
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [h j, integral_zero]
  exact smul_zero (A := Alt V k) ((-1 : ℝ) ^ j)

theorem chain_add_constForm_wf (j : ℕ) (xs : Fin (j + 1) → V) (η : TForm V) (c : ℂ) :
    C.chain j xs (η + constForm c) = C.chain j xs η := by
  induction j with
  | zero => exact C.avgHom_add_constForm (xs 0) c η
  | succ j ih =>
    show C.avgHom (xs (Fin.last (j + 1))) (C.chain j (Fin.init xs) (η + constForm c)) =
      C.avgHom (xs (Fin.last (j + 1))) (C.chain j (Fin.init xs) η)
    rw [ih]

theorem Kloc_add_constForm_wf (η : TForm V) (c : ℂ) :
    C.Kloc (η + constForm c) = C.Kloc η := by
  funext k y
  show ∑ j ∈ Finset.range (Module.finrank ℝ V + 1), ((-1 : ℝ) ^ j) •
      ∫ xs, TForm.smulFun (C.tauW (xs 0)) (C.wedges j xs (C.chain j xs (η + constForm c))) k y
        ∂(Measure.pi fun _ : Fin (j + 1) => C.vol) =
    ∑ j ∈ Finset.range (Module.finrank ℝ V + 1), ((-1 : ℝ) ^ j) •
      ∫ xs, TForm.smulFun (C.tauW (xs 0)) (C.wedges j xs (C.chain j xs η)) k y
        ∂(Measure.pi fun _ : Fin (j + 1) => C.vol)
  simp only [C.chain_add_constForm_wf]

omit [MeasurableSpace V] [BorelSpace V] in
theorem evalZero_d_add_constForm_wf (η : TForm V) (c : ℂ) (u : V) :
    evalZero ((η.d + constForm c : TForm V) 0 u) = c := by
  show (0 : ℂ) + c = c
  exact zero_add c

omit [MeasurableSpace V] [BorelSpace V] in
theorem constForm_apply_zero_wf (k : ℕ) (y : V) : (constForm (0 : ℂ) : TForm V) k y = 0 := by
  cases k with
  | zero =>
    ext v
    rfl
  | succ k => rfl

theorem epsAt_d_add_constForm_wf (x : V) (η : TForm V) (c : ℂ) :
    C.epsAt x (η.d + constForm c) = c := by
  show ∫ u, C.tauW x u • evalZero ((η.d + constForm c : TForm V) 0 u) ∂C.vol = c
  simp only [evalZero_d_add_constForm_wf]
  rw [integral_smul_const, C.integral_tauW_right, one_smul]

theorem epsAt_d_wf (x : V) (η : TForm V) : C.epsAt x η.d = 0 := by
  show ∫ u, C.tauW x u • (0 : ℂ) ∂C.vol = 0
  simp

theorem Eloc_d_add_constForm_wf (η : TForm V) (c : ℂ) :
    C.Eloc (η.d + constForm c) = C.Eloc η.d + constForm c := by
  funext k y
  have hS : ∀ j ∈ Finset.range (Module.finrank ℝ V),
      ∫ xs, C.termE (j + 1) xs (η.d + constForm c) k y
        ∂(Measure.pi fun _ : Fin (j + 1 + 1) => C.vol) =
      ∫ xs, C.termE (j + 1) xs η.d k y ∂(Measure.pi fun _ : Fin (j + 1 + 1) => C.vol) := by
    intro j _
    have e : ∀ xs : Fin (j + 1 + 1) → V,
        C.termE (j + 1) xs (η.d + constForm c) = C.termE (j + 1) xs η.d := by
      intro xs
      show TForm.smulFun (C.tauW (xs 0)) (C.wedges (j + 1) xs
          (constForm (C.epsAt (xs (Fin.last (j + 1)))
            (C.chain j (Fin.init xs) (η.d + constForm c))))) =
        TForm.smulFun (C.tauW (xs 0)) (C.wedges (j + 1) xs
          (constForm (C.epsAt (xs (Fin.last (j + 1))) (C.chain j (Fin.init xs) η.d))))
      rw [C.chain_add_constForm_wf]
    simp only [e]
  have h1 : ∫ xs, C.termE 0 xs (η.d + constForm c) k y
      ∂(Measure.pi fun _ : Fin (0 + 1) => C.vol) = constForm c k y := by
    have e : ∀ xs : Fin (0 + 1) → V, C.termE 0 xs (η.d + constForm c) k y =
        C.tauW (xs 0) y • (constForm c : TForm V) k y := by
      intro xs
      show C.tauW (xs 0) y • (constForm (C.epsAt (xs 0) (η.d + constForm c)) : TForm V) k y = _
      rw [C.epsAt_d_add_constForm_wf]
    simp only [e]
    refine (C.integral_pi_one (fun a => C.tauW a y • (constForm c : TForm V) k y)).trans ?_
    rw [integral_smul_const, C.integral_tauW_left, one_smul]
  have h2 : ∫ xs, C.termE 0 xs η.d k y ∂(Measure.pi fun _ : Fin (0 + 1) => C.vol) = 0 := by
    have e : (fun xs : Fin (0 + 1) → V => C.termE 0 xs η.d k y) = fun _ => (0 : Alt V k) := by
      funext xs
      show C.tauW (xs 0) y • (constForm (C.epsAt (xs 0) η.d) : TForm V) k y = 0
      rw [C.epsAt_d_wf, constForm_apply_zero_wf]
      exact smul_zero (A := Alt V k) (C.tauW (xs 0) y)
    rw [e, integral_zero]
  show ∑ j ∈ Finset.range (Module.finrank ℝ V + 1),
      ∫ xs, C.termE j xs (η.d + constForm c) k y ∂(Measure.pi fun _ : Fin (j + 1) => C.vol) =
    ∑ j ∈ Finset.range (Module.finrank ℝ V + 1),
      ∫ xs, C.termE j xs η.d k y ∂(Measure.pi fun _ : Fin (j + 1) => C.vol) + constForm c k y
  rw [Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_congr rfl hS, h1, h2]
  exact add_zero_mid_wf _ _

theorem Eloc_d_wf {ω : TForm V} (hω : ω.IsTest) : C.Eloc ω.d = (C.Eloc ω).d := by
  have hs : ω.Smooth := fun k => (hω k).1
  have hK : (C.Kloc ω).Smooth := fun k => (C.isTest_Kloc' hω k).1
  have hKd : (C.Kloc ω.d).Smooth := fun k => (C.isTest_Kloc' (isTest_d_wf hω) k).1
  have hE : (C.Eloc ω).Smooth := fun k => (C.isTest_Eloc' hω k).1
  have h1 := C.Kloc_homotopy' (isTest_d_wf hω)
  rw [TForm.d_d hs, C.Kloc_zero_wf] at h1
  have h2 := congrArg TForm.d (C.Kloc_homotopy' hω)
  rw [TForm.d_add (TForm.smooth_d hK) hKd, TForm.d_d hK, TForm.d_sub hs hE] at h2
  exact cancel_wf _ _ _ _ h1 h2

theorem Jaug_homotopy' (c : ℂ) {ω : TForm V} (hω : ω.IsTest) :
    C.Jaug (daug (c, ω)) + daug (C.Jaug (c, ω)) = (c, ω) := by
  have hK : (C.Kloc ω).Smooth := fun k => (C.isTest_Kloc' hω k).1
  have hE : (C.Eloc ω).Smooth := fun k => (C.isTest_Eloc' hω k).1
  have hR : (C.radialAt 0 (C.Eloc ω)).Smooth := C.smooth_radialAt 0 _ hE
  have hEd : C.Eloc (ω.d + constForm c) = (C.Eloc ω).d + constForm c := by
    rw [C.Eloc_d_add_constForm_wf, C.Eloc_d_wf hω]
  refine Prod.ext ?_ ?_
  · show evalZero (C.Eloc (ω.d + constForm c) 0 0) + 0 = c
    rw [hEd, add_zero]
    exact evalZero_d_add_constForm_wf _ c 0
  · show C.Kloc (ω.d + constForm c) + C.radialAt 0 (C.Eloc (ω.d + constForm c)) +
        ((C.Kloc ω + C.radialAt 0 (C.Eloc ω)).d + constForm (evalZero (C.Eloc ω 0 0))) = ω
    rw [C.Kloc_add_constForm_wf, hEd, C.radialAt_add_constForm, TForm.d_add hK hR]
    exact assemble_wf _ _ _ _ _ _ _ (C.Kloc_homotopy' hω) (C.radialAt_homotopy 0 _ hE)

end Chart

end Bost.Lafforgue
