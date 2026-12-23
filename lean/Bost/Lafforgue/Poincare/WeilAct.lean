module

public import Bost.Lafforgue.Poincare.WeilSmooth

@[expose] public section

open Set Filter Topology MeasureTheory

namespace Bost.Lafforgue

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ V] in
theorem wedge1_compContinuousLinearMap (a : V →L[ℝ] ℝ) {k : ℕ} (η : Alt V k) (L : V →L[ℝ] V) :
    (wedge1 a η).compContinuousLinearMap L = wedge1 (a.comp L) (η.compContinuousLinearMap L) := by
  ext v
  simp only [wedge1, ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ContinuousAlternatingMap.alternatizeUncurryFin_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply, ContinuousAlternatingMap.smul_apply, Function.comp_apply]
  rfl

variable [MeasurableSpace V] [BorelSpace V]
  {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]

namespace TForm

omit [MeasurableSpace V] [BorelSpace V] [TopologicalSpace Q] in
theorem act_apply (g : Q) (ω : TForm V) (k : ℕ) (y : V) :
    TForm.act g ω k y =
      (ω k (g⁻¹ • y)).compContinuousLinearMap (fderiv ℝ (fun A : V => g⁻¹ • A) y) := rfl

omit [MeasurableSpace V] [BorelSpace V] [TopologicalSpace Q] in
theorem act_smulFun (g : Q) (f : V → ℝ) (ω : TForm V) :
    TForm.act g (TForm.smulFun f ω) = TForm.smulFun (fun y => f (g⁻¹ • y)) (TForm.act g ω) := by
  funext k y
  ext v
  simp [act_apply, TForm.smulFun]

omit [MeasurableSpace V] [BorelSpace V] [TopologicalSpace Q] in
theorem act_wedge (g : Q) (α : V → V →L[ℝ] ℝ) (ω : TForm V) :
    TForm.act g (TForm.wedge α ω) =
      TForm.wedge (fun y => (α (g⁻¹ • y)).comp (fderiv ℝ (fun A : V => g⁻¹ • A) y))
        (TForm.act g ω) := by
  funext k y
  cases k with
  | zero =>
    ext v
    simp [act_apply, TForm.wedge]
  | succ k =>
    simp only [act_apply, TForm.wedge]
    exact wedge1_compContinuousLinearMap _ _ _

omit [MeasurableSpace V] [BorelSpace V] [TopologicalSpace Q] in
theorem act_constForm (g : Q) (c : ℂ) : TForm.act g (constForm (V := V) c) = constForm c := by
  funext k y
  cases k with
  | zero =>
    ext v
    simp [act_apply, constForm]
  | succ k =>
    ext v
    simp [act_apply, constForm]

end TForm

namespace Chart

variable (C : Chart V Q)

instance sigmaFinite_vol : SigmaFinite C.vol := by
  unfold vol
  infer_instance

omit [MeasurableSpace V] [BorelSpace V] in
include C in
theorem differentiable_smul (g : Q) : Differentiable ℝ fun A : V => g • A :=
  (C.contDiff_smul g).differentiable (by simp)

omit [MeasurableSpace V] [BorelSpace V] in
include C in
theorem fderiv_smul_comp_inv (g : Q) (y : V) :
    (fderiv ℝ (fun A : V => g • A) (g⁻¹ • y)).comp (fderiv ℝ (fun A : V => g⁻¹ • A) y) =
      ContinuousLinearMap.id ℝ V := by
  have h := ((C.differentiable_smul g) (g⁻¹ • y)).hasFDerivAt.comp y
    ((C.differentiable_smul g⁻¹) y).hasFDerivAt
  have hid : ((fun A : V => g • A) ∘ fun A : V => g⁻¹ • A) = id := by
    funext A
    simp
  rw [hid] at h
  exact h.unique (hasFDerivAt_id y)

omit [MeasurableSpace V] [BorelSpace V] in
include C in
theorem fderiv_inv_comp_smul (g : Q) (y : V) :
    (fderiv ℝ (fun A : V => g⁻¹ • A) y).comp (fderiv ℝ (fun A : V => g • A) (g⁻¹ • y)) =
      ContinuousLinearMap.id ℝ V := by
  have h := ((C.differentiable_smul g⁻¹) (g • g⁻¹ • y)).hasFDerivAt.comp (g⁻¹ • y)
    ((C.differentiable_smul g) (g⁻¹ • y)).hasFDerivAt
  have hid : ((fun A : V => g⁻¹ • A) ∘ fun A : V => g • A) = id := by
    funext A
    simp
  rw [hid] at h
  have h2 := h.unique (hasFDerivAt_id (g⁻¹ • y))
  simpa using h2

include C in
noncomputable def actCLE (g : Q) (y : V) : V ≃L[ℝ] V :=
  ContinuousLinearEquiv.equivOfInverse (fderiv ℝ (fun A : V => g • A) (g⁻¹ • y))
    (fderiv ℝ (fun A : V => g⁻¹ • A) y)
    (fun v => by
      have := congrArg (fun L : V →L[ℝ] V => L v) (C.fderiv_inv_comp_smul g y)
      simpa using this)
    (fun v => by
      have := congrArg (fun L : V →L[ℝ] V => L v) (C.fderiv_smul_comp_inv g y)
      simpa using this)

noncomputable def actAlt (g : Q) (y : V) (k : ℕ) : Alt V k ≃L[ℝ] Alt V k :=
  (C.actCLE g y).continuousAlternatingMapCongrLeft

omit [MeasurableSpace V] [BorelSpace V] in
theorem act_eq_actAlt (g : Q) (ω : TForm V) (k : ℕ) (y : V) :
    TForm.act g ω k y = C.actAlt g y k (ω k (g⁻¹ • y)) := rfl

include C in
noncomputable def smulHomeo (g : Q) : V ≃ₜ V where
  toFun A := g • A
  invFun A := g⁻¹ • A
  left_inv A := by simp
  right_inv A := by simp
  continuous_toFun := (C.differentiable_smul g).continuous
  continuous_invFun := (C.differentiable_smul g⁻¹).continuous

noncomputable def smulMeas (g : Q) : V ≃ᵐ V := (C.smulHomeo g).toMeasurableEquiv

theorem integral_smul_vol {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (g : Q)
    (F : V → E) : ∫ u, F (g • u) ∂C.vol = ∫ u, F u ∂C.vol :=
  (C.measurePreserving_smul g).integral_comp (C.smulMeas g).measurableEmbedding F

theorem integral_smul_pi {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (g : Q) (j : ℕ)
    (F : (Fin j → V) → E) :
    ∫ xs, F (fun i => g • xs i) ∂(Measure.pi fun _ : Fin j => C.vol) =
      ∫ xs, F xs ∂(Measure.pi fun _ : Fin j => C.vol) := by
  have hmp : MeasurePreserving (fun (xs : Fin j → V) (i : Fin j) => g • xs i)
      (Measure.pi fun _ : Fin j => C.vol) (Measure.pi fun _ : Fin j => C.vol) :=
    measurePreserving_pi _ _ fun _ => C.measurePreserving_smul g
  exact hmp.integral_comp (MeasurableEquiv.piCongrRight fun _ => C.smulMeas g).measurableEmbedding F

omit [MeasurableSpace V] [BorelSpace V] in
theorem bumpR_smul (g : Q) (x y : V) : C.bumpR (g • x) (g • y) = C.bumpR x y := by
  simp [bumpR, C.dist_smul]

theorem tauW_smul (g : Q) (x y : V) : C.tauW (g • x) (g • y) = C.tauW x y := by
  simp [tauW, C.bumpR_smul]

theorem tauW_smul_left (g : Q) (x y : V) : C.tauW (g • x) y = C.tauW x (g⁻¹ • y) := by
  conv_lhs => rw [show y = g • (g⁻¹ • y) by simp]
  exact C.tauW_smul g x _

theorem act_dtau (g : Q) (x y : V) :
    (C.dtau x (g⁻¹ • y)).comp (fderiv ℝ (fun A : V => g⁻¹ • A) y) = C.dtau (g • x) y := by
  have hτ : Differentiable ℝ (C.tauW x) := by
    have h := (C.contDiff_tauW'.comp (contDiff_const.prodMk contDiff_id :
      ContDiff ℝ (⊤ : ℕ∞) fun y : V => (x, y))).differentiable (by simp)
    exact h
  have hfun : C.tauW (g • x) = C.tauW x ∘ fun A : V => g⁻¹ • A := by
    funext A
    simp [C.tauW_smul_left]
  simp only [dtau]
  rw [hfun, fderiv_comp y (hτ _) (C.differentiable_smul g⁻¹ y)]

theorem act_dtau_fun (g : Q) (x : V) :
    (fun y => (C.dtau x (g⁻¹ • y)).comp (fderiv ℝ (fun A : V => g⁻¹ • A) y)) = C.dtau (g • x) := by
  funext y
  exact C.act_dtau g x y

theorem epsAt_act (g : Q) (x : V) (ω : TForm V) :
    C.epsAt (g • x) (TForm.act g ω) = C.epsAt x ω := by
  simp only [epsAt]
  have h : ∀ u : V, C.tauW (g • x) u • evalZero (TForm.act g ω 0 u) =
      (fun u => C.tauW x u • evalZero (ω 0 u)) (g⁻¹ • u) := by
    intro u
    simp only [C.tauW_smul_left, TForm.act_apply, evalZero,
      ContinuousAlternatingMap.compContinuousLinearMap_apply]
    congr 2
    funext i
    exact i.elim0
  simp_rw [h]
  exact C.integral_smul_vol g⁻¹ (fun u => C.tauW x u • evalZero (ω 0 u))

theorem act_avgHom (g : Q) (x : V) (ω : TForm V) :
    TForm.act g (C.avgHom x ω) = C.avgHom (g • x) (TForm.act g ω) := by
  funext k y
  rw [C.act_eq_actAlt]
  simp only [avgHom]
  rw [← ContinuousLinearEquiv.integral_comp_comm]
  have h : ∀ u : V, C.actAlt g y k (C.tauW x u • C.radialAt u ω k (g⁻¹ • y)) =
      (fun u => C.tauW (g • x) u • C.radialAt u (TForm.act g ω) k y) (g • u) := by
    intro u
    rw [map_smul, ← C.act_eq_actAlt, C.act_radialAt]
    show _ = C.tauW (g • x) (g • u) • _
    rw [C.tauW_smul]
  simp_rw [h]
  exact C.integral_smul_vol g (fun u => C.tauW (g • x) u • C.radialAt u (TForm.act g ω) k y)

theorem act_chain' (g : Q) (m : ℕ) (xs : Fin m → V) (ω : TForm V) :
    TForm.act g (C.chain' m xs ω) = C.chain' m (fun i => g • xs i) (TForm.act g ω) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    show TForm.act g (C.avgHom (xs (Fin.last m)) (C.chain' m (Fin.init xs) ω)) =
      C.avgHom (g • xs (Fin.last m)) (C.chain' m (Fin.init fun i => g • xs i) (TForm.act g ω))
    rw [C.act_avgHom, ih]
    rfl

theorem act_wedges (g : Q) (j : ℕ) (xs : Fin (j + 1) → V) (η : TForm V) :
    TForm.act g (C.wedges j xs η) = C.wedges j (fun i => g • xs i) (TForm.act g η) := by
  induction j generalizing η with
  | zero => rfl
  | succ j ih =>
    show TForm.act g (C.wedges j (Fin.init xs) (TForm.wedge (C.dtau (xs (Fin.last (j + 1)))) η)) =
      C.wedges j (Fin.init fun i => g • xs i)
        (TForm.wedge (C.dtau (g • xs (Fin.last (j + 1)))) (TForm.act g η))
    rw [ih, TForm.act_wedge, C.act_dtau_fun]
    rfl

theorem act_termK (g : Q) (j : ℕ) (xs : Fin (j + 1) → V) (ω : TForm V) :
    TForm.act g (C.termK j xs ω) = C.termK j (fun i => g • xs i) (TForm.act g ω) := by
  simp only [termK]
  rw [TForm.act_smulFun, C.act_wedges, C.chain_eq, C.chain_eq, C.act_chain']
  congr 1
  funext y
  simp [C.tauW_smul_left]

theorem act_termE (g : Q) (j : ℕ) (xs : Fin (j + 1) → V) (ω : TForm V) :
    TForm.act g (C.termE j xs ω) = C.termE j (fun i => g • xs i) (TForm.act g ω) := by
  have hτ : (fun y => C.tauW (xs 0) (g⁻¹ • y)) = C.tauW (g • xs 0) := by
    funext y
    simp [C.tauW_smul_left]
  cases j with
  | zero =>
    show TForm.act g (TForm.smulFun (C.tauW (xs 0)) (constForm (C.epsAt (xs 0) ω))) =
      TForm.smulFun (C.tauW (g • xs 0)) (constForm (C.epsAt (g • xs 0) (TForm.act g ω)))
    rw [TForm.act_smulFun, TForm.act_constForm, C.epsAt_act, hτ]
  | succ j =>
    show TForm.act g (TForm.smulFun (C.tauW (xs 0)) (C.wedges (j + 1) xs
        (constForm (C.epsAt (xs (Fin.last (j + 1))) (C.chain j (Fin.init xs) ω))))) =
      TForm.smulFun (C.tauW (g • xs 0)) (C.wedges (j + 1) (fun i => g • xs i)
        (constForm (C.epsAt (g • xs (Fin.last (j + 1)))
          (C.chain j (Fin.init fun i => g • xs i) (TForm.act g ω)))))
    rw [TForm.act_smulFun, C.act_wedges, TForm.act_constForm, hτ, C.chain_eq, C.chain_eq,
      show (Fin.init fun i => g • xs i) = fun i => g • Fin.init xs i from rfl,
      ← C.act_chain', C.epsAt_act]

theorem act_Kloc' (g : Q) (ω : TForm V) : TForm.act g (C.Kloc ω) = C.Kloc (TForm.act g ω) := by
  funext k y
  rw [C.act_eq_actAlt]
  simp only [Kloc, map_sum, map_smul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← ContinuousLinearEquiv.integral_comp_comm]
  congr 1
  have h : ∀ xs : Fin (j + 1) → V, C.actAlt g y k (C.termK j xs ω k (g⁻¹ • y)) =
      (fun xs : Fin (j + 1) → V => C.termK j xs (TForm.act g ω) k y) (fun i => g • xs i) := by
    intro xs
    rw [← C.act_eq_actAlt, C.act_termK]
  simp_rw [h]
  exact C.integral_smul_pi g (j + 1) (fun xs => C.termK j xs (TForm.act g ω) k y)

theorem act_Eloc' (g : Q) (ω : TForm V) : TForm.act g (C.Eloc ω) = C.Eloc (TForm.act g ω) := by
  funext k y
  rw [C.act_eq_actAlt]
  simp only [Eloc, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← ContinuousLinearEquiv.integral_comp_comm]
  have h : ∀ xs : Fin (j + 1) → V, C.actAlt g y k (C.termE j xs ω k (g⁻¹ • y)) =
      (fun xs : Fin (j + 1) → V => C.termE j xs (TForm.act g ω) k y) (fun i => g • xs i) := by
    intro xs
    rw [← C.act_eq_actAlt, C.act_termE]
  simp_rw [h]
  exact C.integral_smul_pi g (j + 1) (fun xs => C.termE j xs (TForm.act g ω) k y)

end Chart

end Bost.Lafforgue
