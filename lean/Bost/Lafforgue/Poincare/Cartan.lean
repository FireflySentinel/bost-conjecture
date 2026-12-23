module

public import Bost.Lafforgue.Poincare.Geom
public import Bost.Lafforgue.Poincare.CartanCalc

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace Bost.Lafforgue

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]

def TForm.Smooth (ω : TForm V) : Prop := ∀ k, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (ω k)

theorem TForm.Smooth.d {ω : TForm V} (hω : ω.Smooth) : ω.d.Smooth := by
  intro k
  cases k with
  | zero => exact contDiff_const
  | succ k =>
    exact (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ V ℂ).contDiff.comp
      ((hω k).fderiv_right (m := ((⊤ : ℕ∞) : WithTop ℕ∞)) (by simp))

namespace Chart

open CartanCalc ContinuousAlternatingMap

variable (C : Chart V Q)

theorem tform_d_zero (ω : TForm V) : ω.d 0 = 0 := rfl

theorem tform_d_succ (ω : TForm V) (k : ℕ) : ω.d (k + 1) = extDeriv (ω k) := rfl

theorem constForm_zero' (c : ℂ) :
    (constForm c : TForm V) 0 = fun _ => constOfIsEmpty ℝ V (Fin 0) c := rfl

theorem constForm_succ' (c : ℂ) (k : ℕ) : (constForm c : TForm V) (k + 1) = 0 := rfl

omit [FiniteDimensional ℝ V] in
theorem constOfIsEmpty_evalZero (a : Alt V 0) : constOfIsEmpty ℝ V (Fin 0) (evalZero a) = a := by
  ext v
  simp only [constOfIsEmpty_apply, evalZero]
  exact congrArg a (Subsingleton.elim _ _)

theorem frmT_unfrm (f : V → Lam V) : C.frmT (C.unfrm f) = f := by
  funext A
  change WithLp.toLp 2 (fun k : Fin (Module.finrank ℝ V + 1) => C.frm (C.unfrm f k) A) = f A
  conv_rhs => rw [← WithLp.toLp_ofLp (p := 2) (f A)]
  congr 1
  funext k
  simp only [frm, unfrm, k.isLt, ↓reduceDIte]
  rw [cclm_comp, ContinuousLinearEquiv.coe_comp_coe_symm, cclm_id, LinearEquiv.apply_symm_apply]

theorem unfrm_frmT (ω : TForm V) : C.unfrm (C.frmT ω) = ω := by
  funext k A
  by_cases hk : k < Module.finrank ℝ V + 1
  · simp only [unfrm, hk, ↓reduceDIte, frmT, frm, WithLp.ofLp_toLp, LinearEquiv.symm_apply_apply]
    rw [cclm_comp, ContinuousLinearEquiv.coe_symm_comp_coe, cclm_id]
  · simp only [unfrm, hk, ↓reduceDIte]
    ext v
    have hv : ¬LinearIndependent ℝ v := fun h => by
      have := h.fintype_card_le_finrank
      simp only [Fintype.card_fin] at this
      omega
    exact ((ω k A).toAlternatingMap.map_linearDependent v hv).symm

theorem geod_eq (u : V) (t : ℝ) (y : V) :
    C.geod u t y = C.sec u • (t • ((C.sec u)⁻¹ • y)) := by
  have h := C.smul_geod (C.sec u) 0 t ((C.sec u)⁻¹ • y)
  rw [C.sec_smul_zero, smul_inv_smul, C.geod_zero_left] at h
  exact h.symm

theorem geod_at_zero (u y : V) : C.geod u 0 y = u := by
  rw [C.geod_eq, zero_smul, C.sec_smul_zero]

theorem geod_at_one (u y : V) : C.geod u 1 y = y := by
  rw [C.geod_eq, one_smul, smul_inv_smul]

noncomputable def geodC (u : V) (q : ℝ × V) : V := C.geod u q.1 q.2

noncomputable def pbF (f : ℝ × V → V) (ω : TForm V) (m : ℕ) (q : ℝ × V) :
    (ℝ × V) [⋀^Fin m]→L[ℝ] ℂ :=
  (ω m (f q)).compContinuousLinearMap (fderiv ℝ f q)

theorem contDiff_geodC (u : V) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (C.geodC u) :=
  C.contDiff_geod.comp (contDiff_const.prodMk contDiff_id)

theorem fderiv_geodC (u : V) (q : ℝ × V) :
    fderiv ℝ (C.geodC u) q =
      (fderiv ℝ (fun p : V × ℝ × V => C.geod p.1 p.2.1 p.2.2) (u, q)).comp
        (ContinuousLinearMap.inr ℝ V (ℝ × V)) := by
  have hg := ((C.contDiff_geod.differentiable (by simp)) (u, q)).hasFDerivAt
  exact (hg.comp q (hasFDerivAt_prodMk_right u q)).fderiv

theorem hasFDerivAt_geodC (u : V) (q : ℝ × V) :
    HasFDerivAt (C.geodC u) (fderiv ℝ (C.geodC u) q) q :=
  ((C.contDiff_geodC u).differentiable (by simp) q).hasFDerivAt

theorem fderiv_geod_t (u x : V) (t : ℝ) :
    fderiv ℝ (fun s => C.geod u s x) t 1 = fderiv ℝ (C.geodC u) (t, x) ((1 : ℝ), (0 : V)) := by
  have h0 := (C.hasFDerivAt_geodC u (t, x)).comp t (hasFDerivAt_prodMk_left (𝕜 := ℝ) t x)
  have h : HasFDerivAt (fun s => C.geod u s x)
      ((fderiv ℝ (C.geodC u) (t, x)).comp (ContinuousLinearMap.inl ℝ ℝ V)) t := h0
  rw [h.fderiv]
  rfl

theorem fderiv_geod_y (u x : V) (t : ℝ) :
    fderiv ℝ (fun y => C.geod u t y) x =
      (fderiv ℝ (C.geodC u) (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ V) := by
  have h0 := (C.hasFDerivAt_geodC u (t, x)).comp x (hasFDerivAt_prodMk_right (𝕜 := ℝ) t x)
  have h : HasFDerivAt (fun y => C.geod u t y)
      ((fderiv ℝ (C.geodC u) (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ V)) x := h0
  exact h.fderiv

theorem radialAt_eq_cylK (u : V) (ω : TForm V) (k : ℕ) :
    C.radialAt u ω k = cylK (pbF (C.geodC u) ω (k + 1)) := by
  funext x
  simp only [radialAt, cylK, cylL_apply, pbF, curryLeft_compContinuousLinearMap, cclm_comp]
  congr 1
  funext t
  rw [C.fderiv_geod_t, C.fderiv_geod_y]
  rfl

theorem contDiff_pbF {f : ℝ × V → V} (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) {ω : TForm V}
    (hω : ω.Smooth) (m : ℕ) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (pbF f ω m) :=
  contDiff_cclm ((hω m).comp hf) (hf.fderiv_right (m := ((⊤ : ℕ∞) : WithTop ℕ∞)) (by simp))

theorem pbF_d {f : ℝ × V → V} (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) {ω : TForm V}
    (hω : ω.Smooth) (m : ℕ) : extDeriv (pbF f ω m) = pbF f ω.d (m + 1) := by
  funext q
  exact extDeriv_pullback (((hω m).differentiable (by simp)) (f q)) hf.contDiffAt (by simp)

theorem pbF_one (u : V) (ω : TForm V) (m : ℕ) (x : V) :
    (pbF (C.geodC u) ω m (1, x)).compContinuousLinearMap (ContinuousLinearMap.inr ℝ ℝ V) =
      ω m x := by
  rw [pbF, cclm_comp, ← C.fderiv_geod_y]
  have h1 : (fun y => C.geod u 1 y) = id := funext fun y => C.geod_at_one u y
  have h2 : C.geodC u (1, x) = x := C.geod_at_one u x
  rw [h1, fderiv_id, h2, cclm_id]

theorem pbF_zero (u : V) (ω : TForm V) (m : ℕ) (x : V) :
    (pbF (C.geodC u) ω m (0, x)).compContinuousLinearMap (ContinuousLinearMap.inr ℝ ℝ V) =
      (ω m u).compContinuousLinearMap (0 : V →L[ℝ] V) := by
  rw [pbF, cclm_comp, ← C.fderiv_geod_y]
  have h1 : (fun y => C.geod u 0 y) = fun _ => u := funext fun y => C.geod_at_zero u y
  have h2 : C.geodC u (0, x) = u := C.geod_at_zero u x
  rw [h1, fderiv_const_apply, h2]

theorem radialAt_homotopy (u : V) (ω : TForm V) (hω : ω.Smooth) :
    (C.radialAt u ω).d + C.radialAt u ω.d = ω - constForm (evalZero (ω 0 u)) := by
  have hΦ := C.contDiff_geodC u
  funext k x
  cases k with
  | zero =>
    have h := cyl_formula0 (pbF (C.geodC u) ω 0) ((contDiff_pbF hΦ hω 0).of_le (by simp)) x
    rw [pbF_one, pbF_zero, pbF_d hΦ hω, cclm_zero_zero] at h
    simp only [Pi.add_apply, Pi.sub_apply, tform_d_zero, Pi.zero_apply, zero_add, constForm_zero']
    rw [C.radialAt_eq_cylK u ω.d 0, h]
    rfl
  | succ k =>
    have h := cyl_formula (pbF (C.geodC u) ω (k + 1))
      ((contDiff_pbF hΦ hω (k + 1)).of_le (by simp)) x
    rw [pbF_one, pbF_zero, cclm_zero_succ, sub_zero, pbF_d hΦ hω,
      ← C.radialAt_eq_cylK, ← C.radialAt_eq_cylK] at h
    simp only [Pi.add_apply, Pi.sub_apply, tform_d_succ, constForm_succ', Pi.zero_apply, sub_zero]
    exact h

theorem radialAt_joint (ω : TForm V) (k : ℕ) (u y : V) :
    C.radialAt u ω k y = ∫ t in (0 : ℝ)..1,
      (fun p : ℝ × (V × V) => cylL k ((ω (k + 1) (C.geod p.2.1 p.1 p.2.2)).compContinuousLinearMap
        ((fderiv ℝ (fun r : V × ℝ × V => C.geod r.1 r.2.1 r.2.2) (p.2.1, p.1, p.2.2)).comp
          (ContinuousLinearMap.inr ℝ V (ℝ × V))))) (t, (u, y)) := by
  rw [C.radialAt_eq_cylK]
  simp only [cylK, pbF, C.fderiv_geodC]
  rfl

theorem contDiff_radialAt_joint (ω : TForm V) (hω : ω.Smooth) (k : ℕ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun q : V × V => C.radialAt q.1 ω k q.2) := by
  have hr : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun p : ℝ × (V × V) => ((p.2.1, p.1, p.2.2) : V × ℝ × V)) :=
    contDiff_snd.fst.prodMk (contDiff_fst.prodMk contDiff_snd.snd)
  have hg := C.contDiff_geod
  have hG : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun p : ℝ × (V × V) => cylL k ((ω (k + 1) (C.geod p.2.1 p.1 p.2.2)).compContinuousLinearMap
        ((fderiv ℝ (fun r : V × ℝ × V => C.geod r.1 r.2.1 r.2.2) (p.2.1, p.1, p.2.2)).comp
          (ContinuousLinearMap.inr ℝ V (ℝ × V))))) :=
    (cylL (W := V) (F := ℂ) k).contDiff.comp (contDiff_cclm ((hω (k + 1)).comp (hg.comp hr))
      (((hg.fderiv_right (m := ((⊤ : ℕ∞) : WithTop ℕ∞)) (by simp)).comp hr).clm_comp
        contDiff_const))
  have h := pint_contDiff _ hG
  convert h using 1
  funext q
  exact C.radialAt_joint ω k q.1 q.2

theorem smooth_radialAt (u : V) (ω : TForm V) (hω : ω.Smooth) : (C.radialAt u ω).Smooth := by
  intro k
  have h := (C.contDiff_radialAt_joint ω hω k).comp
    ((contDiff_const (c := u)).prodMk (contDiff_id (E := V)))
  exact h

include C in
theorem act_d (g : Q) (ω : TForm V) (hω : ω.Smooth) : TForm.act g ω.d = (TForm.act g ω).d := by
  funext k A
  cases k with
  | zero =>
    ext v
    simp [TForm.act, TForm.pullback, tform_d_zero]
  | succ k =>
    simp only [TForm.act, TForm.pullback, tform_d_succ]
    exact (extDeriv_pullback (((hω k).differentiable (by simp)) _)
      (C.contDiff_smul g⁻¹).contDiffAt (by simp)).symm

include C in
theorem fderiv_smul_inv (h : Q) (w : V) :
    (fderiv ℝ (fun A : V => h⁻¹ • A) (h • w)).comp (fderiv ℝ (fun A : V => h • A) w) =
      ContinuousLinearMap.id ℝ V := by
  have hd : ∀ (h' : Q) (A : V), HasFDerivAt (fun A : V => h' • A)
      (fderiv ℝ (fun A : V => h' • A) A) A :=
    fun h' A => ((C.contDiff_smul h').differentiable (by simp) A).hasFDerivAt
  have h1 := (hd h⁻¹ (h • w)).comp w (hd h w)
  have h2 : ((fun A : V => h⁻¹ • A) ∘ fun A : V => h • A) = id := funext fun A => inv_smul_smul h A
  rw [h2] at h1
  exact h1.unique (hasFDerivAt_id w)

theorem act_radialAt (g : Q) (u : V) (ω : TForm V) :
    TForm.act g (C.radialAt u ω) = C.radialAt (g • u) (TForm.act g ω) := by
  funext k x
  have hdiff : ∀ (h : Q) (A : V), DifferentiableAt ℝ (fun A : V => h • A) A :=
    fun h A => (C.contDiff_smul h).differentiable (by simp) A
  have hgt : ∀ (v y : V) (s : ℝ), DifferentiableAt ℝ (fun s => C.geod v s y) s := fun v y s =>
    (C.contDiff_geod.comp (contDiff_const.prodMk (contDiff_id.prodMk contDiff_const))).differentiable
      (by simp) s
  have hgy : ∀ (v : V) (s : ℝ) (y : V), DifferentiableAt ℝ (fun y => C.geod v s y) y := fun v s y =>
    (C.contDiff_geod.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))).differentiable
      (by simp) y
  have hi1 := fderiv_smul_inv C g⁻¹ x
  simp only [inv_inv] at hi1
  have hi2 := fderiv_smul_inv C g (g⁻¹ • x)
  rw [smul_inv_smul] at hi2
  let eL : V ≃L[ℝ] V := ContinuousLinearEquiv.equivOfInverse
    (fderiv ℝ (fun A : V => g⁻¹ • A) x) (fderiv ℝ (fun A : V => g • A) (g⁻¹ • x))
    (fun v => by simpa using congrArg (fun T : V →L[ℝ] V => T v) hi1)
    (fun v => by simpa using congrArg (fun T : V →L[ℝ] V => T v) hi2)
  have hL : ∀ η : Alt V k, η.compContinuousLinearMap (fderiv ℝ (fun A : V => g⁻¹ • A) x) =
      eL.symm.continuousAlternatingMapCongrLeft η := fun η => rfl
  simp only [TForm.act, TForm.pullback, radialAt]
  rw [hL, ← cle_pint]
  congr 1
  funext t
  rw [← hL]
  set w := C.geod u t (g⁻¹ • x)
  have F1 : ∀ s, C.geod (g • u) s x = g • C.geod u s (g⁻¹ • x) := fun s => by
    rw [C.smul_geod, smul_inv_smul]
  have F2 : (fun s => C.geod (g • u) s x) =
      (fun A : V => g • A) ∘ fun s => C.geod u s (g⁻¹ • x) := funext F1
  have F3 : (fun y => C.geod (g • u) t y) =
      ((fun A : V => g • A) ∘ fun y => C.geod u t y) ∘ fun A : V => g⁻¹ • A := by
    funext y
    simp only [Function.comp_apply]
    rw [C.smul_geod, smul_inv_smul]
  have D2 : fderiv ℝ (fun s => C.geod (g • u) s x) t =
      (fderiv ℝ (fun A : V => g • A) w).comp (fderiv ℝ (fun s => C.geod u s (g⁻¹ • x)) t) := by
    rw [F2, fderiv_comp t (hdiff g _) (hgt u _ t)]
  have D3 : fderiv ℝ (fun y => C.geod (g • u) t y) x =
      ((fderiv ℝ (fun A : V => g • A) w).comp (fderiv ℝ (fun y => C.geod u t y) (g⁻¹ • x))).comp
        (fderiv ℝ (fun A : V => g⁻¹ • A) x) := by
    rw [F3, fderiv_comp x ((hdiff g _).comp _ (hgy u t _)) (hdiff g⁻¹ x),
      fderiv_comp _ (hdiff g _) (hgy u t _)]
  have hinv := fderiv_smul_inv C g w
  rw [D2, D3, F1, inv_smul_smul, curryLeft_compContinuousLinearMap, cclm_comp, cclm_comp]
  simp only [ContinuousLinearMap.comp_apply]
  rw [← ContinuousLinearMap.comp_apply (fderiv ℝ (fun A : V => g⁻¹ • A) (g • w)), hinv,
    ContinuousLinearMap.id_apply, ← ContinuousLinearMap.comp_assoc,
    ← ContinuousLinearMap.comp_assoc, hinv, ContinuousLinearMap.id_comp]

variable [MeasurableSpace V] [BorelSpace V]

theorem continuous_tauW (x : V) : Continuous (C.tauW x) :=
  (Real.smoothTransition.continuous.comp (continuous_const.sub
    ((C.continuous_dist.comp (continuous_const.prodMk continuous_id)).pow 2))).div_const _

theorem tauW_eq_zero_of_far (x u : V) (h : ‖x‖ + 2 < ‖u‖) : C.tauW x u = 0 := by
  have h1 : ‖u‖ ≤ ‖x‖ + C.dist x u := by
    have := C.dist_triangle 0 x u
    rwa [C.dist_zero_left, C.dist_zero_left] at this
  exact C.tauW_eq_zero x u (by nlinarith)

theorem hasCompactSupport_tauW (x : V) : HasCompactSupport (C.tauW x) :=
  HasCompactSupport.intro (isCompact_closedBall (0 : V) (‖x‖ + 2)) fun u hu => by
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hu
    exact C.tauW_eq_zero_of_far x u hu

theorem avgHom_homotopy (x : V) (ω : TForm V) (hω : ω.Smooth) :
    (C.avgHom x ω).d + C.avgHom x ω.d = ω - constForm (C.epsAt x ω) := by
  have := C.vol_isLocallyFinite
  have hw := C.continuous_tauW x
  have hws := C.hasCompactSupport_tauW x
  funext m y
  cases m with
  | zero =>
    simp only [Pi.add_apply, Pi.sub_apply, tform_d_zero, Pi.zero_apply, zero_add, constForm_zero']
    have hR : ∀ u, C.radialAt u ω.d 0 y = ω 0 y - ω 0 u := by
      intro u
      have := congrFun (congrFun (C.radialAt_homotopy u ω hω) 0) y
      simpa only [Pi.add_apply, Pi.sub_apply, tform_d_zero, Pi.zero_apply, zero_add,
        constForm_zero', constOfIsEmpty_evalZero] using this
    have e0 : C.avgHom x ω.d 0 y = ∫ u, C.tauW x u • C.radialAt u ω.d 0 y ∂C.vol := rfl
    have hc : ∀ u, C.tauW x u • ω 0 u =
        (constOfIsEmptyLIE ℝ V ℂ (Fin 0)).toLinearIsometry (C.tauW x u • evalZero (ω 0 u)) := by
      intro u
      rw [map_smul, LinearIsometryEquiv.coe_toLinearIsometry, constOfIsEmptyLIE_apply,
        constOfIsEmpty_evalZero]
    simp only [e0, hR, smul_sub]
    rw [integral_sub (wint_integrable hw hws _ continuous_const)
      (wint_integrable hw hws _ (hω 0).continuous), integral_smul_const, C.integral_tauW_right,
      one_smul]
    simp only [hc]
    rw [LinearIsometry.integral_comp_comm]
    rfl
  | succ m =>
    set R : V × V → Alt V m := fun q => C.radialAt q.1 ω m q.2
    have hR : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) R := C.contDiff_radialAt_joint ω hω m
    set D : V × V → V →L[ℝ] Alt V m :=
      fun q => (fderiv ℝ R q).comp (ContinuousLinearMap.inr ℝ V V)
    have hD : Continuous D := (hR.continuous_fderiv (by simp)).clm_comp continuous_const
    have hRD : ∀ q : V × V, HasFDerivAt (fun p => R (q.1, p)) (D q) q.2 := fun q =>
      ((hR.differentiable (by simp)) (q.1, q.2)).hasFDerivAt.comp q.2
        (hasFDerivAt_prodMk_right q.1 q.2)
    have hA := wint_hasFDerivAt (μ := C.vol) hw hws R D hR.continuous hD hRD y
    have hex : ∀ u, extDeriv (C.radialAt u ω m) y = alternatizeUncurryFin (D (u, y)) := by
      intro u
      have h3 : HasFDerivAt (C.radialAt u ω m) (D (u, y)) y := hRD (u, y)
      rw [extDeriv, h3.fderiv]
    have hg1 : Continuous fun u => extDeriv (C.radialAt u ω m) y := by
      simp only [hex]
      exact (alternatizeUncurryFinCLM ℝ V ℂ).continuous.comp
        (hD.comp (continuous_id.prodMk continuous_const))
    have hg2 : Continuous fun u => C.radialAt u ω.d (m + 1) y := by
      have h := (C.contDiff_radialAt_joint ω.d hω.d (m + 1)).continuous.comp
        ((continuous_id (X := V)).prodMk (continuous_const (y := y)))
      exact h
    have e1 : extDeriv (C.avgHom x ω m) y =
        ∫ u, C.tauW x u • extDeriv (C.radialAt u ω m) y ∂C.vol := by
      have hav : C.avgHom x ω m = fun p => ∫ u, C.tauW x u • R (u, p) ∂C.vol := rfl
      have h2 := clm_int (μ := C.vol) (alternatizeUncurryFinCLM ℝ V ℂ) (fun u => C.tauW x u • D (u, y))
        (wint_integrable hw hws _ (hD.comp (continuous_id.prodMk continuous_const)))
      simp only [alternatizeUncurryFinCLM_apply, alternatizeUncurryFin_smul] at h2
      rw [extDeriv, hav, hA.fderiv, h2]
      simp only [hex]
    have e2 : C.avgHom x ω.d (m + 1) y = ∫ u, C.tauW x u • C.radialAt u ω.d (m + 1) y ∂C.vol :=
      rfl
    have hpt : ∀ u, extDeriv (C.radialAt u ω m) y + C.radialAt u ω.d (m + 1) y = ω (m + 1) y := by
      intro u
      have := congrFun (congrFun (C.radialAt_homotopy u ω hω) (m + 1)) y
      simpa only [Pi.add_apply, Pi.sub_apply, tform_d_succ, constForm_succ', Pi.zero_apply,
        sub_zero] using this
    simp only [Pi.add_apply, Pi.sub_apply, tform_d_succ, constForm_succ', Pi.zero_apply, sub_zero]
    rw [e1, e2, ← integral_add (wint_integrable hw hws _ hg1) (wint_integrable hw hws _ hg2)]
    simp only [← smul_add, hpt]
    rw [integral_smul_const, C.integral_tauW_right, one_smul]

end Chart

end Bost.Lafforgue
