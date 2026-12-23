module

public import Bost.Lafforgue.Poincare.WeilSmoothJ

@[expose] public section

open Set Filter Topology MeasureTheory Function

namespace Bost.Lafforgue

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]

theorem weilSmooth_cd_comp {A B D : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup D] [NormedSpace ℝ D]
    {n : WithTop ℕ∞} {f : A → B} {g : D → A} {h : D → B} (hf : ContDiff ℝ n f)
    (hg : ContDiff ℝ n g) (e : ∀ x, h x = f (g x)) : ContDiff ℝ n h := by
  rw [show h = f ∘ g from funext e]
  exact hf.comp hg

namespace Chart

variable (C : Chart V Q)

instance weilSmooth_isLocallyFiniteMeasure_vol : IsLocallyFiniteMeasure C.vol := by
  unfold vol
  exact IsLocallyFiniteMeasure.withDensity_ofReal
    ((ContinuousLinearMap.continuous_det.comp C.contDiff_frame.continuous).abs)

noncomputable def radInt (u : V) (ω : TForm V) (k : ℕ) (x : V) (t : ℝ) : Alt V k :=
  ((ω (k + 1) (C.geod u t x)).curryLeft
      (fderiv ℝ (fun s => C.geod u s x) t 1)).compContinuousLinearMap
    (fderiv ℝ (fun y => C.geod u t y) x)

omit [MeasurableSpace V] [BorelSpace V] in
theorem radialAt_eq (u : V) (ω : TForm V) (k : ℕ) (x : V) :
    C.radialAt u ω k x = ∫ t in (0 : ℝ)..1, C.radInt u ω k x t := rfl

omit [MeasurableSpace V] [BorelSpace V] in
theorem contDiff_radInt {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {Ω : P → TForm V}
    (hΩ : TForm.JSmooth Ω) (k : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) fun z : ((P × V) × V) × ℝ =>
      C.radInt z.1.1.2 (Ω z.1.1.1) k z.1.2 z.2 := by
  have hg : ContDiff ℝ (⊤ : ℕ∞) fun z : ((P × V) × V) × ℝ => C.geod z.1.1.2 z.2 z.1.2 :=
    C.contDiff_geod.comp (by fun_prop : ContDiff ℝ (⊤ : ℕ∞)
      fun z : ((P × V) × V) × ℝ => (z.1.1.2, z.2, z.1.2))
  have hA : ContDiff ℝ (⊤ : ℕ∞) fun z : ((P × V) × V) × ℝ =>
      Ω z.1.1.1 (k + 1) (C.geod z.1.1.2 z.2 z.1.2) :=
    (hΩ (k + 1)).comp ((by fun_prop : ContDiff ℝ (⊤ : ℕ∞)
      fun z : ((P × V) × V) × ℝ => z.1.1.1).prodMk hg)
  have hu1 : ContDiff ℝ (⊤ : ℕ∞)
      (uncurry fun (z : ((P × V) × V) × ℝ) (s : ℝ) => C.geod z.1.1.2 s z.1.2) :=
    C.contDiff_geod.comp (by fun_prop : ContDiff ℝ (⊤ : ℕ∞)
      fun w : (((P × V) × V) × ℝ) × ℝ => (w.1.1.1.2, w.2, w.1.1.2))
  have hB : ContDiff ℝ (⊤ : ℕ∞) fun z : ((P × V) × V) × ℝ =>
      fderiv ℝ (fun s => C.geod z.1.1.2 s z.1.2) z.2 :=
    ContDiff.fderiv (m := ((⊤ : ℕ∞) : WithTop ℕ∞)) (n := ((⊤ : ℕ∞) : WithTop ℕ∞))
      (f := fun (z : ((P × V) × V) × ℝ) (s : ℝ) => C.geod z.1.1.2 s z.1.2) (g := fun z => z.2)
      hu1 contDiff_snd (by simp)
  have hu2 : ContDiff ℝ (⊤ : ℕ∞)
      (uncurry fun (z : ((P × V) × V) × ℝ) (y : V) => C.geod z.1.1.2 z.2 y) :=
    C.contDiff_geod.comp (by fun_prop : ContDiff ℝ (⊤ : ℕ∞)
      fun w : (((P × V) × V) × ℝ) × V => (w.1.1.1.2, w.1.2, w.2))
  have hL : ContDiff ℝ (⊤ : ℕ∞) fun z : ((P × V) × V) × ℝ =>
      fderiv ℝ (fun y => C.geod z.1.1.2 z.2 y) z.1.2 :=
    ContDiff.fderiv (m := ((⊤ : ℕ∞) : WithTop ℕ∞)) (n := ((⊤ : ℕ∞) : WithTop ℕ∞))
      (f := fun (z : ((P × V) × V) × ℝ) (y : V) => C.geod z.1.1.2 z.2 y) (g := fun z => z.1.2)
      hu2 (by fun_prop) (by simp)
  have hcur : ContDiff ℝ (⊤ : ℕ∞) fun z : ((P × V) × V) × ℝ =>
      (Ω z.1.1.1 (k + 1) (C.geod z.1.1.2 z.2 z.1.2)).curryLeft
        (fderiv ℝ (fun s => C.geod z.1.1.2 s z.1.2) z.2 1) :=
    ((ContinuousAlternatingMap.curryLeftLI (𝕜 := ℝ) (E := V) (F := ℂ) (n := k)).contDiff.comp
      hA).clm_apply (hB.clm_apply contDiff_const)
  exact contDiff_compCLM hcur hL

omit [MeasurableSpace V] [BorelSpace V] in
theorem jsmooth_radialAt {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {Ω : P → TForm V}
    (hΩ : TForm.JSmooth Ω) : TForm.JSmooth (fun q : P × V => C.radialAt q.2 (Ω q.1)) := by
  intro k
  have hψ : ContDiff ℝ (⊤ : ℕ∞) fun t : ℝ => Real.smoothTransition (2 - (t - 1 / 2) ^ 2) :=
    Real.smoothTransition.contDiff.comp
      (contDiff_const.sub ((contDiff_id.sub contDiff_const).pow 2))
  have h1 : ∀ z : (P × V) × V, C.radialAt z.1.2 (Ω z.1.1) k z.2 =
      ∫ t, Real.smoothTransition (2 - (t - 1 / 2) ^ 2) • C.radInt z.1.2 (Ω z.1.1) k z.2 t
        ∂(volume.restrict (Ioc (0 : ℝ) 1)) := by
    intro z
    rw [radialAt_eq, intervalIntegral.integral_of_le zero_le_one]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
    rw [Real.smoothTransition.one_of_one_le, one_smul]
    nlinarith [ht.1, ht.2]
  show ContDiff ℝ _ fun z : (P × V) × V => C.radialAt z.1.2 (Ω z.1.1) k z.2
  rw [funext h1]
  have h2 : ContDiff ℝ (⊤ : ℕ∞) fun w : ((P × V) × V) × ℝ =>
      Real.smoothTransition (2 - (w.2 - 1 / 2) ^ 2) • C.radInt w.1.1.2 (Ω w.1.1.1) k w.1.2 w.2 :=
    (weilSmooth_cd_comp hψ contDiff_snd fun _ => rfl).smul (C.contDiff_radInt hΩ k)
  refine contDiff_integral_param (μ := volume.restrict (Ioc (0 : ℝ) 1))
    (F := fun (z : (P × V) × V) (t : ℝ) =>
      Real.smoothTransition (2 - (t - 1 / 2) ^ 2) • C.radInt z.1.2 (Ω z.1.1) k z.2 t) h2 ?_
  intro _
  refine ⟨univ, univ_mem, Metric.closedBall (1 / 2) 2, isCompact_closedBall _ _,
    fun z _ t ht => ?_⟩
  show Real.smoothTransition (2 - (t - 1 / 2) ^ 2) • C.radInt z.1.2 (Ω z.1.1) k z.2 t = 0
  rw [Metric.mem_closedBall, Real.dist_eq, not_le] at ht
  have hsq := sq_abs (t - 1 / 2)
  rw [Real.smoothTransition.zero_of_nonpos (by nlinarith)]
  exact zero_smul ℝ (C.radInt z.1.2 (Ω z.1.1) k z.2 t)

theorem tauW_eq_zero_of_norm (x₀ x u : V) (hx : x ∈ Metric.ball x₀ 1)
    (hu : u ∉ Metric.closedBall (0 : V) (‖x₀‖ + 3)) : C.tauW x u = 0 := by
  apply C.tauW_eq_zero'
  rw [Metric.mem_ball, dist_eq_norm] at hx
  rw [Metric.mem_closedBall, dist_zero_right, not_le] at hu
  have h1 : ‖x‖ - ‖x₀‖ ≤ ‖x - x₀‖ := norm_sub_norm_le x x₀
  have h2 : C.dist 0 u ≤ C.dist 0 x + C.dist x u := C.dist_triangle 0 x u
  rw [C.dist_zero_left, C.dist_zero_left] at h2
  have h3 : 2 ≤ C.dist x u := by linarith
  nlinarith

theorem jsmooth_avgHom' {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {Ω : P → TForm V}
    (hΩ : TForm.JSmooth Ω) : TForm.JSmooth (fun q : P × V => C.avgHom q.2 (Ω q.1)) := by
  intro k
  show ContDiff ℝ _ fun r : (P × V) × V =>
    ∫ u, C.tauW r.1.2 u • C.radialAt u (Ω r.1.1) k r.2 ∂C.vol
  have hτ : ContDiff ℝ (⊤ : ℕ∞) fun w : ((P × V) × V) × V => C.tauW w.1.1.2 w.2 :=
    weilSmooth_cd_comp C.contDiff_tauW'
      (by fun_prop : ContDiff ℝ (⊤ : ℕ∞) fun w : ((P × V) × V) × V => (w.1.1.2, w.2))
      fun _ => rfl
  have hR : ContDiff ℝ (⊤ : ℕ∞) fun w : ((P × V) × V) × V =>
      C.radialAt w.2 (Ω w.1.1.1) k w.1.2 :=
    weilSmooth_cd_comp (C.jsmooth_radialAt hΩ k)
      (by fun_prop : ContDiff ℝ (⊤ : ℕ∞) fun w : ((P × V) × V) × V => ((w.1.1.1, w.2), w.1.2))
      fun _ => rfl
  refine contDiff_integral_param (μ := C.vol)
    (F := fun (r : (P × V) × V) (u : V) => C.tauW r.1.2 u • C.radialAt u (Ω r.1.1) k r.2)
    (hτ.smul hR) ?_
  intro r₀
  refine ⟨{r : (P × V) × V | r.1.2 ∈ Metric.ball r₀.1.2 1}, ?_,
    Metric.closedBall 0 (‖r₀.1.2‖ + 3), isCompact_closedBall _ _, ?_⟩
  · exact (continuous_snd.comp continuous_fst).continuousAt.preimage_mem_nhds
      (Metric.ball_mem_nhds _ one_pos)
  · intro r hr u hu
    show C.tauW r.1.2 u • C.radialAt u (Ω r.1.1) k r.2 = 0
    rw [C.tauW_eq_zero_of_norm r₀.1.2 r.1.2 u hr hu]
    exact zero_smul ℝ (C.radialAt u (Ω r.1.1) k r.2)

theorem contDiff_epsAt' {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {Ω : P → TForm V}
    (hΩ : TForm.JSmooth Ω) : ContDiff ℝ (⊤ : ℕ∞) (fun q : P × V => C.epsAt q.2 (Ω q.1)) := by
  show ContDiff ℝ _ fun r : P × V => ∫ u, C.tauW r.2 u • evalZero (Ω r.1 0 u) ∂C.vol
  apply contDiff_integral_param
  · exact (C.contDiff_tauW'.comp (by fun_prop : ContDiff ℝ (⊤ : ℕ∞)
        fun w : (P × V) × V => (w.1.2, w.2))).smul
      ((ContinuousAlternatingMap.apply ℝ V ℂ (Fin.elim0 : Fin 0 → V)).contDiff.comp
        ((hΩ 0).comp (by fun_prop : ContDiff ℝ (⊤ : ℕ∞)
          fun w : (P × V) × V => (w.1.1, w.2))))
  · intro r₀
    refine ⟨{r : P × V | r.2 ∈ Metric.ball r₀.2 1}, ?_,
      Metric.closedBall 0 (‖r₀.2‖ + 3), isCompact_closedBall _ _, ?_⟩
    · exact continuous_snd.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ one_pos)
    · intro r hr u hu
      rw [C.tauW_eq_zero_of_norm r₀.2 r.2 u hr hu, zero_smul]

theorem jsmooth_chain'' (m : ℕ) {ω : TForm V} (hω : ω.Smooth) :
    TForm.JSmooth (fun xs : Fin m → V => C.chain' m xs ω) := by
  induction m with
  | zero => exact TForm.jsmooth_const hω
  | succ m ih =>
    intro k
    have hinit : ContDiff ℝ (⊤ : ℕ∞) fun xs : Fin (m + 1) → V => Fin.init xs :=
      contDiff_pi.2 fun i => contDiff_pi.1 contDiff_id (Fin.castSucc i)
    have hlast : ContDiff ℝ (⊤ : ℕ∞) fun xs : Fin (m + 1) → V => xs (Fin.last m) :=
      contDiff_pi.1 contDiff_id (Fin.last m)
    have hg : ContDiff ℝ (⊤ : ℕ∞) fun q : (Fin (m + 1) → V) × V =>
        ((Fin.init q.1, q.1 (Fin.last m)), q.2) :=
      ((hinit.comp contDiff_fst).prodMk (hlast.comp contDiff_fst)).prodMk contDiff_snd
    exact weilSmooth_cd_comp (C.jsmooth_avgHom' ih k) hg fun _ => rfl

omit [MeasurableSpace V] [BorelSpace V] in
theorem continuous_radInt {ω : TForm V} (hω : ω.Smooth) (u : V) (k : ℕ) (x : V) :
    Continuous (C.radInt u ω k x) :=
  ((C.contDiff_radInt (P := ℝ) (Ω := fun _ => ω) (TForm.jsmooth_const hω) k).comp
    (by fun_prop : ContDiff ℝ (⊤ : ℕ∞) fun t : ℝ => ((((0 : ℝ), u), x), t))).continuous

omit [MeasurableSpace V] [BorelSpace V] in
theorem continuous_radialAt {ω : TForm V} (hω : ω.Smooth) (k : ℕ) (y : V) :
    Continuous fun u => C.radialAt u ω k y :=
  ((C.jsmooth_radialAt (P := ℝ) (Ω := fun _ => ω) (TForm.jsmooth_const hω) k).comp
    (by fun_prop : ContDiff ℝ (⊤ : ℕ∞) fun u : V => (((0 : ℝ), u), y))).continuous

omit [MeasurableSpace V] [BorelSpace V] in
theorem radialAt_add (u : V) {ω η : TForm V} (hω : ω.Smooth) (hη : η.Smooth) :
    C.radialAt u (ω + η) = C.radialAt u ω + C.radialAt u η := by
  funext k x
  simp only [Pi.add_apply]
  rw [radialAt_eq, radialAt_eq, radialAt_eq, ← intervalIntegral.integral_add
    ((C.continuous_radInt hω u k x).intervalIntegrable _ _)
    ((C.continuous_radInt hη u k x).intervalIntegrable _ _)]
  congr 1

omit [MeasurableSpace V] [BorelSpace V] in
theorem radialAt_smul (u : V) (c : ℝ) (ω : TForm V) :
    C.radialAt u (c • ω) = c • C.radialAt u ω := by
  funext k x
  simp only [Pi.smul_apply]
  rw [radialAt_eq, radialAt_eq, ← intervalIntegral.integral_smul]
  congr 1

omit [MeasurableSpace V] [BorelSpace V] in
theorem radialAt_add_constForm (u : V) (c : ℂ) (ω : TForm V) :
    C.radialAt u (ω + constForm c) = C.radialAt u ω := by
  funext k x
  rw [radialAt_eq, radialAt_eq]
  congr 1
  funext t
  simp only [radInt, Pi.add_apply]
  rw [show (constForm c : TForm V) (k + 1) = 0 from rfl]
  simp

theorem integrable_avgHom_integrand (x : V) {ω : TForm V} (hω : ω.Smooth) (k : ℕ) (y : V) :
    Integrable (fun u => C.tauW x u • C.radialAt u ω k y) C.vol := by
  have hτ : Continuous fun u => C.tauW x u :=
    (weilSmooth_cd_comp C.contDiff_tauW'
      (by fun_prop : ContDiff ℝ (⊤ : ℕ∞) fun u : V => (x, u)) fun _ => rfl).continuous
  refine integrable_of_compact (f := fun u => C.tauW x u • C.radialAt u ω k y)
    (hτ.smul (C.continuous_radialAt hω k y)) (isCompact_closedBall (0 : V) (‖x‖ + 3)) ?_
  intro u hu
  show C.tauW x u • C.radialAt u ω k y = 0
  rw [C.tauW_eq_zero_of_norm x x u (Metric.mem_ball_self one_pos) hu]
  exact zero_smul ℝ (C.radialAt u ω k y)

theorem avgHom_add' (x : V) {ω η : TForm V} (hω : ω.Smooth) (hη : η.Smooth) :
    C.avgHom x (ω + η) = C.avgHom x ω + C.avgHom x η := by
  have hr : ∀ u, C.radialAt u (ω + η) = C.radialAt u ω + C.radialAt u η :=
    fun u => C.radialAt_add u hω hη
  funext k y
  simp only [avgHom, Pi.add_apply, hr, smul_add]
  exact integral_add (C.integrable_avgHom_integrand x hω k y)
    (C.integrable_avgHom_integrand x hη k y)

theorem avgHom_smul' (x : V) (c : ℝ) (ω : TForm V) : C.avgHom x (c • ω) = c • C.avgHom x ω := by
  funext k y
  simp only [avgHom, Pi.smul_apply, C.radialAt_smul]
  rw [← integral_smul]
  congr 1
  funext u
  exact smul_comm _ _ _

theorem avgHom_add_constForm' (x : V) (c : ℂ) (ω : TForm V) :
    C.avgHom x (ω + constForm c) = C.avgHom x ω := by
  funext k y
  simp only [avgHom, C.radialAt_add_constForm]

end Chart

end Bost.Lafforgue
