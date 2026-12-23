module

public import Bost.Lafforgue.Poincare.EquivariantSmoothConvOp
public import Bost.Lafforgue.Poincare.TransposeDual
public import Mathlib.Analysis.Calculus.ContDiff.WithLp

@[expose] public section

open Set Filter Topology MeasureTheory ContinuousLinearMap
open scoped ENNReal Convolution Pointwise

namespace Bost.Lafforgue

set_option backward.isDefEq.respectTransparency false

theorem locallyIntegrable_apply_field {Z E F : Type*} [MetricSpace Z] [LocallyCompactSpace Z] [SecondCountableTopology Z]
    [MeasurableSpace Z] [BorelSpace Z] [NormedAddCommGroup E] [NormedSpace ℂ E] [ProperSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {μ : Measure Z} {G : Z → E →L[ℂ] F} (hG : Continuous G)
    {f : Z → E} (hf : LocallyIntegrable f μ) : LocallyIntegrable (fun y => G y (f y)) μ := by
  apply locallyIntegrable_iff.2
  intro K hK
  have hc : Continuous (fun z : Z × E => G z.1 z.2) := (hG.comp continuous_fst).clm_apply continuous_snd
  obtain ⟨B,hB⟩ := (hK.prod (isCompact_closedBall (0 : E) 1)).exists_bound_of_continuousOn hc.continuousOn
  have hn (y : Z) (hy : y ∈ K) : ‖G y‖ ≤ |B| := by
    apply opNorm_le_of_unit_norm (abs_nonneg B)
    intro v hv
    exact (hB (y,v) ⟨hy,mem_closedBall_zero_iff.2 hv.le⟩).trans (le_abs_self _)
  have hi := hf.integrableOn_isCompact hK
  refine (hi.norm.const_mul |B|).mono' ((isBoundedBilinearMap_apply (𝕜 := ℂ) (F := F)).continuous.comp_aestronglyMeasurable
    (hG.aestronglyMeasurable.prodMk hi.aestronglyMeasurable)) ?_
  rw [ae_restrict_iff' hK.isClosed.measurableSet]
  exact .of_forall fun y hy => ((G y).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hn y hy) (norm_nonneg _))

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]

namespace Chart

variable (C : Chart V Q)

noncomputable def frameTransport (x y : V) : Lam V →L[ℂ] Lam V := by
  letI : FiniteDimensional ℂ (Lam V) := inferInstanceAs (FiniteDimensional ℂ (PiLp 2 fun k : Fin (Module.finrank ℝ V+1) => Fib V k))
  exact LinearMap.toContinuousLinearMap
    { toFun := fun v => C.frmT (fun k _ => C.unfrm (fun _ => v) k y) x
      map_add' := by
        intro a b
        have h : (fun k (_ : V) => C.unfrm (fun _ => a+b) k y) =
            (fun k (_ : V) => C.unfrm (fun _ => a) k y) + (fun k (_ : V) => C.unfrm (fun _ => b) k y) := by
          funext k z
          exact congrFun (congrFun (C.pt_unfrm_add (fun _ => a) (fun _ => b)) k) y
        rw [h,C.pt_frmT_add,Pi.add_apply]
      map_smul' := by
        intro a b
        have h : (fun k (_ : V) => C.unfrm (fun _ => a • b) k y) =
            a • (fun k (_ : V) => C.unfrm (fun _ => b) k y) := by
          funext k z
          exact congrFun (congrFun (C.pt_unfrm_smul a (fun _ => b)) k) y
        rw [h,C.pt_frmT_smul,Pi.smul_apply]
        rfl }

omit [MeasurableSpace V] [BorelSpace V] in
theorem frameTransport_apply (x y : V) (f : V → Lam V) :
    C.frameTransport x y (f y) = C.frmT (fun k _ => C.unfrm f k y) x := by
  have he (k : ℕ) : C.unfrm (fun _ => f y) k y = C.unfrm f k y := by
    simp only [unfrm]
  change C.frmT (fun k _ => C.unfrm (fun _ => f y) k y) x = _
  simp only [he]

omit [MeasurableSpace V] [BorelSpace V] in
theorem frameTransport_self (x : V) (v : Lam V) : C.frameTransport x x v = v := by
  rw [C.frameTransport_apply x x (fun _ => v)]
  have h := congrFun (C.frmT_unfrm (fun _ => v)) x
  exact h

omit [MeasurableSpace V] [BorelSpace V] in
theorem frameTransport_comp (x y z : V) : (C.frameTransport x y).comp (C.frameTransport y z) = C.frameTransport x z := by
  apply ContinuousLinearMap.ext
  intro v
  let ω : TForm V := fun k _ => C.unfrm (fun _ => v) k z
  have h : C.frameTransport y z v = C.frmT ω y := C.frameTransport_apply y z (fun _ => v)
  change C.frameTransport x y (C.frameTransport y z v) = C.frameTransport x z v
  rw [h,C.frameTransport_apply x y (C.frmT ω),C.unfrm_frmT]
  exact (C.frameTransport_apply x z (fun _ => v)).symm

omit [MeasurableSpace V] [BorelSpace V] in
theorem frameTransport_continuous : Continuous (fun z : V × V => C.frameTransport z.1 z.2) := by
  let : FiniteDimensional ℂ (Lam V) := inferInstanceAs (FiniteDimensional ℂ (PiLp 2 fun k : Fin (Module.finrank ℝ V+1) => Fib V k))
  apply continuous_clm_apply (f := fun z : V × V => C.frameTransport z.1 z.2) |>.2
  intro v
  apply (PiLp.continuous_toLp 2 (fun k : Fin (Module.finrank ℝ V+1) => Fib V k)).comp
  apply continuous_pi
  intro k
  have h1 : Continuous fun z : V × V => C.unfrm (fun _ => v) (k : ℕ) z.2 :=
    (C.continuous_unfrm continuous_const k).comp continuous_snd
  have h2 : Continuous fun z : V × V =>
      (ContinuousAlternatingMap.compContinuousLinearMapCLM (𝕜 := ℝ) (ι := Fin (k : ℕ)) (F := ℂ)
        ((C.frame z.1).symm : V →L[ℝ] V)) :=
    ContinuousAlternatingMap.continuous_compContinuousLinearMapCLM.comp (C.contDiff_frame_symm.continuous.comp continuous_fst)
  exact (continuous_toFib k).comp (h2.clm_apply h1)

omit [MeasurableSpace V] [BorelSpace V] in
theorem frameTransport_apply_smooth (v : Lam V) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z : V × V => C.frameTransport z.1 z.2 v) := by
  apply (contDiff_piLp 2).2
  intro k
  have h1 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z : V × V => C.unfrm (fun _ => v) (k : ℕ) z.2) := by
    have h (z : V × V) := C.unfrm_apply_of_lt (fun _ => v) k.isLt z.2
    simp only [h]
    exact CartanCalc.contDiff_cclm contDiff_const (C.contDiff_frame.comp contDiff_snd)
  let := finiteDimensional_alt (V := V) (k : ℕ)
  let L := ((toFib V k).toLinearMap.toContinuousLinearMap).restrictScalars ℝ
  exact L.contDiff.comp (CartanCalc.contDiff_cclm h1 (C.contDiff_frame_symm.comp contDiff_fst))

theorem locallyIntegrable_frameTransport (x : V) {f : V → Lam V} (hf : LocallyIntegrable f C.vol) :
    LocallyIntegrable (fun y => C.frameTransport x y (f y)) (volume : Measure V) := by
  let : FiniteDimensional ℂ (Lam V) := inferInstanceAs (FiniteDimensional ℂ (PiLp 2 fun k : Fin (Module.finrank ℝ V+1) => Fib V k))
  let : ProperSpace (Lam V) := FiniteDimensional.proper ℂ (Lam V)
  exact locallyIntegrable_apply_field (G := C.frameTransport x) (C.frameTransport_continuous.comp (continuous_const.prodMk continuous_id))
    (hf.mono_measure C.volume_le_vol)

theorem chartConvRaw_integral (φ : ContDiffBump (0:V)) {f : V → Lam V} (hf : LocallyIntegrable f C.vol) (x : V) :
    C.chartConvRaw φ f x = ∫ y, φ.normed (volume : Measure V) (x-y) • C.frameTransport x y (f y) ∂volume := by
  let a := φ.normed (volume : Measure V)
  let g := fun y : V => C.frameTransport x y (f y)
  have hc : Continuous a := (φ.contDiff_normed (μ := (volume : Measure V)) (n := ⊤)).continuous
  have hcp : HasCompactSupport a := φ.hasCompactSupport_normed (μ := (volume : Measure V))
  have hg : LocallyIntegrable g volume := C.locallyIntegrable_frameTransport x hf
  have hi : Integrable (fun z => a z • g (x-z)) volume := hcp.convolutionExists_left (lsmul ℝ ℝ) hc hg x
  have hswap : (∫ y, a (x-y) • g y ∂volume) = ∫ z, a z • g (x-z) ∂volume := by
    exact (convolution_lsmul_swap (f := a) (g := g) (μ := (volume : Measure V)) (x := x)).symm
  rw [hswap]
  apply PiLp.ext
  intro k
  let := finiteDimensional_alt (V := V) (k : ℕ)
  let F : Alt V (k : ℕ) →L[ℝ] Fib V k := ((toFib V k).toLinearMap.toContinuousLinearMap.restrictScalars ℝ).comp
    (ContinuousAlternatingMap.compContinuousLinearMapCLM (𝕜 := ℝ) (ι := Fin (k : ℕ)) (F := ℂ) ((C.frame x).symm : V →L[ℝ] V))
  let P : Lam V →L[ℂ] Fib V k := PiLp.proj (𝕜 := ℂ) 2 (fun j : Fin (Module.finrank ℝ V+1) => Fib V j) k
  have hk : Integrable (fun z => a z • C.unfrm f k (x-z)) volume :=
    hcp.convolutionExists_left (lsmul ℝ ℝ) hc (C.locallyIntegrable_unfrm hf k) x
  change F (smoothConv φ (C.unfrm f) k x) = P (∫ z, a z • g (x-z) ∂volume)
  rw [smoothConv_apply,← F.integral_comp_comm hk,← P.integral_comp_comm hi]
  apply integral_congr_ae
  refine .of_forall fun z => ?_
  change F (a z • C.unfrm f k (x-z)) = P (a z • g (x-z))
  rw [F.map_smul,P.map_smul_of_tower]
  congr 1

end Chart

end Bost.Lafforgue
