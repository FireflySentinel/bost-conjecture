module

public import Bost.KK.Bott11.Osc.Connection
public import Bost.KK.Bott11.Osc.Positive
public import Bost.KK.Bott11.Plane.DiracCutoff

@[expose] public section

noncomputable section
open scoped ENNReal InnerProductSpace BoundedContinuousFunction FourierTransform SchwartzMap ContDiff
open MeasureTheory Filter ContinuousLinearMap Bost.Amenable Bost.KK.BottDirac

namespace Bost.KK.Bott11.Osc

set_option backward.isDefEq.respectTransparency false

def reFun (w : Fin 2 → Plane.SC) (b : Fin 2) (x : Plane.Euc) : ℝ := (w b x).re

def mirrorSC (v : Plane.SC) : Plane.SC :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ Plane.mirror.toContinuousLinearEquiv v

theorem mirrorSC_apply (v : Plane.SC) (x : Plane.Euc) : mirrorSC v x = v (Plane.mirror x) := rfl

def alphaSC (w : Fin 2 → Plane.SC) : Fin 2 → Plane.SC :=
  ![-Plane.deriv 0 (w 1) - mirrorSC (Plane.deriv 1 (w 1)),
    Plane.deriv 0 (w 0) - mirrorSC (Plane.deriv 1 (w 0))]

theorem contDiff_reFun (w : Fin 2 → Plane.SC) (b : Fin 2) : ContDiff ℝ 1 (reFun w b) :=
  Complex.reCLM.contDiff.comp ((w b).smooth 1)

theorem dF_reFun (j b : Fin 2) (w : Fin 2 → Plane.SC) (x : Plane.Euc) :
    dF j (reFun w b) x = (Plane.deriv j (w b) x).re := by
  have h := Complex.reCLM.hasFDerivAt.comp x
    ((w b).differentiableAt (x := x)).hasFDerivAt
  have h' := h.hasLineDerivAt (axis j)
  rw [dF, show reFun w b = Complex.reCLM ∘ (w b) from rfl, h'.lineDeriv, Plane.deriv_apply]
  have e : Plane.basisDir j = axis j := EuclideanSpace.basisFun_apply (Fin 2) ℝ j
  rw [e]
  rfl

theorem alphaFun_reFun (w : Fin 2 → Plane.SC) (b : Fin 2) (x : Plane.Euc) :
    alphaFun (reFun w) b x = (alphaSC w b x).re := by
  fin_cases b
  · change -dF 0 (reFun w 1) x - dF 1 (reFun w 1) (Plane.mirror x) =
      (-(Plane.deriv 0 (w 1) x) - Plane.deriv 1 (w 1) (Plane.mirror x)).re
    rw [dF_reFun, dF_reFun, Complex.sub_re, Complex.neg_re]
  · change dF 0 (reFun w 0) x - dF 1 (reFun w 0) (Plane.mirror x) =
      (Plane.deriv 0 (w 0) x - Plane.deriv 1 (w 0) (Plane.mirror x)).re
    rw [dF_reFun, dF_reFun, Complex.sub_re]

theorem back_toLp_ae (v : Plane.SC) :
    ⇑(Plane.back ℝ (v.toLp 2 (volume : Measure Plane.Euc))) =ᵐ[volume] fun x => (v x).re := by
  filter_upwards [Plane.back_ae ℝ (v.toLp 2 (volume : Measure Plane.Euc)),
    v.coeFn_toLp 2 (volume : Measure Plane.Euc)] with x h h'
  rw [h, h']
  simp [Plane.backScalar]

def schwartzVec (w : Fin 2 → Plane.SC) : Plane.HS ℝ :=
  WithLp.toLp 2 fun b => Plane.back ℝ ((w b).toLp 2 (volume : Measure Plane.Euc))

theorem schwartzVec_ae (w : Fin 2 → Plane.SC) (b : Fin 2) :
    ⇑(schwartzVec w b) =ᵐ[volume] reFun w b := back_toLp_ae (w b)

def lapVec (a : ℝ) (w : Fin 2 → Plane.SC) : Plane.HS ℝ :=
  schwartzVec fun b => Plane.lapShift a (w b)

theorem qCoord_lap (a : ℝ) (ha : 0 < a) (v : Plane.SC) :
    Plane.qCoord ℝ a ha (Plane.back ℝ ((Plane.lapShift a v).toLp 2 (volume : Measure Plane.Euc))) =
      Plane.back ℝ (v.toLp 2 (volume : Measure Plane.Euc)) := by
  rw [Plane.qCoord, Plane.realLift_back, Plane.qOp_lapShift]

theorem rCoord_lap (a : ℝ) (ha : 0 < a) (j : Fin 2) (v : Plane.SC) :
    Plane.rCoord ℝ a ha j
        (Plane.back ℝ ((Plane.lapShift a v).toLp 2 (volume : Measure Plane.Euc))) =
      Plane.back ℝ ((Plane.deriv j v).toLp 2 (volume : Measure Plane.Euc)) := by
  rw [Plane.rCoord, Plane.realLift_back, Plane.rOp_lapShift]

theorem diracQ_lapVec (a : ℝ) (ha : 0 < a) (w : Fin 2 → Plane.SC) :
    Plane.diracQ a ha (lapVec a w) = schwartzVec w := by
  refine PiLp.ext fun b => ?_
  rw [Plane.diracQ_apply]
  exact qCoord_lap a ha (w b)

theorem reflect_back (v : Plane.SC) :
    Plane.reflect ℝ (Plane.back ℝ (v.toLp 2 (volume : Measure Plane.Euc))) =
      Plane.back ℝ ((mirrorSC v).toLp 2 (volume : Measure Plane.Euc)) := by
  apply Lp.ext
  filter_upwards [Plane.reflect_ae ℝ (Plane.back ℝ (v.toLp 2 (volume : Measure Plane.Euc))),
    Plane.mirror_measurePreserving.quasiMeasurePreserving.ae_eq_comp (back_toLp_ae v),
    back_toLp_ae (mirrorSC v)] with x h1 h2 h3
  change Plane.back ℝ (v.toLp 2 (volume : Measure Plane.Euc)) (Plane.mirror x) =
    (v (Plane.mirror x)).re at h2
  rw [h1, h2, h3, mirrorSC_apply]

theorem rCoord_one_reflect (a : ℝ) (ha : 0 < a) (v : Plane.SC) :
    Plane.rCoord ℝ a ha 1 (Plane.reflect ℝ
        (Plane.back ℝ ((Plane.lapShift a v).toLp 2 (volume : Measure Plane.Euc)))) =
      -Plane.back ℝ ((mirrorSC (Plane.deriv 1 v)).toLp 2 (volume : Measure Plane.Euc)) := by
  rw [← reflect_back, ← rCoord_lap a ha 1 v, Plane.reflect_rCoord_one, neg_neg]

theorem back_toLp_sub (u v : Plane.SC) :
    Plane.back ℝ ((u - v).toLp 2 (volume : Measure Plane.Euc)) =
      Plane.back ℝ (u.toLp 2 (volume : Measure Plane.Euc)) -
        Plane.back ℝ (v.toLp 2 (volume : Measure Plane.Euc)) := by
  rw [Plane.toLp_sub, map_sub]

theorem back_toLp_neg (u : Plane.SC) :
    Plane.back ℝ ((-u).toLp 2 (volume : Measure Plane.Euc)) =
      -Plane.back ℝ (u.toLp 2 (volume : Measure Plane.Euc)) := by
  rw [show (-u).toLp 2 (volume : Measure Plane.Euc) = -u.toLp 2 (volume : Measure Plane.Euc) from
    map_neg (SchwartzMap.toLpCLM ℂ ℂ 2 volume) u, map_neg]

theorem diracR_lapVec (a : ℝ) (ha : 0 < a) (w : Fin 2 → Plane.SC) :
    Plane.diracR a ha (lapVec a w) = schwartzVec (alphaSC w) := by
  refine PiLp.ext fun b => ?_
  fin_cases b
  · change Plane.diracR a ha (lapVec a w) 0 = schwartzVec (alphaSC w) 0
    rw [Plane.diracR_apply_zero]
    change -Plane.rCoord ℝ a ha 0 (Plane.back ℝ
          ((Plane.lapShift a (w 1)).toLp 2 (volume : Measure Plane.Euc))) +
        Plane.rCoord ℝ a ha 1 (Plane.reflect ℝ (Plane.back ℝ
          ((Plane.lapShift a (w 1)).toLp 2 (volume : Measure Plane.Euc)))) =
      Plane.back ℝ ((-Plane.deriv 0 (w 1) - mirrorSC (Plane.deriv 1 (w 1))).toLp 2
        (volume : Measure Plane.Euc))
    rw [rCoord_lap, rCoord_one_reflect, back_toLp_sub, back_toLp_neg, sub_eq_add_neg]
  · change Plane.diracR a ha (lapVec a w) 1 = schwartzVec (alphaSC w) 1
    rw [Plane.diracR_apply_one]
    change Plane.rCoord ℝ a ha 0 (Plane.back ℝ
          ((Plane.lapShift a (w 0)).toLp 2 (volume : Measure Plane.Euc))) +
        Plane.rCoord ℝ a ha 1 (Plane.reflect ℝ (Plane.back ℝ
          ((Plane.lapShift a (w 0)).toLp 2 (volume : Measure Plane.Euc)))) =
      Plane.back ℝ ((Plane.deriv 0 (w 0) - mirrorSC (Plane.deriv 1 (w 0))).toLp 2
        (volume : Measure Plane.Euc))
    rw [rCoord_lap, rCoord_one_reflect, back_toLp_sub, sub_eq_add_neg]

theorem deriv_commute (u : Plane.SC) :
    Plane.deriv 0 (Plane.deriv 1 u) = Plane.deriv 1 (Plane.deriv 0 u) := by
  have h : 𝓕 (Plane.deriv 0 (Plane.deriv 1 u)) = 𝓕 (Plane.deriv 1 (Plane.deriv 0 u)) := by
    ext x
    rw [Plane.fourier_deriv, Plane.fourier_deriv, Plane.fourier_deriv, Plane.fourier_deriv]
    ring
  have h' := congrArg (fun f : Plane.SC => 𝓕⁻ f) h
  simpa only [FourierTransform.fourierInv_fourier_eq] using h'

theorem mirror_axis (j : Fin 2) : Plane.mirror (axis j) = signAxis j 1 • axis j := by
  have h := mir_shift j 1 0 1
  rw [zero_add, one_smul, mul_one] at h
  change Plane.mirror (axis j) = Plane.mirror 0 + signAxis j 1 • axis j at h
  rwa [map_zero, zero_add] at h

theorem deriv_mirrorSC (j : Fin 2) (v : Plane.SC) :
    Plane.deriv j (mirrorSC v) = ((signAxis j 1 : ℝ) : ℂ) • mirrorSC (Plane.deriv j v) := by
  ext x
  have e : Plane.basisDir j = axis j := EuclideanSpace.basisFun_apply (Fin 2) ℝ j
  have h : fderiv ℝ (mirrorSC v) x =
      (fderiv ℝ v (Plane.mirror x)).comp
        (Plane.mirror.toContinuousLinearEquiv : Plane.Euc →L[ℝ] Plane.Euc) := by
    have h' := Plane.mirror.toContinuousLinearEquiv.comp_right_fderiv (f := v) (x := x)
    exact h'
  rw [smul_apply, mirrorSC_apply, Plane.deriv_apply, Plane.deriv_apply, h, e]
  change fderiv ℝ v (Plane.mirror x) (Plane.mirror (axis j)) = _
  rw [mirror_axis, map_smul, smul_eq_mul, Complex.real_smul]

theorem mirrorSC_mirrorSC (v : Plane.SC) : mirrorSC (mirrorSC v) = v := by
  ext x
  rw [mirrorSC_apply, mirrorSC_apply, Plane.mirror_mirror]

theorem mirrorSC_sub (u v : Plane.SC) : mirrorSC (u - v) = mirrorSC u - mirrorSC v :=
  map_sub (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ Plane.mirror.toContinuousLinearEquiv) u v

theorem mirrorSC_neg (u : Plane.SC) : mirrorSC (-u) = -mirrorSC u :=
  map_neg (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ Plane.mirror.toContinuousLinearEquiv) u

theorem deriv_sub (j : Fin 2) (u v : Plane.SC) :
    Plane.deriv j (u - v) = Plane.deriv j u - Plane.deriv j v := by
  have h := Plane.deriv_add j (u - v) v
  rw [sub_add_cancel] at h
  rw [h, add_sub_cancel_right]

theorem deriv_neg (j : Fin 2) (u : Plane.SC) : Plane.deriv j (-u) = -Plane.deriv j u := by
  have h := Plane.deriv_smul j (-1) u
  rwa [neg_one_smul, neg_one_smul] at h

theorem alphaSC_alphaSC (w : Fin 2 → Plane.SC) (b : Fin 2) :
    alphaSC (alphaSC w) b =
      -Plane.deriv 0 (Plane.deriv 0 (w b)) - Plane.deriv 1 (Plane.deriv 1 (w b)) := by
  have s0 : ((signAxis 0 1 : ℝ) : ℂ) = 1 := by simp [signAxis]
  have s1 : ((signAxis 1 1 : ℝ) : ℂ) = -1 := by simp [signAxis]
  have m0 (v : Plane.SC) : Plane.deriv 0 (mirrorSC v) = mirrorSC (Plane.deriv 0 v) := by
    rw [deriv_mirrorSC, s0, one_smul]
  have m1 (v : Plane.SC) : Plane.deriv 1 (mirrorSC v) = -mirrorSC (Plane.deriv 1 v) := by
    rw [deriv_mirrorSC, s1, neg_one_smul]
  fin_cases b
  · change -Plane.deriv 0 (Plane.deriv 0 (w 0) - mirrorSC (Plane.deriv 1 (w 0))) -
      mirrorSC (Plane.deriv 1 (Plane.deriv 0 (w 0) - mirrorSC (Plane.deriv 1 (w 0)))) =
      -Plane.deriv 0 (Plane.deriv 0 (w 0)) - Plane.deriv 1 (Plane.deriv 1 (w 0))
    rw [deriv_sub, deriv_sub, m0, m1, mirrorSC_sub, mirrorSC_neg, mirrorSC_mirrorSC,
      deriv_commute (w 0)]
    abel
  · change Plane.deriv 0 (-Plane.deriv 0 (w 1) - mirrorSC (Plane.deriv 1 (w 1))) -
      mirrorSC (Plane.deriv 1 (-Plane.deriv 0 (w 1) - mirrorSC (Plane.deriv 1 (w 1)))) =
      -Plane.deriv 0 (Plane.deriv 0 (w 1)) - Plane.deriv 1 (Plane.deriv 1 (w 1))
    rw [deriv_sub, deriv_sub, deriv_neg, deriv_neg, m0, m1, mirrorSC_sub, mirrorSC_neg,
      mirrorSC_neg, mirrorSC_mirrorSC, deriv_commute (w 1)]
    abel

theorem lapVec_sub (a : ℝ) (ha : 0 < a) (w : Fin 2 → Plane.SC) (b : Fin 2) :
    ⇑((lapVec a w - (a ^ 2) • Plane.diracQ a ha (lapVec a w)) b) =ᵐ[volume]
      alphaFun (reFun (alphaSC w)) b := by
  have e : (lapVec a w - (a ^ 2) • Plane.diracQ a ha (lapVec a w)) b =
      Plane.back ℝ ((Plane.lapShift a (w b)).toLp 2 (volume : Measure Plane.Euc)) -
        (a ^ 2) • Plane.back ℝ ((w b).toLp 2 (volume : Measure Plane.Euc)) := by
    rw [diracQ_lapVec]
    rfl
  rw [e]
  filter_upwards [Lp.coeFn_sub
      (Plane.back ℝ ((Plane.lapShift a (w b)).toLp 2 (volume : Measure Plane.Euc)))
      ((a ^ 2) • Plane.back ℝ ((w b).toLp 2 (volume : Measure Plane.Euc))),
    Lp.coeFn_smul (a ^ 2) (Plane.back ℝ ((w b).toLp 2 (volume : Measure Plane.Euc))),
    back_toLp_ae (Plane.lapShift a (w b)), back_toLp_ae (w b)] with x h1 h2 h3 h4
  rw [h1, Pi.sub_apply, h2, Pi.smul_apply, h3, h4, alphaFun_reFun, alphaSC_alphaSC]
  have e' : Plane.lapShift a (w b) x = ((a ^ 2 : ℝ) : ℂ) * w b x +
      (-(Plane.deriv 0 (Plane.deriv 0 (w b)) x) - Plane.deriv 1 (Plane.deriv 1 (w b)) x) := by
    rw [Plane.lapShift, Fin.sum_univ_two, sub_apply, smul_apply,
      add_apply, smul_eq_mul]
    ring
  rw [e', Complex.add_re, Complex.re_ofReal_mul, smul_eq_mul, sub_apply,
    neg_apply]
  ring

theorem dense_lapVec (a : ℝ) (ha : 0 < a) :
    DenseRange (lapVec a : (Fin 2 → Plane.SC) → Plane.HS ℝ) := by
  have h1 : DenseRange fun v : Plane.SC =>
      Plane.back ℝ ((Plane.lapShift a v).toLp 2 (volume : Measure Plane.Euc)) := by
    have hb : Function.Surjective (Plane.back ℝ) := fun x =>
      ⟨Plane.front ℝ x, Plane.back_front ℝ x⟩
    exact hb.denseRange.comp (Plane.dense_lapShift a ha) (Plane.back ℝ).continuous
  have h2 : DenseRange (Pi.map fun (_ : Fin 2) (v : Plane.SC) =>
      Plane.back ℝ ((Plane.lapShift a v).toLp 2 (volume : Measure Plane.Euc))) :=
    DenseRange.piMap fun _ => h1
  have h3 : Function.Surjective fun y : Fin 2 → Plane.EucL2 ℝ =>
      (WithLp.toLp 2 y : Plane.HS ℝ) := fun x => ⟨x.ofLp, rfl⟩
  exact h3.denseRange.comp h2 (PiLp.continuous_toLp 2 _)

theorem hQ_identity (i ε : Fin 2) (φ : CompactC1) (h : Parity ε φ) (a : ℝ) (ha : 0 < a) :
    (resolvent a ha).comp ((connK i ε φ).comp (Plane.diracQ a ha)) =
      (resolventD a ha).comp ((connT i ε φ).comp (Plane.diracQ a ha)) -
        (resolvent a ha).comp ((connT i ε φ).comp (sig i • Plane.diracR a ha)) := by
  have key (w : Fin 2 → Plane.SC) :
      resolvent a ha (connK i ε φ (Plane.diracQ a ha (lapVec a w))) =
        resolventD a ha (connT i ε φ (Plane.diracQ a ha (lapVec a w))) -
          resolvent a ha (connT i ε φ (sig i • Plane.diracR a ha (lapVec a w))) := by
    rw [diracQ_lapVec, diracR_lapVec]
    have m := connection_mem i ε φ h (reFun w) (contDiff_reFun w) (schwartzVec w)
      (schwartzVec (alphaSC w)) (schwartzVec_ae w) (fun b =>
        (schwartzVec_ae (alphaSC w) b).trans (Eventually.of_forall fun x =>
          (alphaFun_reFun w b x).symm))
    have g := (graph_resolvent a ha m).1
    rw [map_add, map_smul] at g
    rw [map_smul, map_smul, ← g]
    abel
  refine ContinuousLinearMap.coeFn_injective ((dense_lapVec a ha).equalizer
    (ContinuousLinearMap.continuous _) (ContinuousLinearMap.continuous _) (funext key))

theorem hR_identity (i ε : Fin 2) (φ : CompactC1) (h : Parity ε φ) (a : ℝ) (ha : 0 < a) :
    (resolventD a ha).comp ((connK i ε φ).comp (sig i • Plane.diracR a ha)) =
      ((1 : HZ →L[ℝ] HZ) - (a ^ 2) • resolvent a ha).comp
          ((connT i ε φ).comp (sig i • Plane.diracR a ha)) -
        (resolventD a ha).comp ((connT i ε φ).comp
          ((1 : Plane.SOp ℝ) - (a ^ 2) • Plane.diracQ a ha)) := by
  have key (w : Fin 2 → Plane.SC) :
      resolventD a ha (connK i ε φ (sig i • Plane.diracR a ha (lapVec a w))) =
        (connT i ε φ (sig i • Plane.diracR a ha (lapVec a w)) - (a ^ 2) •
            resolvent a ha (connT i ε φ (sig i • Plane.diracR a ha (lapVec a w)))) -
          resolventD a ha (connT i ε φ
            (lapVec a w - (a ^ 2) • Plane.diracQ a ha (lapVec a w))) := by
    have m := connection_mem i ε φ h (reFun (alphaSC w)) (contDiff_reFun (alphaSC w))
      (Plane.diracR a ha (lapVec a w))
      (lapVec a w - (a ^ 2) • Plane.diracQ a ha (lapVec a w))
      (fun b => by
        rw [diracR_lapVec]
        exact schwartzVec_ae (alphaSC w) b)
      (lapVec_sub a ha w)
    have g := (graph_resolvent a ha m).2
    rw [map_add, map_smul] at g
    rw [map_smul, map_smul, map_smul, map_smul]
    have g' := congrArg (fun z : HZ => sig i • z) g
    simp only [smul_add, smul_sub, smul_smul, sig_mul_self, one_smul] at g'
    rw [eq_sub_iff_add_eq, g', smul_smul (a ^ 2), mul_comm (a ^ 2)]
  refine ContinuousLinearMap.coeFn_injective ((dense_lapVec a ha).equalizer
    (ContinuousLinearMap.continuous _) (ContinuousLinearMap.continuous _) (funext key))

end Bost.KK.Bott11.Osc
