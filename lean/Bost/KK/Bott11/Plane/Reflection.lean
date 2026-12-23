module

public import Bost.KK.Bott11.Plane.RealForm

@[expose] public section

noncomputable section
open scoped ENNReal InnerProductSpace BoundedContinuousFunction FourierTransform SchwartzMap
open MeasureTheory Filter ContinuousLinearMap

namespace Bost.KK.Bott11.Plane

set_option backward.isDefEq.respectTransparency false

def mirror : Euc ≃ₗᵢ[ℝ] Euc :=
  LinearIsometryEquiv.piLpCongrRight 2
    (fun i : Fin 2 => if i = 0 then LinearIsometryEquiv.refl ℝ ℝ else LinearIsometryEquiv.neg ℝ)

theorem mirror_zero (x : Euc) : mirror x 0 = x 0 := by
  simp [mirror, LinearIsometryEquiv.piLpCongrRight_apply]

theorem mirror_one (x : Euc) : mirror x 1 = -x 1 := by
  simp [mirror, LinearIsometryEquiv.piLpCongrRight_apply]

theorem mirror_mirror (x : Euc) : mirror (mirror x) = x := by
  apply PiLp.ext
  intro i
  fin_cases i
  · change mirror (mirror x) 0 = x 0
    rw [mirror_zero, mirror_zero]
  · change mirror (mirror x) 1 = x 1
    rw [mirror_one, mirror_one, neg_neg]

theorem mirror_measurePreserving : MeasurePreserving mirror (volume : Measure Euc) volume :=
  mirror.measurePreserving

variable (𝕜 : Type*) [RCLike 𝕜]

def reflect : EucL2 𝕜 →L[𝕜] EucL2 𝕜 :=
  (Lp.compMeasurePreservingₗᵢ 𝕜 mirror mirror_measurePreserving).toContinuousLinearMap

theorem reflect_ae (x : EucL2 𝕜) : ⇑(reflect 𝕜 x) =ᵐ[volume] fun t => x (mirror t) :=
  Lp.coeFn_compMeasurePreserving _ _

theorem reflect_reflect (x : EucL2 𝕜) : reflect 𝕜 (reflect 𝕜 x) = x := by
  apply Lp.ext
  filter_upwards [reflect_ae 𝕜 (reflect 𝕜 x),
    (reflect_ae 𝕜 x).comp_tendsto mirror_measurePreserving.quasiMeasurePreserving.tendsto_ae]
    with t h h'
  change reflect 𝕜 x (mirror t) = x (mirror (mirror t)) at h'
  rw [h, h', mirror_mirror]

theorem reflect_norm (x : EucL2 𝕜) : ‖reflect 𝕜 x‖ = ‖x‖ :=
  (Lp.compMeasurePreservingₗᵢ 𝕜 mirror mirror_measurePreserving).norm_map x

theorem reflect_star : star (reflect 𝕜) = reflect 𝕜 := by
  symm
  rw [star_eq_adjoint, eq_adjoint_iff]
  intro x y
  have h := (Lp.compMeasurePreservingₗᵢ 𝕜 mirror mirror_measurePreserving (E := 𝕜) (p := 2)).inner_map_map
    x (reflect 𝕜 y)
  change ⟪reflect 𝕜 x, reflect 𝕜 (reflect 𝕜 y)⟫_𝕜 = ⟪x, reflect 𝕜 y⟫_𝕜 at h
  rwa [reflect_reflect] at h

def mirrored (f : Euc →ᵇ 𝕜) : Euc →ᵇ 𝕜 :=
  f.compContinuous ⟨mirror, mirror.continuous⟩

theorem mirrored_apply (f : Euc →ᵇ 𝕜) (t : Euc) : mirrored 𝕜 f t = f (mirror t) := rfl

theorem reflect_mulOp (f : Euc →ᵇ 𝕜) (x : EucL2 𝕜) :
    reflect 𝕜 (mulOp f x) = mulOp (mirrored 𝕜 f) (reflect 𝕜 x) := by
  apply Lp.ext
  filter_upwards [reflect_ae 𝕜 (mulOp f x),
    (mulOp_ae f x).comp_tendsto mirror_measurePreserving.quasiMeasurePreserving.tendsto_ae,
    mulOp_ae (mirrored 𝕜 f) (reflect 𝕜 x), reflect_ae 𝕜 x] with t h h1 h2 h3
  change mulOp f x (mirror t) = f (mirror t) * x (mirror t) at h1
  rw [h, h1, h2, h3, mirrored_apply]

theorem fourier_reflect (x : H) : fourierEquiv (reflect ℂ x) = reflect ℂ (fourierEquiv x) := by
  refine DenseRange.induction_on
    (p := fun x : H => fourierEquiv (reflect ℂ x) = reflect ℂ (fourierEquiv x))
    (SchwartzMap.denseRange_toLpCLM (E := Euc) (F := ℂ) (p := 2) (μ := volume) ENNReal.ofNat_ne_top)
    x ?_ ?_
  · exact isClosed_eq (fourierEquiv.continuous.comp (reflect ℂ).continuous)
      ((reflect ℂ).continuous.comp fourierEquiv.continuous)
  intro f
  change fourierEquiv (reflect ℂ (f.toLp 2)) = reflect ℂ (fourierEquiv (f.toLp 2))
  let g := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ mirror.toContinuousLinearEquiv f
  have hg : reflect ℂ (f.toLp 2) = g.toLp 2 := by
    apply Lp.ext
    filter_upwards [reflect_ae ℂ (f.toLp 2),
      (f.coeFn_toLp 2).comp_tendsto mirror_measurePreserving.quasiMeasurePreserving.tendsto_ae,
      g.coeFn_toLp 2] with t h h1 h2
    change (f.toLp 2 : H) (mirror t) = f (mirror t) at h1
    rw [h, h1, h2]
    rfl
  rw [hg]
  change 𝓕 (g.toLp 2) = reflect ℂ (𝓕 (f.toLp 2))
  rw [SchwartzMap.toLp_fourier_eq, SchwartzMap.toLp_fourier_eq]
  apply Lp.ext
  filter_upwards [(𝓕 g).coeFn_toLp 2, reflect_ae ℂ ((𝓕 f).toLp 2),
    ((𝓕 f).coeFn_toLp 2).comp_tendsto mirror_measurePreserving.quasiMeasurePreserving.tendsto_ae]
    with t h h1 h2
  change ((𝓕 f).toLp 2 : H) (mirror t) = (𝓕 f) (mirror t) at h2
  rw [h, h1, h2]
  exact Real.fourier_comp_linearIsometry mirror f t

theorem reflect_multiplier (f : Euc →ᵇ ℂ) (x : H) :
    reflect ℂ (multiplier f x) = multiplier (mirrored ℂ f) (reflect ℂ x) := by
  apply fourierEquiv.injective
  rw [fourier_reflect,
    show fourierEquiv (multiplier f x) = mulOp f (fourierEquiv x) from transfer_repr _ _,
    show fourierEquiv (multiplier (mirrored ℂ f) (reflect ℂ x)) =
      mulOp (mirrored ℂ f) (fourierEquiv (reflect ℂ x)) from transfer_repr _ _,
    fourier_reflect, reflect_mulOp]

theorem norm_freq_mirror (x : Euc) : ‖freq (mirror x)‖ = ‖freq x‖ := by
  unfold freq
  rw [norm_smul, norm_smul, mirror.norm_map]

theorem denom_mirror (a : ℝ) (x : Euc) : denom a (mirror x) = denom a x := by
  unfold denom
  rw [norm_freq_mirror]

theorem freq_mirror_zero (x : Euc) : freq (mirror x) 0 = freq x 0 := by
  rw [freq_apply, freq_apply, mirror_zero]

theorem freq_mirror_one (x : Euc) : freq (mirror x) 1 = -freq x 1 := by
  rw [freq_apply, freq_apply, mirror_one, mul_neg]

theorem mirrored_fSymbol_zero : mirrored ℂ (fSymbol 0) = fSymbol 0 := by
  ext x
  change fVal 0 (mirror x) = fVal 0 x
  rw [fVal, fVal, freq_mirror_zero, denom_mirror]

theorem mirrored_fSymbol_one : mirrored ℂ (fSymbol 1) = (-1 : ℂ) • fSymbol 1 := by
  ext x
  change fVal 1 (mirror x) = (-1 : ℂ) * fVal 1 x
  rw [fVal, fVal, freq_mirror_one, denom_mirror, neg_div, Complex.ofReal_neg, neg_mul, neg_one_mul]

theorem mirrored_qSymbol (a : ℝ) (ha : 0 < a) : mirrored ℂ (qSymbol a ha) = qSymbol a ha := by
  ext x
  change qVal a (mirror x) = qVal a x
  rw [qVal, qVal, denom_mirror]

theorem front_reflect (x : EucL2 𝕜) : front 𝕜 (reflect 𝕜 x) = reflect ℂ (front 𝕜 x) := by
  apply Lp.ext
  filter_upwards [front_ae 𝕜 (reflect 𝕜 x), reflect_ae 𝕜 x, reflect_ae ℂ (front 𝕜 x),
    (front_ae 𝕜 x).comp_tendsto mirror_measurePreserving.quasiMeasurePreserving.tendsto_ae]
    with t h h1 h2 h3
  change front 𝕜 x (mirror t) = frontScalar 𝕜 (x (mirror t)) at h3
  rw [h, h1, h2, h3]

theorem reflect_coord_zero (x : EucL2 𝕜) :
    reflect 𝕜 (coord 𝕜 0 x) = coord 𝕜 0 (reflect 𝕜 x) := by
  apply front_injective 𝕜
  rw [front_reflect, coord_front, coord_front, front_reflect, diracCoord, reflect_multiplier,
    mirrored_fSymbol_zero]

theorem reflect_coord_one (x : EucL2 𝕜) :
    reflect 𝕜 (coord 𝕜 1 x) = -coord 𝕜 1 (reflect 𝕜 x) := by
  apply front_injective 𝕜
  rw [front_reflect, coord_front, map_neg, coord_front, front_reflect, diracCoord,
    reflect_multiplier, mirrored_fSymbol_one, multiplier_smul]
  exact congrArg (fun T : H →L[ℂ] H => T (reflect ℂ (front 𝕜 x)))
    (neg_one_smul ℂ (multiplier (fSymbol 1)))

theorem reflect_qCoord (a : ℝ) (ha : 0 < a) (x : EucL2 𝕜) :
    reflect 𝕜 (qCoord 𝕜 a ha x) = qCoord 𝕜 a ha (reflect 𝕜 x) := by
  apply front_injective 𝕜
  rw [front_reflect, qCoord_front, qCoord_front, front_reflect, qOp, reflect_multiplier,
    mirrored_qSymbol]

end Bost.KK.Bott11.Plane
