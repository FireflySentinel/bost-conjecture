module

public import Bost.KK.Bott11.Plane.Fourier
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section

noncomputable section
open scoped ENNReal InnerProductSpace BoundedContinuousFunction FourierTransform SchwartzMap ComplexConjugate
open MeasureTheory Filter ContinuousLinearMap

namespace Bost.KK.Bott11.Plane

set_option backward.isDefEq.respectTransparency false

variable (𝕜 : Type*) [RCLike 𝕜]

def frontScalar : 𝕜 →L[ℝ] ℂ := RCLike.map 𝕜 ℂ
def backScalar : ℂ →L[ℝ] 𝕜 := RCLike.map ℂ 𝕜

theorem frontScalar_norm (z : 𝕜) : ‖frontScalar 𝕜 z‖ = ‖z‖ := RCLike.norm_to_complex z

theorem frontScalar_mul (a b : 𝕜) : frontScalar 𝕜 (a*b) = frontScalar 𝕜 a*frontScalar 𝕜 b := by
  obtain h | h := RCLike.I_eq_zero_or_im_I_eq_one (K := 𝕜)
  · simp [frontScalar,RCLike.map_apply,RCLike.im_eq_zero h,RCLike.mul_re]
  · exact (RCLike.complexRingEquiv h).map_mul a b

theorem frontScalar_star (z : 𝕜) : frontScalar 𝕜 (star z) = star (frontScalar 𝕜 z) := by
  simp [frontScalar,RCLike.map_apply,RCLike.star_def,mul_neg]

theorem backScalar_frontScalar (z : 𝕜) : backScalar 𝕜 (frontScalar 𝕜 z) = z := by
  simp [frontScalar,backScalar,RCLike.map_apply]

theorem frontScalar_backScalar_complex (h : RCLike.im (RCLike.I : 𝕜)=1) (z : ℂ) :
    frontScalar 𝕜 (backScalar 𝕜 z) = z := (RCLike.complexRingEquiv h).apply_symm_apply z

theorem frontScalar_backScalar_real (h : (RCLike.I : 𝕜)=0) (z : ℂ) (hz : star z = z) :
    frontScalar 𝕜 (backScalar 𝕜 z) = z := by
  have hi : z.im = 0 := by have := congrArg Complex.im hz; simp at this; linarith
  apply Complex.ext <;> simp [frontScalar,backScalar,RCLike.map_apply,h,hi]

def front : EucL2 𝕜 →L[ℝ] H := (frontScalar 𝕜).compLpL 2 volume
def back : H →L[ℝ] EucL2 𝕜 := (backScalar 𝕜).compLpL 2 volume

def conjOp : H →L[ℝ] H := (Complex.conjCLE : ℂ →L[ℝ] ℂ).compLpL 2 volume

theorem front_ae (x : EucL2 𝕜) : ⇑(front 𝕜 x) =ᵐ[volume] fun t => frontScalar 𝕜 (x t) := coeFn_compLpL _ _
theorem back_ae (x : H) : ⇑(back 𝕜 x) =ᵐ[volume] fun t => backScalar 𝕜 (x t) := coeFn_compLpL _ _
theorem conjOp_ae (x : H) : ⇑(conjOp x) =ᵐ[volume] fun t => star (x t) := coeFn_compLpL _ _

theorem back_front (x : EucL2 𝕜) : back 𝕜 (front 𝕜 x) = x := by
  apply Lp.ext
  filter_upwards [back_ae 𝕜 (front 𝕜 x),front_ae 𝕜 x] with t h h'
  rw [h,h',backScalar_frontScalar]

theorem front_injective : Function.Injective (front 𝕜) := fun x y h => by
  simpa only [back_front] using congrArg (back 𝕜) h

theorem front_smul (a : 𝕜) (x : EucL2 𝕜) : front 𝕜 (a • x) = frontScalar 𝕜 a • front 𝕜 x := by
  apply Lp.ext
  filter_upwards [front_ae 𝕜 (a • x),front_ae 𝕜 x,Lp.coeFn_smul a x,Lp.coeFn_smul (frontScalar 𝕜 a) (front 𝕜 x)] with t h h1 h2 h3
  rw [h,h2,h3,Pi.smul_apply,Pi.smul_apply,h1,smul_eq_mul,smul_eq_mul,frontScalar_mul]

theorem front_conj_real (h : (RCLike.I : 𝕜)=0) (x : EucL2 𝕜) : conjOp (front 𝕜 x) = front 𝕜 x := by
  apply Lp.ext
  filter_upwards [conjOp_ae (front 𝕜 x),front_ae 𝕜 x] with t h1 h2
  rw [h1,h2]
  simp [frontScalar,RCLike.map_apply,RCLike.im_eq_zero h]

theorem front_back_of_conj (x : H) (h : (RCLike.I : 𝕜)=0 → conjOp x=x) : front 𝕜 (back 𝕜 x) = x := by
  apply Lp.ext
  obtain hh | hh := RCLike.I_eq_zero_or_im_I_eq_one (K := 𝕜)
  · have hx : ⇑x =ᵐ[volume] fun t => star (x t) := by
      have hx := conjOp_ae x
      rw [h hh] at hx
      exact hx
    filter_upwards [front_ae 𝕜 (back 𝕜 x),back_ae 𝕜 x,hx] with t h1 h2 h3
    rw [h1,h2,frontScalar_backScalar_real 𝕜 hh _ h3.symm]
  · filter_upwards [front_ae 𝕜 (back 𝕜 x),back_ae 𝕜 x] with t h1 h2
    rw [h1,h2,frontScalar_backScalar_complex 𝕜 hh]

theorem front_inner (x y : EucL2 𝕜) : ⟪front 𝕜 x,front 𝕜 y⟫_ℂ = frontScalar 𝕜 ⟪x,y⟫_𝕜 := by
  rw [MeasureTheory.L2.inner_def,MeasureTheory.L2.inner_def,← (frontScalar 𝕜).integral_comp_comm (MeasureTheory.L2.integrable_inner x y)]
  apply integral_congr_ae
  filter_upwards [front_ae 𝕜 x,front_ae 𝕜 y] with t h1 h2
  simp only [h1,h2,RCLike.inner_apply,frontScalar_mul]
  change frontScalar 𝕜 (y t) * star (frontScalar 𝕜 (x t)) = frontScalar 𝕜 (y t) * frontScalar 𝕜 (star (x t))
  rw [frontScalar_star]


def reflectOp : H →L[ℝ] H := (Lp.compMeasurePreservingₗᵢ ℝ (fun x : Euc => -x) (Measure.measurePreserving_neg (volume : Measure Euc))).toContinuousLinearMap

theorem reflectOp_ae (x : H) : ⇑(reflectOp x) =ᵐ[volume] fun t => x (-t) := Lp.coeFn_compMeasurePreserving _ _

def reflectedConj : H →L[ℝ] H := conjOp.comp reflectOp

theorem reflectedConj_ae (x : H) : ⇑(reflectedConj x) =ᵐ[volume] fun t => star (x (-t)) := by
  filter_upwards [conjOp_ae (reflectOp x),reflectOp_ae x] with t h h'
  change conjOp (reflectOp x) t = _
  rw [h,h']

theorem fourier_conj_point (f : Euc → ℂ) (t : Euc) :
    𝓕 (fun x => star (f x)) t = star (𝓕 f (-t)) := by
  simp only [Real.fourier_eq',smul_eq_mul]
  change _ = Complex.conjLIE.toLinearIsometry _
  rw [← Complex.conjLIE.toLinearIsometry.integral_comp_comm]
  apply integral_congr_ae
  filter_upwards with x
  change Complex.exp (↑(-2*Real.pi*⟪x,t⟫_ℝ)*Complex.I)*conj (f x) = conj (Complex.exp (↑(-2*Real.pi*⟪x,-t⟫_ℝ)*Complex.I)*f x)
  rw [map_mul,← Complex.exp_conj,inner_neg_right]
  congr 2
  push_cast
  simp
  ring_nf
  exact Or.inl (show (2:ℂ) = star (2:ℂ) from (star_ofNat 2).symm)

theorem fourier_conj (x : H) : fourierEquiv (conjOp x) = reflectedConj (fourierEquiv x) := by
  refine DenseRange.induction_on (p := fun x : H => fourierEquiv (conjOp x) = reflectedConj (fourierEquiv x)) (SchwartzMap.denseRange_toLpCLM (E := Euc) (F := ℂ) (p := 2) (μ := volume) ENNReal.ofNat_ne_top) x ?_ ?_
  · exact isClosed_eq (fourierEquiv.continuous.comp conjOp.continuous) (reflectedConj.continuous.comp fourierEquiv.continuous)
  intro f
  change fourierEquiv (conjOp (f.toLp 2)) = reflectedConj (fourierEquiv (f.toLp 2))
  let g := f.postcompCLM (Complex.conjCLE : ℂ →L[ℝ] ℂ)
  have hg : conjOp (f.toLp 2) = g.toLp 2 := by
    apply Lp.ext
    filter_upwards [conjOp_ae (f.toLp 2),f.coeFn_toLp 2,g.coeFn_toLp 2] with t h h1 h2
    rw [h,h1,h2]
    rfl
  rw [hg]
  change 𝓕 (g.toLp 2) = reflectedConj (𝓕 (f.toLp 2))
  rw [SchwartzMap.toLp_fourier_eq,SchwartzMap.toLp_fourier_eq]
  apply Lp.ext
  filter_upwards [(𝓕 g).coeFn_toLp 2,reflectedConj_ae ((𝓕 f).toLp 2),((𝓕 f).coeFn_toLp 2).comp_tendsto (Measure.measurePreserving_neg (volume : Measure Euc)).quasiMeasurePreserving.tendsto_ae] with t h h1 h2
  change ((𝓕 f).toLp 2 : H) (-t) = (𝓕 f) (-t) at h2
  rw [h,h1,h2]
  exact fourier_conj_point f t

def preservesReal (T : H →L[ℂ] H) : Prop := ∀ x, conjOp (T x) = T (conjOp x)

theorem multiplier_conj (f : Euc →ᵇ ℂ) (hf : ∀ x, star (f (-x)) = f x) : preservesReal (multiplier f) := by
  intro x
  apply fourierEquiv.injective
  rw [fourier_conj,show fourierEquiv (multiplier f (conjOp x)) = mulOp f (fourierEquiv (conjOp x)) from transfer_repr _ _,fourier_conj]
  apply Lp.ext
  filter_upwards [reflectedConj_ae (fourierEquiv (multiplier f x)),(multiplier_ae f x).comp_tendsto (Measure.measurePreserving_neg (volume : Measure Euc)).quasiMeasurePreserving.tendsto_ae,mulOp_ae f (reflectedConj (fourierEquiv x)),reflectedConj_ae (fourierEquiv x)] with t h h1 h2 h3
  change fourierEquiv (multiplier f x) (-t) = f (-t)*fourierEquiv x (-t) at h1
  rw [h,h1,h2,h3,star_mul,hf]
  ring

theorem denom_neg (a : ℝ) (x : Euc) : denom a (-x) = denom a x := by simp [denom,freq]

theorem diracCoord_conj (j : Fin 2) : preservesReal (diracCoord j) := by
  apply multiplier_conj
  intro x
  change star (fVal j (-x)) = fVal j x
  simp [fVal,freq,denom_neg,neg_div]

theorem qOp_conj (a : ℝ) (ha : 0 < a) : preservesReal (qOp a ha) := by
  apply multiplier_conj
  intro x
  change star (qVal a (-x)) = qVal a x
  simp [qVal,denom_neg]

theorem rOp_conj (a : ℝ) (ha : 0 < a) (j : Fin 2) : preservesReal (rOp a ha j) := by
  apply multiplier_conj
  intro x
  change star (rVal a j (-x)) = rVal a j x
  simp [rVal,freq,denom_neg,neg_div]

theorem front_lift_value (T : H →L[ℂ] H) (hT : preservesReal T) (x : EucL2 𝕜) :
    front 𝕜 (back 𝕜 (T (front 𝕜 x))) = T (front 𝕜 x) := by
  apply front_back_of_conj
  intro h
  rw [hT,front_conj_real 𝕜 h]

def realLift (T : H →L[ℂ] H) (hT : preservesReal T) : EucL2 𝕜 →L[𝕜] EucL2 𝕜 where
  toFun := fun x => back 𝕜 (T (front 𝕜 x))
  map_add' x y := by simp
  map_smul' a x := by
    apply front_injective 𝕜
    change front 𝕜 (back 𝕜 (T (front 𝕜 (a • x)))) = front 𝕜 (a • back 𝕜 (T (front 𝕜 x)))
    rw [front_lift_value 𝕜 T hT,front_smul,front_smul,front_lift_value 𝕜 T hT,map_smul]
  cont := (back 𝕜).continuous.comp (T.continuous.comp (front 𝕜).continuous)

theorem realLift_front (T : H →L[ℂ] H) (hT : preservesReal T) (x : EucL2 𝕜) :
    front 𝕜 (realLift 𝕜 T hT x) = T (front 𝕜 x) := front_lift_value 𝕜 T hT x

theorem realLift_compact (T : H →L[ℂ] H) (hT : preservesReal T) (h : IsCompactOperator T) :
    IsCompactOperator (realLift 𝕜 T hT) := (h.comp_clm (front 𝕜)).clm_comp (back 𝕜)

theorem front_norm (x : EucL2 𝕜) : ‖front 𝕜 x‖ = ‖x‖ := by
  rw [Lp.norm_def,Lp.norm_def]
  congr 1
  apply eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _)
  filter_upwards [front_ae 𝕜 x] with t h
  rw [h,frontScalar_norm]

theorem realLift_norm (T : H →L[ℂ] H) (hT : preservesReal T) : ‖realLift 𝕜 T hT‖ ≤ ‖T‖ := by
  apply opNorm_le_bound _ (norm_nonneg _) fun x => ?_
  rw [← front_norm 𝕜 (realLift 𝕜 T hT x),realLift_front,← front_norm 𝕜 x]
  exact T.le_opNorm _

def coord (j : Fin 2) : EucL2 𝕜 →L[𝕜] EucL2 𝕜 := realLift 𝕜 (diracCoord j) (diracCoord_conj j)
def qCoord (a : ℝ) (ha : 0 < a) : EucL2 𝕜 →L[𝕜] EucL2 𝕜 := realLift 𝕜 (qOp a ha) (qOp_conj a ha)
def rCoord (a : ℝ) (ha : 0 < a) (j : Fin 2) : EucL2 𝕜 →L[𝕜] EucL2 𝕜 := realLift 𝕜 (rOp a ha j) (rOp_conj a ha j)

theorem coord_front (j : Fin 2) (x : EucL2 𝕜) : front 𝕜 (coord 𝕜 j x) = diracCoord j (front 𝕜 x) := realLift_front 𝕜 _ _ _
theorem qCoord_front (a : ℝ) (ha : 0 < a) (x : EucL2 𝕜) : front 𝕜 (qCoord 𝕜 a ha x) = qOp a ha (front 𝕜 x) := realLift_front 𝕜 _ _ _
theorem rCoord_front (a : ℝ) (ha : 0 < a) (j : Fin 2) (x : EucL2 𝕜) : front 𝕜 (rCoord 𝕜 a ha j x) = rOp a ha j (front 𝕜 x) := realLift_front 𝕜 _ _ _

theorem coord_commute (i j : Fin 2) : Commute (coord 𝕜 i) (coord 𝕜 j) := by
  ext1 x
  apply front_injective 𝕜
  change front 𝕜 (coord 𝕜 i (coord 𝕜 j x)) = front 𝕜 (coord 𝕜 j (coord 𝕜 i x))
  rw [coord_front,coord_front,coord_front,coord_front]
  exact congrArg (fun T : H →L[ℂ] H => T (front 𝕜 x)) (diracCoord_commute i j).eq

theorem coord_star (j : Fin 2) : star (coord 𝕜 j) = -coord 𝕜 j := by
  symm
  rw [star_eq_adjoint,eq_adjoint_iff]
  intro x y
  apply (show Function.Injective (frontScalar 𝕜) from fun a b h => by have hh := congrArg (backScalar 𝕜) h; simpa only [backScalar_frontScalar] using hh)
  rw [← front_inner,← front_inner,neg_apply,map_neg,coord_front,coord_front,← neg_apply,← diracCoord_star,star_eq_adjoint,adjoint_inner_left]

theorem coord_square_sum : 1 + ∑ j, coord 𝕜 j * coord 𝕜 j = qCoord 𝕜 1 zero_lt_one := by
  ext1 x
  apply front_injective 𝕜
  simp only [add_apply,sum_apply,map_add,map_sum,qCoord_front]
  rw [← diracCoord_square_sum]
  simp only [add_apply,sum_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  change front 𝕜 (coord 𝕜 j (coord 𝕜 j x)) = diracCoord j (diracCoord j (front 𝕜 x))
  rw [coord_front,coord_front]

def complexFunction (f : Euc →ᵇ 𝕜) : Euc →ᵇ ℂ := boundedOf (fun t => frontScalar 𝕜 (f t)) ((frontScalar 𝕜).continuous.comp f.continuous) ‖f‖ (fun t => by rw [frontScalar_norm]; exact f.norm_coe_le_norm t)

theorem front_mulOp (f : Euc →ᵇ 𝕜) (x : EucL2 𝕜) : front 𝕜 (mulOp f x) = mulOp (complexFunction 𝕜 f) (front 𝕜 x) := by
  apply Lp.ext
  filter_upwards [front_ae 𝕜 (mulOp f x),mulOp_ae f x,mulOp_ae (complexFunction 𝕜 f) (front 𝕜 x),front_ae 𝕜 x] with t h h1 h2 h3
  rw [h,h1,h2,h3,frontScalar_mul]
  rfl

end Bost.KK.Bott11.Plane
