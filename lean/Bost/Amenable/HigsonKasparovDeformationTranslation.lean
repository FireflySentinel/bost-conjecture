module

public import Bost.Amenable.HigsonKasparovDeformationFourier
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving

@[expose] public noncomputable section

open MeasureTheory Filter Set Topology FourierTransform
open scoped ENNReal InnerProductSpace FourierTransform SchwartzMap BoundedContinuousFunction

namespace Bost.Amenable.HigsonKasparov.Deformation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

def shift (a : E) : L2 E →ₗᵢ[ℂ] L2 E :=
  Lp.compMeasurePreservingₗᵢ ℂ (fun x => x+a) (measurePreserving_add_right volume a)

def shiftOp (a : E) : L2 E →L[ℂ] L2 E := (shift a).toContinuousLinearMap

theorem shiftOp_ae (a : E) (u : L2 E) :
    ⇑(shiftOp a u) =ᵐ[volume] fun x => u (x+a) :=
  Lp.coeFn_compMeasurePreserving _ _

theorem norm_shiftOp_le (a : E) : ‖shiftOp a‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul]
  exact ((shift a).norm_map x).le

theorem continuous_shiftOp (u : L2 E) : Continuous (fun a : E => shiftOp a u) := by
  let F : C(E,C(E,E)) := (⟨fun z : E × E => z.2+z.1,continuous_snd.add continuous_fst⟩ : C(E × E,E)).curry
  exact continuous_const.compMeasurePreservingLp F.continuous
    (fun a => measurePreserving_add_right volume a) (by norm_num : (2:ℝ≥0∞) ≠ ∞)

def shiftCharacter (a x : E) : ℂ := Complex.exp ((↑(2*Real.pi*⟪x,a⟫_ℝ):ℂ)*Complex.I)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem shiftCharacter_norm (a x : E) : ‖shiftCharacter a x‖=1 :=
  Complex.norm_exp_ofReal_mul_I _

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem continuous_shiftCharacter (a : E) : Continuous (shiftCharacter a) := by unfold shiftCharacter; fun_prop

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem shiftCharacter_add (a x y : E) :
    shiftCharacter a (x+y) = shiftCharacter a x * shiftCharacter a y := by
  rw [shiftCharacter,shiftCharacter,shiftCharacter,inner_add_left,mul_add,Complex.ofReal_add,add_mul,Complex.exp_add]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem shiftCharacter_swap (a x : E) : shiftCharacter a x = shiftCharacter x a := by
  rw [shiftCharacter,shiftCharacter,real_inner_comm]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem shiftCharacter_temperate (a : E) : (shiftCharacter a).HasTemperateGrowth := by
  have h := Complex.hasTemperateGrowth_exp_mul_I.comp
    ((2*Real.pi) • (innerSL ℝ a)).hasTemperateGrowth
  have he : (fun x : ℝ => Complex.exp ((x:ℂ)*Complex.I)) ∘ ((2*Real.pi) • (innerSL ℝ a)) =
    shiftCharacter a := by
    funext x
    change Complex.exp ((↑(2*Real.pi*⟪a,x⟫_ℝ):ℂ)*Complex.I) = _
    rw [shiftCharacter,real_inner_comm a x]
  rwa [he] at h

def shiftSymbol (a : E) : E →ᵇ ℂ :=
  boundedOf (shiftCharacter a) (continuous_shiftCharacter a) 1 (fun x => (shiftCharacter_norm a x).le)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem shiftSymbol_apply (a x : E) : shiftSymbol a x=shiftCharacter a x := rfl

def shiftSchwartz (a : E) (u : 𝓢(E,ℂ)) : 𝓢(E,ℂ) :=
  𝓕⁻ (SchwartzMap.smulLeftCLM ℂ (shiftCharacter a) (𝓕 u))

theorem shiftSchwartz_apply (a : E) (u : 𝓢(E,ℂ)) (x : E) :
    shiftSchwartz a u x = u (x+a) := by
  let v := SchwartzMap.smulLeftCLM ℂ (shiftCharacter a) (𝓕 u)
  change (𝓕⁻ v : 𝓢(E,ℂ)) x = _
  rw [show (𝓕⁻ v : 𝓢(E,ℂ)) x = 𝓕⁻ (v : E → ℂ) x from congrFun (SchwartzMap.fourierInv_coe v) x,Real.fourierInv_eq']
  have h : u (x+a) = (𝓕⁻ (𝓕 u) : 𝓢(E,ℂ)) (x+a) := by rw [fourierInv_fourier_eq]
  rw [h,show (𝓕⁻ (𝓕 u) : 𝓢(E,ℂ)) (x+a) = 𝓕⁻ ((𝓕 u : 𝓢(E,ℂ)) : E → ℂ) (x+a) from
    congrFun (SchwartzMap.fourierInv_coe (𝓕 u)) (x+a),Real.fourierInv_eq']
  apply integral_congr_ae
  filter_upwards with y
  change shiftCharacter x y * v y = shiftCharacter (x+a) y * (𝓕 u) y
  change shiftCharacter x y * SchwartzMap.smulLeftCLM ℂ (shiftCharacter a) (𝓕 u) y = _
  rw [SchwartzMap.smulLeftCLM_apply_apply (shiftCharacter_temperate a),smul_eq_mul,
    shiftCharacter_swap (x+a) y,shiftCharacter_add,shiftCharacter_swap y x,shiftCharacter_swap y a,mul_assoc]

theorem shiftSchwartz_lp (a : E) (u : 𝓢(E,ℂ)) :
    shiftOp a (u.toLp 2) = (shiftSchwartz a u).toLp 2 := by
  apply Lp.ext
  have he : ∀ᵐ x ∂(volume : Measure E), (u.toLp 2) x=u x := u.coeFn_toLp 2 volume
  have hea := (measurePreserving_add_right volume a).quasiMeasurePreserving.ae he
  filter_upwards [shiftOp_ae a (u.toLp 2),(shiftSchwartz a u).coeFn_toLp 2,hea] with x h₁ h₂ h₃
  rw [h₁,h₂,shiftSchwartz_apply]
  exact h₃

theorem multiplier_shiftSymbol_schwartz (a : E) (u : 𝓢(E,ℂ)) :
    multiplier (shiftSymbol a) (u.toLp 2) = (shiftSchwartz a u).toLp 2 := by
  let v := SchwartzMap.smulLeftCLM ℂ (shiftCharacter a) (𝓕 u)
  apply fourierEquiv.injective
  rw [multiplier,transfer_repr]
  change mulOp (shiftSymbol a) (𝓕 (u.toLp 2)) = 𝓕 ((𝓕⁻ v).toLp 2)
  rw [SchwartzMap.toLp_fourier_eq,SchwartzMap.toLp_fourier_eq,fourier_fourierInv_eq]
  apply Lp.ext
  filter_upwards [mulOp_ae (shiftSymbol a) ((𝓕 u).toLp 2),(𝓕 u).coeFn_toLp 2,v.coeFn_toLp 2] with x h h₁ h₂
  rw [h,h₁,h₂,shiftSymbol_apply]
  change shiftCharacter a x*(𝓕 u) x = SchwartzMap.smulLeftCLM ℂ (shiftCharacter a) (𝓕 u) x
  rw [SchwartzMap.smulLeftCLM_apply_apply (shiftCharacter_temperate a),smul_eq_mul]

theorem multiplier_shiftSymbol (a : E) : multiplier (shiftSymbol a) = shiftOp a := by
  apply ContinuousLinearMap.ext
  intro u
  apply DenseRange.induction_on (p:=fun u : L2 E => multiplier (shiftSymbol a) u=shiftOp a u)
    (SchwartzMap.denseRange_toLpCLM (E:=E) (F:=ℂ) (p:=2) (μ:=volume) ENNReal.ofNat_ne_top) u
  · exact isClosed_eq (multiplier (shiftSymbol a)).continuous (shiftOp a).continuous
  · intro f
    exact (multiplier_shiftSymbol_schwartz a f).trans (shiftSchwartz_lp a f).symm

end Bost.Amenable.HigsonKasparov.Deformation
