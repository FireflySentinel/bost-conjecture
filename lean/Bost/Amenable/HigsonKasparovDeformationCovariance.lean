module

public import Bost.Amenable.HigsonKasparovDeformationCommute
public import Bost.Amenable.HigsonKasparovDeformationTranslation

@[expose] public noncomputable section

open MeasureTheory Filter ContinuousLinearMap FourierTransform
open scoped ENNReal ZeroAtInfty BoundedContinuousFunction FourierTransform SchwartzMap

namespace Bost.Amenable.HigsonKasparov.Deformation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

def pullOp (e : E → E) (h : MeasurePreserving e volume volume) : L2 E →L[ℂ] L2 E :=
  (Lp.compMeasurePreservingₗᵢ ℂ e h).toContinuousLinearMap

theorem pullOp_ae (e : E → E) (h : MeasurePreserving e volume volume) (x : L2 E) :
    ⇑(pullOp e h x) =ᵐ[volume] fun y => x (e y) :=
  Lp.coeFn_compMeasurePreserving _ _

theorem pullOp_comp (e₁ e₂ : E → E) (h₁ : MeasurePreserving e₁ volume volume)
    (h₂ : MeasurePreserving e₂ volume volume) :
    pullOp (e₁ ∘ e₂) (h₁.comp h₂)=pullOp e₂ h₂*pullOp e₁ h₁ := by
  apply ContinuousLinearMap.ext
  intro x
  exact Lp.compMeasurePreserving_comp_apply x h₁ h₂

def pullBounded (e : C(E,E)) (f : E →ᵇ ℂ) : E →ᵇ ℂ :=
  f.compContinuous e

theorem pullOp_mulOp (e : C(E,E)) (h : MeasurePreserving e volume volume) (f : E →ᵇ ℂ) :
    pullOp e h*mulOp f=mulOp (pullBounded e f)*pullOp e h := by
  apply ContinuousLinearMap.ext
  intro x
  change pullOp e h (mulOp f x)=mulOp (pullBounded e f) (pullOp e h x)
  apply Lp.ext
  have hf := h.quasiMeasurePreserving.ae (mulOp_ae f x)
  filter_upwards [pullOp_ae e h (mulOp f x),mulOp_ae (pullBounded e f) (pullOp e h x),
    pullOp_ae e h x,hf] with y h₁ h₂ h₃ h₄
  rw [h₁,h₂,h₃]
  exact h₄

def rotationOp (U : E ≃ₗᵢ[ℝ] E) : L2 E →L[ℂ] L2 E :=
  pullOp U U.measurePreserving

def rotationSchwartz (U : E ≃ₗᵢ[ℝ] E) (u : 𝓢(E,ℂ)) : 𝓢(E,ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ U.toContinuousLinearEquiv u

theorem rotationOp_schwartz (U : E ≃ₗᵢ[ℝ] E) (u : 𝓢(E,ℂ)) :
    rotationOp U (u.toLp 2)=(rotationSchwartz U u).toLp 2 := by
  apply Lp.ext
  have h := U.measurePreserving.quasiMeasurePreserving.ae (u.coeFn_toLp 2 volume)
  filter_upwards [pullOp_ae U U.measurePreserving (u.toLp 2),
    (rotationSchwartz U u).coeFn_toLp 2,h] with x h₁ h₂ h₃
  rw [rotationOp,h₁,h₂]
  exact h₃

theorem rotationSchwartz_fourier (U : E ≃ₗᵢ[ℝ] E) (u : 𝓢(E,ℂ)) :
    𝓕 (rotationSchwartz U u)=rotationSchwartz U (𝓕 u) := by
  ext x
  rw [show (𝓕 (rotationSchwartz U u) : 𝓢(E,ℂ)) x =
    𝓕 ((rotationSchwartz U u : 𝓢(E,ℂ)) : E → ℂ) x from
      congrFun (SchwartzMap.fourier_coe (rotationSchwartz U u)) x]
  change 𝓕 ((u : E → ℂ) ∘ (U : E → E)) x=(𝓕 u : 𝓢(E,ℂ)) (U x)
  rw [Real.fourier_comp_linearIsometry]
  exact (congrFun (SchwartzMap.fourier_coe u) (U x)).symm

theorem rotationOp_fourier (U : E ≃ₗᵢ[ℝ] E) (x : L2 E) :
    fourierEquiv (rotationOp U x)=rotationOp U (fourierEquiv x) := by
  apply DenseRange.induction_on (p:=fun x : L2 E =>
    fourierEquiv (rotationOp U x)=rotationOp U (fourierEquiv x))
    (SchwartzMap.denseRange_toLpCLM (E:=E) (F:=ℂ) (p:=2) (μ:=volume) ENNReal.ofNat_ne_top) x
  · exact isClosed_eq (fourierEquiv.continuous.comp (rotationOp U).continuous)
      ((rotationOp U).continuous.comp fourierEquiv.continuous)
  · intro u
    change 𝓕 (rotationOp U (u.toLp 2))=rotationOp U (𝓕 (u.toLp 2))
    rw [rotationOp_schwartz,SchwartzMap.toLp_fourier_eq,SchwartzMap.toLp_fourier_eq,
      rotationOp_schwartz,rotationSchwartz_fourier]

theorem rotationOp_multiplier (U : E ≃ₗᵢ[ℝ] E) (f : E →ᵇ ℂ) :
    rotationOp U*multiplier f=multiplier (pullBounded ⟨U,U.continuous⟩ f)*rotationOp U := by
  apply ContinuousLinearMap.ext
  intro x
  change rotationOp U (multiplier f x)=multiplier (pullBounded ⟨U,U.continuous⟩ f) (rotationOp U x)
  apply fourierEquiv.injective
  have he (f : E →ᵇ ℂ) (x : L2 E) :
      fourierEquiv (multiplier f x)=mulOp f (fourierEquiv x) := transfer_repr (mulOp f) x
  simp only [rotationOp_fourier,he]
  exact congrArg (fun T : L2 E →L[ℂ] L2 E => T (fourierEquiv x))
    (pullOp_mulOp ⟨U,U.continuous⟩ U.measurePreserving f)

def affineCoordinates (U : E ≃ₗᵢ[ℝ] E) (b : E) : E ≃ᵃⁱ[ℝ] E :=
  U.toAffineIsometryEquiv.trans (AffineIsometryEquiv.vaddConst ℝ b)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem affineCoordinates_apply (U : E ≃ₗᵢ[ℝ] E) (b x : E) :
    affineCoordinates U b x=U x+b := rfl

theorem affineCoordinates_measurePreserving (U : E ≃ₗᵢ[ℝ] E) (b : E) :
    MeasurePreserving (affineCoordinates U b) volume volume :=
  (measurePreserving_add_right volume b).comp U.measurePreserving

def affinePullOp (U : E ≃ₗᵢ[ℝ] E) (b : E) : L2 E →L[ℂ] L2 E :=
  pullOp (affineCoordinates U b) (affineCoordinates_measurePreserving U b)

theorem affinePullOp_rotation_shift (U : E ≃ₗᵢ[ℝ] E) (b : E) :
    affinePullOp U b=rotationOp U*shiftOp b :=
  pullOp_comp _ _ (measurePreserving_add_right volume b) U.measurePreserving

def affinePullPosition (U : E ≃ₗᵢ[ℝ] E) (b : E) (f : C₀(E,ℂ)) : C₀(E,ℂ) :=
  f.comp (affineCoordinates U b).toHomeomorph.toCocompactMap

def affinePullMomentum (U : E ≃ₗᵢ[ℝ] E) (g : C₀(E,ℂ)) : C₀(E,ℂ) :=
  g.comp U.toHomeomorph.toCocompactMap

theorem affinePullOp_mulOp (U : E ≃ₗᵢ[ℝ] E) (b : E) (f : C₀(E,ℂ)) :
    affinePullOp U b*mulOp f.toBCF=mulOp (affinePullPosition U b f).toBCF*affinePullOp U b := by
  exact pullOp_mulOp ⟨affineCoordinates U b,(affineCoordinates U b).continuous⟩
    (affineCoordinates_measurePreserving U b) f.toBCF

theorem rotationOp_frequencyOp (U : E ≃ₗᵢ[ℝ] E) (g : C₀(E,ℂ)) (a : ℝ) :
    rotationOp U*frequencyOp g a=frequencyOp (affinePullMomentum U g) a*rotationOp U := by
  have he : pullBounded ⟨U,U.continuous⟩ (scaleFunction g.toBCF a) =
      scaleFunction (affinePullMomentum U g).toBCF a := by
    apply BoundedContinuousFunction.ext
    intro x
    change g (a • U x)=g (U (a • x))
    exact congrArg (fun y : E => g y) (map_smul U a x).symm
  rw [frequencyOp,rotationOp_multiplier,he,frequencyOp]

theorem shiftOp_frequencyOp (b : E) (g : C₀(E,ℂ)) (a : ℝ) :
    Commute (shiftOp b) (frequencyOp g a) := by
  change shiftOp b*frequencyOp g a=frequencyOp g a*shiftOp b
  rw [← multiplier_shiftSymbol,frequencyOp,← multiplier_mul,← multiplier_mul,mul_comm]

theorem affinePullOp_frequencyOp (U : E ≃ₗᵢ[ℝ] E) (b : E) (g : C₀(E,ℂ)) (a : ℝ) :
    affinePullOp U b*frequencyOp g a =
      frequencyOp (affinePullMomentum U g) a*affinePullOp U b := by
  rw [affinePullOp_rotation_shift,mul_assoc,(shiftOp_frequencyOp b g a).eq,← mul_assoc,
    rotationOp_frequencyOp,mul_assoc]

theorem affinePullOp_quantizeElementary (U : E ≃ₗᵢ[ℝ] E) (b : E) (f g : C₀(E,ℂ)) (a : ℝ) :
    affinePullOp U b*quantizeElementary f g a =
      quantizeElementary (affinePullPosition U b f) (affinePullMomentum U g) a*affinePullOp U b := by
  change affinePullOp U b*(mulOp f.toBCF*frequencyOp g a)=
    (mulOp (affinePullPosition U b f).toBCF*frequencyOp (affinePullMomentum U g) a)*affinePullOp U b
  rw [← mul_assoc,affinePullOp_mulOp,mul_assoc,affinePullOp_frequencyOp,← mul_assoc]

end Bost.Amenable.HigsonKasparov.Deformation
