module

public import Bost.Amenable.HigsonKasparovDeformationCovariance
public import Bost.Amenable.HigsonKasparovDeformationSection

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set ContinuousLinearMap
open scoped ZeroAtInfty BoundedContinuousFunction

namespace Bost.Amenable.HigsonKasparov.Deformation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

local instance affineFieldModule : Module ℂ (Time →ᵇ Operators E) := BoundedContinuousFunction.instModule

local instance affineSectionModule : Module ℂ (C₀(E × E,ℂ) × (Time →ᵇ Operators E)) := Prod.instModule

def pullEquiv (e : E ≃ᵐ E) (h : MeasurePreserving e volume volume) : L2 E ≃ₗᵢ[ℂ] L2 E where
  toFun := pullOp e h
  map_add' := map_add (pullOp e h)
  map_smul' := map_smul (pullOp e h)
  invFun := pullOp e.symm (h.symm e)
  left_inv x := by
    apply Lp.ext
    have he := (h.symm e).quasiMeasurePreserving.ae (pullOp_ae e h x)
    filter_upwards [pullOp_ae e.symm (h.symm e) (pullOp e h x),he] with y hy hz
    rw [hy]
    exact hz.trans (congrArg x (e.apply_symm_apply y))
  right_inv x := by
    apply Lp.ext
    have he := h.quasiMeasurePreserving.ae (pullOp_ae e.symm (h.symm e) x)
    filter_upwards [pullOp_ae e h (pullOp e.symm (h.symm e) x),he] with y hy hz
    rw [hy]
    exact hz.trans (congrArg x (e.symm_apply_apply y))
  norm_map' := (Lp.compMeasurePreservingₗᵢ ℂ e h).norm_map

def affinePullEquiv (U : E ≃ₗᵢ[ℝ] E) (b : E) : L2 E ≃ₗᵢ[ℂ] L2 E :=
  pullEquiv (affineCoordinates U b).toHomeomorph.toMeasurableEquiv
    (affineCoordinates_measurePreserving U b)

def affineOperatorTransform (U : E ≃ₗᵢ[ℝ] E) (b : E) :
    Operators E ≃⋆ₐ[ℂ] Operators E :=
  (affinePullEquiv U b).conjStarAlgEquiv

theorem affineOperatorTransform_quantize (U : E ≃ₗᵢ[ℝ] E) (b : E) (a : ℝ) (f g : C₀(E,ℂ)) :
    affineOperatorTransform U b (quantizeElementary f g a) =
      quantizeElementary (affinePullPosition U b f) (affinePullMomentum U g) a := by
  apply ContinuousLinearMap.ext
  intro x
  let e := affinePullEquiv U b
  have h := congrArg (fun T : Operators E => T (e.symm x))
    (affinePullOp_quantizeElementary U b f g a)
  change affinePullOp U b (quantizeElementary f g a (e.symm x)) =
    quantizeElementary (affinePullPosition U b f) (affinePullMomentum U g) a (e (e.symm x)) at h
  rw [e.apply_symm_apply] at h
  exact h

theorem affineOperatorTransform_compact (U : E ≃ₗᵢ[ℝ] E) (b : E) {T : Operators E}
    (hT : IsCompactOperator T) : IsCompactOperator (affineOperatorTransform U b T) := by
  let e := affinePullEquiv U b
  let P : Operators E := e.toContinuousLinearEquiv.toContinuousLinearMap
  let Q : Operators E := e.symm.toContinuousLinearEquiv.toContinuousLinearMap
  change IsCompactOperator (P.comp (T.comp Q))
  exact (hT.comp_clm Q).clm_comp P

def affinePhaseTransform (U : E ≃ₗᵢ[ℝ] E) (b : E) : E × E ≃ₜ E × E :=
  (affineCoordinates U b).toHomeomorph.prodCongr U.toHomeomorph

def affineSectionTransform (U : E ≃ₗᵢ[ℝ] E) (b : E) (x : Section E) : Section E :=
  (x.1.comp (affinePhaseTransform U b).toCocompactMap,
    x.2.comp (affineOperatorTransform U b) (StarAlgEquiv.isometry (affineOperatorTransform U b)).lipschitzWith)

theorem affineSectionTransform_zero (U : E ≃ₗᵢ[ℝ] E) (b : E) :
    affineSectionTransform U b 0=0 :=
  Prod.ext (ZeroAtInftyContinuousMap.ext fun _ => rfl)
    (BoundedContinuousFunction.ext fun _ => map_zero (affineOperatorTransform U b))

theorem affineSectionTransform_add (U : E ≃ₗᵢ[ℝ] E) (b : E) (x y : Section E) :
    affineSectionTransform U b (x+y)=affineSectionTransform U b x+affineSectionTransform U b y :=
  Prod.ext (ZeroAtInftyContinuousMap.ext fun _ => rfl)
    (BoundedContinuousFunction.ext fun t => map_add (affineOperatorTransform U b) (x.2 t) (y.2 t))

theorem affineSectionTransform_smul (U : E ≃ₗᵢ[ℝ] E) (b : E) (c : ℂ) (x : Section E) :
    affineSectionTransform U b (c • x)=c • affineSectionTransform U b x :=
  Prod.ext (ZeroAtInftyContinuousMap.ext fun _ => rfl)
    (BoundedContinuousFunction.ext fun t => map_smul (affineOperatorTransform U b) c (x.2 t))

theorem affineSectionTransform_first (U : E ≃ₗᵢ[ℝ] E) (b : E) (x : Section E) :
    (affineSectionTransform U b x).1=x.1.comp (affinePhaseTransform U b).toCocompactMap := rfl

theorem affineSectionTransform_second (U : E ≃ₗᵢ[ℝ] E) (b : E) (x : Section E) (t : Time) :
    (affineSectionTransform U b x).2 t=affineOperatorTransform U b (x.2 t) := rfl

theorem affineSectionTransform_elementary (U : E ≃ₗᵢ[ℝ] E) (b : E) (f g : C₀(E,ℂ)) :
    affineSectionTransform U b (elementarySection f g) =
      elementarySection (affinePullPosition U b f) (affinePullMomentum U g) := by
  apply Prod.ext
  · apply ZeroAtInftyContinuousMap.ext
    intro x
    rw [affineSectionTransform_first]
    change f (affineCoordinates U b x.1)*g (U x.2)=f (affineCoordinates U b x.1)*g (U x.2)
    rfl
  · apply BoundedContinuousFunction.ext
    intro t
    rw [affineSectionTransform_second]
    exact affineOperatorTransform_quantize U b t f g

theorem affineSectionTransform_span (U : E ≃ₗᵢ[ℝ] E) (b : E) {x : Section E}
    (hx : x ∈ elementarySpan) : affineSectionTransform U b x ∈ elementarySpan := by
  induction hx using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨⟨f,g⟩,rfl⟩ := hz
    rw [affineSectionTransform_elementary]
    exact elementary_mem_span _ _
  | zero => rw [affineSectionTransform_zero]; exact Submodule.zero_mem _
  | add y z _ _ hy hz => rw [affineSectionTransform_add]; exact Submodule.add_mem _ hy hz
  | smul c y _ hy => rw [affineSectionTransform_smul]; exact Submodule.smul_mem _ c hy

theorem affineSectionTransform_vanishing (U : E ≃ₗᵢ[ℝ] E) (b : E) {x : Section E}
    (hx : x ∈ vanishingSections) : affineSectionTransform U b x ∈ vanishingSections := by
  obtain ⟨hx₀,hx⟩ := hx
  refine ⟨by rw [affineSectionTransform_first,hx₀]; rfl,?_⟩
  simp only [affineSectionTransform_second]
  change Tendsto (fun t : Time => affineOperatorTransform U b (x.2 t)) zeroFilter (𝓝 0)
  have h := (StarAlgEquiv.isometry (affineOperatorTransform U b)).continuous.tendsto 0
  rw [map_zero] at h
  exact h.comp hx

theorem affineSectionTransform_core (U : E ≃ₗᵢ[ℝ] E) (b : E) {x : Section E}
    (hx : x ∈ deformationCore) : affineSectionTransform U b x ∈ deformationCore := by
  obtain ⟨hm,hcompact⟩ := mem_deformationCore_iff.mp hx
  apply mem_deformationCore_iff.mpr
  refine ⟨?_,fun a => by rw [affineSectionTransform_second]; exact affineOperatorTransform_compact U b (hcompact a)⟩
  obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp hm
  change affineSectionTransform U b (y+z) ∈ coreModule
  rw [affineSectionTransform_add]
  exact Submodule.add_mem _ (span_le_core (affineSectionTransform_span U b hy))
    (vanishing_le_core (affineSectionTransform_vanishing U b hz))

theorem affineSectionTransform_deformation (U : E ≃ₗᵢ[ℝ] E) (b : E) {x : Section E}
    (hx : x ∈ deformationAlgebra) : affineSectionTransform U b x ∈ deformationAlgebra := by
  have hc : Continuous (affineSectionTransform U b) := by
    have h₁ : LipschitzWith 1 (fun f : C₀(E × E,ℂ) => f.comp (affinePhaseTransform U b).toCocompactMap) :=
      LipschitzWith.of_dist_le_mul fun f g => by
        rw [NNReal.coe_one,one_mul]
        exact (BoundedContinuousFunction.dist_le dist_nonneg).mpr fun z =>
          BoundedContinuousFunction.dist_coe_le_dist (f:=f.toBCF) (g:=g.toBCF) (affinePhaseTransform U b z)
    exact (h₁.continuous.comp continuous_fst).prodMk
      ((BoundedContinuousFunction.continuous_comp
        (StarAlgEquiv.isometry (affineOperatorTransform U b)).lipschitzWith).comp continuous_snd)
  exact closure_mono (Set.image_subset_iff.mpr (fun _ => affineSectionTransform_core U b))
    (image_closure_subset_closure_image hc ⟨x,hx,rfl⟩)

end Bost.Amenable.HigsonKasparov.Deformation
