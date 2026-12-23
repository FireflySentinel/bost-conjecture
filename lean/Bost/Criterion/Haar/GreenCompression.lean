module

public import Bost.Criterion.Haar.GreenLinking
public import Bost.LocallyCompact.HaarRegularNormIndependence
public import Bost.MeyerNest.ClosedInductionFunctor
public import Bost.LocallyCompact.HaarRegularCoefficientMap

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure ContinuousLinearMap Set Function TopologicalSpace
open scoped CompactlySupported BoundedContinuousFunction ENNReal InnerProductSpace CStarAlgebra
  Topology

namespace Bost.Criterion.Haar.Green

open LocallyCompact Lafforgue.Dirac Analytic TopSide KK

universe u v

section Composition

variable {X E F K : Type*} [MeasurableSpace X] (ρ : Measure X) [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F] [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

theorem adjoint_compLpL (V : E →L[ℂ] F) : adjoint (V.compLpL 2 ρ) = (adjoint V).compLpL 2 ρ := by
  symm
  refine (eq_adjoint_iff _ _).mpr fun h k => ?_
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(adjoint V).coeFn_compLpL (p := 2) (μ := ρ) h,
    V.coeFn_compLpL (p := 2) (μ := ρ) k] with x h₁ h₂
  rw [h₁, h₂, adjoint_inner_left]

omit [CompleteSpace E] [CompleteSpace F] [CompleteSpace K] in
theorem compLpL_comp_eq_id (V : E →L[ℂ] F) (W : F →L[ℂ] E) (h : V.comp W = ContinuousLinearMap.id ℂ F) :
    (V.compLpL 2 ρ).comp (W.compLpL 2 ρ) = ContinuousLinearMap.id ℂ (Lp F 2 ρ) := by
  refine ContinuousLinearMap.ext fun k => Lp.ext ?_
  filter_upwards [V.coeFn_compLpL (p := 2) (μ := ρ) (W.compLpL 2 ρ k),
    W.coeFn_compLpL (p := 2) (μ := ρ) k] with x h₁ h₂
  change (V.compLpL 2 ρ (W.compLpL 2 ρ k) : X → F) x = k x
  rw [h₁, h₂]
  exact DFunLike.congr_fun h (k x)

end Composition

section Regular

variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G]
  [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]
  [NonUnitalCStarAlgebra E] (α : IsometricAction ℂ G E) [α.StronglyContinuous]
  {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
  (σ : E →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (σ' : E →⋆ₙₐ[ℂ] (H' →L[ℂ] H'))

omit [μ.InnerRegular] in
theorem regular_intertwine (V : H →L[ℂ] H') (hV : ∀ a, V.comp (σ a) = (σ' a).comp V)
    (f : HaarCrossedProduct α μ) :
    (V.compLpL 2 μ).comp ((haarRegularCovariant α μ σ.toNonUnitalAlgHom
        (NonUnitalStarAlgHom.norm_apply_le σ)).integratedHaarAlgHom μ f) =
      ((haarRegularCovariant α μ σ'.toNonUnitalAlgHom
        (NonUnitalStarAlgHom.norm_apply_le σ')).integratedHaarAlgHom μ f).comp
          (V.compLpL 2 μ) := by
  set P := haarRegularCovariant α μ σ.toNonUnitalAlgHom (NonUnitalStarAlgHom.norm_apply_le σ) with hP
  set Q := haarRegularCovariant α μ σ'.toNonUnitalAlgHom
    (NonUnitalStarAlgHom.norm_apply_le σ') with hQ
  refine ContinuousLinearMap.ext fun h => ?_
  change V.compLpL 2 μ (∫ g, P.homogeneous g (f g) h ∂μ) =
    ∫ g, Q.homogeneous g (f g) (V.compLpL 2 μ h) ∂μ
  rw [← (V.compLpL 2 μ).integral_comp_comm (P.integrable_homogeneous_apply μ f.integrable h)]
  refine integral_congr_ae (ae_of_all _ fun g => Lp.ext ?_)
  change (V.compLpL 2 μ (haarRegularDiagonal α μ σ.toNonUnitalAlgHom
      (NonUnitalStarAlgHom.norm_apply_le σ) (f g) (haarRegularShift (𝕜 := ℂ) μ g h)) : G → H')
    =ᵐ[μ] (haarRegularDiagonal α μ σ'.toNonUnitalAlgHom (NonUnitalStarAlgHom.norm_apply_le σ')
      (f g) (haarRegularShift (𝕜 := ℂ) μ g (V.compLpL 2 μ h)) : G → H')
  filter_upwards [V.coeFn_compLpL (p := 2) (μ := μ) (haarRegularDiagonal α μ σ.toNonUnitalAlgHom
      (NonUnitalStarAlgHom.norm_apply_le σ) (f g) (haarRegularShift (𝕜 := ℂ) μ g h)),
    haarRegularDiagonal_ae α μ σ.toNonUnitalAlgHom (NonUnitalStarAlgHom.norm_apply_le σ) (f g)
      (haarRegularShift (𝕜 := ℂ) μ g h),
    haarRegularShift_ae (𝕜 := ℂ) μ g h,
    haarRegularDiagonal_ae α μ σ'.toNonUnitalAlgHom (NonUnitalStarAlgHom.norm_apply_le σ') (f g)
      (haarRegularShift (𝕜 := ℂ) μ g (V.compLpL 2 μ h)),
    haarRegularShift_ae (𝕜 := ℂ) μ g (V.compLpL 2 μ h),
    (measurePreserving_mul_left μ g⁻¹).quasiMeasurePreserving.ae
      (V.coeFn_compLpL (p := 2) (μ := μ) h)] with x h₁ h₂ h₃ h₄ h₅ h₆
  rw [h₁, h₂, h₃, h₄, h₅, h₆]
  exact DFunLike.congr_fun (hV (α x⁻¹ (f g))) (h (g⁻¹ * x))

end Regular

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ]
  (L : Subgroup G) [CompactSpace L]

local instance compressionCountableSubgroup : SecondCountableTopology L :=
  TopologicalSpace.Subtype.secondCountableTopology (L : Set G)

variable [MeasurableSpace L] [BorelSpace L] (ν : Measure L) [IsHaarMeasure ν] [IsProbabilityMeasure ν]
  [InnerRegular ν]
  {D : Type u} [NonUnitalCStarAlgebra D] (β : IsometricAction ℂ L D) [β.PreservesStar]
  [β.StronglyContinuous]
  {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
  (π : D →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (π' : D →⋆ₙₐ[ℂ] (H' →L[ℂ] H'))
  (V : H →L[ℂ] H') (hV : ∀ d, V.comp (π d) = (π' d).comp V)

omit [LocallyCompactSpace G] [μ.InnerRegular] [IsProbabilityMeasure ν] [ν.InnerRegular] [β.PreservesStar] in
include hV in
theorem creation_intertwine [IsFiniteMeasure ν] (ξ : C_c(G, D)) :
    (V.compLpL 2 μ).comp (creation μ L ν β π ξ) =
      (creation μ L ν β π' ξ).comp (V.compLpL 2 ν) := by
  refine ContinuousLinearMap.ext fun h => Lp.ext ?_
  filter_upwards [V.coeFn_compLpL (p := 2) (μ := μ) (creation μ L ν β π ξ h),
    kernelCLM_ae μ ν (creationKernel L β π ξ) h,
    kernelCLM_ae μ ν (creationKernel L β π' ξ) (V.compLpL 2 ν h)] with x h₁ h₂ h₃
  change (V.compLpL 2 μ (creation μ L ν β π ξ h) : G → H') x =
    (creation μ L ν β π' ξ (V.compLpL 2 ν h) : G → H') x
  unfold creation at h₁ ⊢
  rw [h₁, h₂, h₃, ← V.integral_comp_comm (integrable_kernel _ _ _)]
  refine integral_congr_ae ?_
  filter_upwards [V.coeFn_compLpL (p := 2) (μ := ν) h] with m hm
  rw [hm]
  exact DFunLike.congr_fun (hV _) (h m)

include hV in
omit [ν.InnerRegular] [MeasurableSpace G] [BorelSpace G] [LocallyCompactSpace G] [IsProbabilityMeasure ν] [β.PreservesStar] in
theorem base_intertwine (f : HaarCrossedProduct β ν) :
    (V.compLpL 2 ν).comp (baseIntegrated L ν β π f) =
      (baseIntegrated L ν β π' f).comp (V.compLpL 2 ν) :=
  regular_intertwine ν β π π' V hV f

omit [μ.InnerRegular] [CompactSpace ↥L] [MeasurableSpace ↥L] [BorelSpace ↥L] [β.StronglyContinuous] in
include hV in
theorem induced_intertwine (f : HaarCrossedProduct (inducedAction L β) μ) :
    (V.compLpL 2 μ).comp (inducedIntegrated μ L β π f) =
      (inducedIntegrated μ L β π' f).comp (V.compLpL 2 μ) :=
  regular_intertwine μ (inducedAction L β) (pointRepresentation L β π 1)
    (pointRepresentation L β π' 1) V (fun F => hV (evaluation L β 1 F)) f

include hV in
omit [LocallyCompactSpace G] in
theorem adjoint_intertwine (d : D) : (adjoint V).comp (π' d) = (π d).comp (adjoint V) := by
  have h := congrArg (fun T : H →L[ℂ] H' => adjoint T) (hV (star d))
  simpa only [adjoint_comp, map_star, star_eq_adjoint, adjoint_adjoint] using h.symm

variable (hV₁ : V.comp (adjoint V) = ContinuousLinearMap.id ℂ H')

omit [MeasurableSpace G] [BorelSpace G] [LocallyCompactSpace G] [IsProbabilityMeasure ν] in
include hV hV₁ in
theorem base_compression {a : Lp H 2 ν →L[ℂ] Lp H 2 ν} (ha : a ∈ baseAlgebra L ν β π) :
    (V.compLpL 2 ν).comp (a.comp ((adjoint V).compLpL 2 ν)) ∈ baseAlgebra L ν β π' ∧
      a.comp ((adjoint V).compLpL 2 ν) = ((adjoint V).compLpL 2 ν).comp
        ((V.compLpL 2 ν).comp (a.comp ((adjoint V).compLpL 2 ν))) ∧
      (V.compLpL 2 ν).comp a = ((V.compLpL 2 ν).comp (a.comp ((adjoint V).compLpL 2 ν))).comp
        (V.compLpL 2 ν) := by
  set R := V.compLpL 2 ν with hR
  set S := (adjoint V).compLpL 2 ν with hS
  have hRS : R.comp S = ContinuousLinearMap.id ℂ _ := compLpL_comp_eq_id ν V (adjoint V) hV₁
  have hc : Continuous fun a : Lp H 2 ν →L[ℂ] Lp H 2 ν => R.comp (a.comp S) :=
    continuous_const.clm_comp (continuous_id.clm_comp continuous_const)
  have h₁ : IsClosed {a : Lp H 2 ν →L[ℂ] Lp H 2 ν | R.comp (a.comp S) ∈ baseAlgebra L ν β π'} :=
    (isClosed_baseAlgebra L ν β π').preimage hc
  have h₂ : IsClosed {a : Lp H 2 ν →L[ℂ] Lp H 2 ν | a.comp S = S.comp (R.comp (a.comp S))} :=
    isClosed_eq (continuous_id.clm_comp continuous_const) (continuous_const.clm_comp hc)
  have h₃ : IsClosed {a : Lp H 2 ν →L[ℂ] Lp H 2 ν | R.comp a = (R.comp (a.comp S)).comp R} :=
    isClosed_eq (continuous_const.clm_comp continuous_id) (hc.clm_comp continuous_const)
  refine closure_minimal (t := {d : Lp H 2 ν →L[ℂ] Lp H 2 ν |
    R.comp (d.comp S) ∈ baseAlgebra L ν β π' ∧
      d.comp S = S.comp (R.comp (d.comp S)) ∧ R.comp d = (R.comp (d.comp S)).comp R})
    ?_ (h₁.inter (h₂.inter h₃)) ha
  rintro _ ⟨f, rfl⟩
  have hR' : R.comp (baseIntegrated L ν β π f) = (baseIntegrated L ν β π' f).comp R :=
    base_intertwine L ν β π π' V hV f
  have hS' : S.comp (baseIntegrated L ν β π' f) = (baseIntegrated L ν β π f).comp S :=
    base_intertwine L ν β π' π (adjoint V) (adjoint_intertwine π π' V hV) f
  have he : R.comp ((baseIntegrated L ν β π f).comp S) = baseIntegrated L ν β π' f := by
    rw [← ContinuousLinearMap.comp_assoc, hR', ContinuousLinearMap.comp_assoc, hRS,
      ContinuousLinearMap.comp_id]
  change R.comp ((baseIntegrated L ν β π f).comp S) ∈ baseAlgebra L ν β π' ∧
    (baseIntegrated L ν β π f).comp S = S.comp (R.comp ((baseIntegrated L ν β π f).comp S)) ∧
    R.comp (baseIntegrated L ν β π f) = (R.comp ((baseIntegrated L ν β π f).comp S)).comp R
  rw [he]
  exact ⟨baseIntegrated_mem L ν β π' f, hS'.symm, hR'⟩

omit [CompactSpace ↥L] [MeasurableSpace ↥L] [BorelSpace ↥L] [β.StronglyContinuous] in
include hV hV₁ in
theorem induced_compression {c : Lp H 2 μ →L[ℂ] Lp H 2 μ} (hc' : c ∈ inducedAlgebra μ L β π) :
    (V.compLpL 2 μ).comp (c.comp ((adjoint V).compLpL 2 μ)) ∈ inducedAlgebra μ L β π' ∧
      c.comp ((adjoint V).compLpL 2 μ) = ((adjoint V).compLpL 2 μ).comp
        ((V.compLpL 2 μ).comp (c.comp ((adjoint V).compLpL 2 μ))) ∧
      (V.compLpL 2 μ).comp c = ((V.compLpL 2 μ).comp (c.comp ((adjoint V).compLpL 2 μ))).comp
        (V.compLpL 2 μ) := by
  set R := V.compLpL 2 μ with hR
  set S := (adjoint V).compLpL 2 μ with hS
  have hRS : R.comp S = ContinuousLinearMap.id ℂ _ := compLpL_comp_eq_id μ V (adjoint V) hV₁
  have hc : Continuous fun c : Lp H 2 μ →L[ℂ] Lp H 2 μ => R.comp (c.comp S) :=
    continuous_const.clm_comp (continuous_id.clm_comp continuous_const)
  have h₁ : IsClosed {c : Lp H 2 μ →L[ℂ] Lp H 2 μ | R.comp (c.comp S) ∈ inducedAlgebra μ L β π'} :=
    (isClosed_inducedAlgebra μ L β π').preimage hc
  have h₂ : IsClosed {c : Lp H 2 μ →L[ℂ] Lp H 2 μ | c.comp S = S.comp (R.comp (c.comp S))} :=
    isClosed_eq (continuous_id.clm_comp continuous_const) (continuous_const.clm_comp hc)
  have h₃ : IsClosed {c : Lp H 2 μ →L[ℂ] Lp H 2 μ | R.comp c = (R.comp (c.comp S)).comp R} :=
    isClosed_eq (continuous_const.clm_comp continuous_id) (hc.clm_comp continuous_const)
  refine closure_minimal (t := {d : Lp H 2 μ →L[ℂ] Lp H 2 μ |
    R.comp (d.comp S) ∈ inducedAlgebra μ L β π' ∧
      d.comp S = S.comp (R.comp (d.comp S)) ∧ R.comp d = (R.comp (d.comp S)).comp R})
    ?_ (h₁.inter (h₂.inter h₃)) hc'
  rintro _ ⟨f, rfl⟩
  have hR' : R.comp (inducedIntegrated μ L β π f) = (inducedIntegrated μ L β π' f).comp R :=
    induced_intertwine μ L β π π' V hV f
  have hS' : S.comp (inducedIntegrated μ L β π' f) = (inducedIntegrated μ L β π f).comp S :=
    induced_intertwine μ L β π' π (adjoint V) (adjoint_intertwine π π' V hV) f
  have he : R.comp ((inducedIntegrated μ L β π f).comp S) = inducedIntegrated μ L β π' f := by
    rw [← ContinuousLinearMap.comp_assoc, hR', ContinuousLinearMap.comp_assoc, hRS,
      ContinuousLinearMap.comp_id]
  change R.comp ((inducedIntegrated μ L β π f).comp S) ∈ inducedAlgebra μ L β π' ∧
    (inducedIntegrated μ L β π f).comp S = S.comp (R.comp ((inducedIntegrated μ L β π f).comp S)) ∧
    R.comp (inducedIntegrated μ L β π f) = (R.comp ((inducedIntegrated μ L β π f).comp S)).comp R
  rw [he]
  exact ⟨inducedIntegrated_mem μ L β π' f, hS'.symm, hR'⟩

include hV hV₁ in
omit [LocallyCompactSpace G] [μ.InnerRegular] [β.PreservesStar] [InnerRegular ν] in
theorem vector_compression {x : Lp H 2 ν →L[ℂ] Lp H 2 μ} (hx : x ∈ vectorSpace μ L ν β π) :
    (V.compLpL 2 μ).comp (x.comp ((adjoint V).compLpL 2 ν)) ∈ vectorSpace μ L ν β π' ∧
      x.comp ((adjoint V).compLpL 2 ν) = ((adjoint V).compLpL 2 μ).comp
        ((V.compLpL 2 μ).comp (x.comp ((adjoint V).compLpL 2 ν))) ∧
      (V.compLpL 2 μ).comp x = ((V.compLpL 2 μ).comp (x.comp ((adjoint V).compLpL 2 ν))).comp
        (V.compLpL 2 ν) := by
  set R := V.compLpL 2 ν with hR
  set S := (adjoint V).compLpL 2 ν with hS
  set R' := V.compLpL 2 μ with hR'
  set S' := (adjoint V).compLpL 2 μ with hS'
  have hRS : R.comp S = ContinuousLinearMap.id ℂ _ := compLpL_comp_eq_id ν V (adjoint V) hV₁
  let W : Submodule ℂ (Lp H 2 ν →L[ℂ] Lp H 2 μ) :=
    { carrier := {x | R'.comp (x.comp S) ∈ vectorSpace μ L ν β π' ∧
        x.comp S = S'.comp (R'.comp (x.comp S)) ∧ R'.comp x = (R'.comp (x.comp S)).comp R}
      zero_mem' := by
        refine ⟨?_, ?_, ?_⟩
        · rw [ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero]
          exact zero_mem _
        · simp only [ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero]
        · simp only [ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero]
      add_mem' := fun {a b} ha hb => by
        refine ⟨?_, ?_, ?_⟩
        · rw [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add]
          exact add_mem ha.1 hb.1
        · simp only [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add]
          exact congrArg₂ (· + ·) ha.2.1 hb.2.1
        · simp only [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add]
          exact congrArg₂ (· + ·) ha.2.2 hb.2.2
      smul_mem' := fun r {a} ha => by
        refine ⟨?_, ?_, ?_⟩
        · rw [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul]
          exact Submodule.smul_mem _ r ha.1
        · simp only [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul]
          exact congrArg (r • ·) ha.2.1
        · simp only [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul]
          exact congrArg (r • ·) ha.2.2 }
  have hc : Continuous fun x : Lp H 2 ν →L[ℂ] Lp H 2 μ => R'.comp (x.comp S) :=
    continuous_const.clm_comp (continuous_id.clm_comp continuous_const)
  have hW : IsClosed (W : Set (Lp H 2 ν →L[ℂ] Lp H 2 μ)) := by
    refine ((isClosed_vectorSpace μ L ν β π').preimage hc).inter (IsClosed.inter ?_ ?_)
    · exact isClosed_eq (continuous_id.clm_comp continuous_const) (continuous_const.clm_comp hc)
    · exact isClosed_eq (continuous_const.clm_comp continuous_id) (hc.clm_comp continuous_const)
  suffices h : vectorSpace μ L ν β π ≤ W from h hx
  refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) hW
  rintro _ ⟨ξ, rfl⟩
  have h₁ : R'.comp (creation μ L ν β π ξ) = (creation μ L ν β π' ξ).comp R :=
    creation_intertwine μ L ν β π π' V hV ξ
  have h₂ : S'.comp (creation μ L ν β π' ξ) = (creation μ L ν β π ξ).comp S :=
    creation_intertwine μ L ν β π' π (adjoint V) (adjoint_intertwine π π' V hV) ξ
  have he : R'.comp ((creation μ L ν β π ξ).comp S) = creation μ L ν β π' ξ := by
    rw [← ContinuousLinearMap.comp_assoc, h₁, ContinuousLinearMap.comp_assoc, hRS,
      ContinuousLinearMap.comp_id]
  change R'.comp ((creation μ L ν β π ξ).comp S) ∈ vectorSpace μ L ν β π' ∧
    (creation μ L ν β π ξ).comp S = S'.comp (R'.comp ((creation μ L ν β π ξ).comp S)) ∧
    R'.comp (creation μ L ν β π ξ) = (R'.comp ((creation μ L ν β π ξ).comp S)).comp R
  rw [he]
  exact ⟨creation_mem μ L ν β π' ξ, h₂.symm, h₁⟩

local notation "J₁" => leftInclusion (Lp H 2 ν) (Lp H 2 μ)
local notation "J₂" => rightInclusion (Lp H 2 ν) (Lp H 2 μ)
local notation "P₁" => leftProjection (Lp H 2 ν) (Lp H 2 μ)
local notation "P₂" => rightProjection (Lp H 2 ν) (Lp H 2 μ)
local notation "J₁'" => leftInclusion (Lp H' 2 ν) (Lp H' 2 μ)
local notation "J₂'" => rightInclusion (Lp H' 2 ν) (Lp H' 2 μ)
local notation "P₁'" => leftProjection (Lp H' 2 ν) (Lp H' 2 μ)
local notation "P₂'" => rightProjection (Lp H' 2 ν) (Lp H' 2 μ)

def linkingForward :
    LinkingSpace μ L ν (H := H) →L[ℂ] LinkingSpace μ L ν (H := H') :=
  (J₁').comp ((V.compLpL 2 ν).comp P₁) + (J₂').comp ((V.compLpL 2 μ).comp P₂)

def linkingBackward :
    LinkingSpace μ L ν (H := H') →L[ℂ] LinkingSpace μ L ν (H := H) :=
  (J₁).comp (((adjoint V).compLpL 2 ν).comp P₁') + (J₂).comp (((adjoint V).compLpL 2 μ).comp P₂')

omit [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [BorelSpace G] [μ.IsHaarMeasure] [μ.InnerRegular] [CompactSpace ↥L] [BorelSpace ↥L] [ν.IsHaarMeasure] [IsProbabilityMeasure ν] [ν.InnerRegular] [CompleteSpace H] [CompleteSpace H'] in
theorem linkingForward_left (y : LinkingSpace μ L ν (H := H)) :
    P₁' (linkingForward μ L ν V y) = V.compLpL 2 ν (P₁ y) := by
  change V.compLpL 2 ν (P₁ y) + 0 = _
  exact add_zero _

omit [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [BorelSpace G] [μ.IsHaarMeasure] [μ.InnerRegular] [CompactSpace ↥L] [BorelSpace ↥L] [ν.IsHaarMeasure] [IsProbabilityMeasure ν] [ν.InnerRegular] [CompleteSpace H] [CompleteSpace H'] in
theorem linkingForward_right (y : LinkingSpace μ L ν (H := H)) :
    P₂' (linkingForward μ L ν V y) = V.compLpL 2 μ (P₂ y) := by
  change 0 + V.compLpL 2 μ (P₂ y) = _
  exact zero_add _

omit [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [BorelSpace G] [μ.IsHaarMeasure] [μ.InnerRegular] [CompactSpace ↥L] [BorelSpace ↥L] [ν.IsHaarMeasure] [IsProbabilityMeasure ν] [ν.InnerRegular] in
theorem linkingBackward_left (y : LinkingSpace μ L ν (H := H')) :
    P₁ (linkingBackward μ L ν V y) = (adjoint V).compLpL 2 ν (P₁' y) := by
  change (adjoint V).compLpL 2 ν (P₁' y) + 0 = _
  exact add_zero _

omit [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [BorelSpace G] [μ.IsHaarMeasure] [μ.InnerRegular] [CompactSpace ↥L] [BorelSpace ↥L] [ν.IsHaarMeasure] [IsProbabilityMeasure ν] [ν.InnerRegular] in
theorem linkingBackward_right (y : LinkingSpace μ L ν (H := H')) :
    P₂ (linkingBackward μ L ν V y) = (adjoint V).compLpL 2 μ (P₂' y) := by
  change 0 + (adjoint V).compLpL 2 μ (P₂' y) = _
  exact zero_add _

omit [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [BorelSpace G] [μ.IsHaarMeasure] [μ.InnerRegular] [CompactSpace ↥L] [BorelSpace ↥L] [ν.IsHaarMeasure] [IsProbabilityMeasure ν] [ν.InnerRegular] [CompleteSpace H] [CompleteSpace H'] in
theorem linkingForward_inl (u : Lp H 2 ν) :
    linkingForward μ L ν V (J₁ u) = J₁' (V.compLpL 2 ν u) := by
  change J₁' (V.compLpL 2 ν u) + J₂' (V.compLpL 2 μ 0) = _
  rw [map_zero, map_zero, add_zero]

omit [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [BorelSpace G] [μ.IsHaarMeasure] [μ.InnerRegular] [CompactSpace ↥L] [BorelSpace ↥L] [ν.IsHaarMeasure] [IsProbabilityMeasure ν] [ν.InnerRegular] [CompleteSpace H] [CompleteSpace H'] in
theorem linkingForward_inr (u : Lp H 2 μ) :
    linkingForward μ L ν V (J₂ u) = J₂' (V.compLpL 2 μ u) := by
  change J₁' (V.compLpL 2 ν 0) + J₂' (V.compLpL 2 μ u) = _
  rw [map_zero, map_zero, zero_add]

omit [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [BorelSpace G] [μ.IsHaarMeasure] [μ.InnerRegular] [CompactSpace ↥L] [BorelSpace ↥L] [ν.IsHaarMeasure] [IsProbabilityMeasure ν] [ν.InnerRegular] in
theorem linkingBackward_inl (u : Lp H' 2 ν) :
    linkingBackward μ L ν V (J₁' u) = J₁ ((adjoint V).compLpL 2 ν u) := by
  change J₁ ((adjoint V).compLpL 2 ν u) + J₂ ((adjoint V).compLpL 2 μ 0) = _
  rw [map_zero, map_zero, add_zero]

omit [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [BorelSpace G] [μ.IsHaarMeasure] [μ.InnerRegular] [CompactSpace ↥L] [BorelSpace ↥L] [ν.IsHaarMeasure] [IsProbabilityMeasure ν] [ν.InnerRegular] in
theorem linkingBackward_inr (u : Lp H' 2 μ) :
    linkingBackward μ L ν V (J₂' u) = J₂ ((adjoint V).compLpL 2 μ u) := by
  change J₁ ((adjoint V).compLpL 2 ν 0) + J₂ ((adjoint V).compLpL 2 μ u) = _
  rw [map_zero, map_zero, zero_add]

omit [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [SecondCountableTopology G] [BorelSpace G] [CompactSpace ↥L] [LocallyCompactSpace G] [InnerRegular ν] [IsProbabilityMeasure ν] [IsHaarMeasure μ]
  [InnerRegular μ] [IsHaarMeasure ν] [BorelSpace L] in
theorem adjoint_linkingForward :
    adjoint (linkingForward μ L ν V) = linkingBackward μ L ν V := by
  unfold linkingForward linkingBackward
  rw [map_add, adjoint_comp, adjoint_comp, adjoint_comp, adjoint_comp, adjoint_leftInclusion,
    adjoint_leftProjection, adjoint_rightInclusion, adjoint_rightProjection, adjoint_compLpL,
    adjoint_compLpL, ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc]

include hV hV₁ in
theorem linking_compression (z : Linking μ L ν β π) :
    (linkingForward μ L ν V).comp (z.val.comp (linkingBackward μ L ν V)) ∈
        linkingAlgebra μ L ν β π' ∧
      z.val.comp (linkingBackward μ L ν V) = (linkingBackward μ L ν V).comp
        ((linkingForward μ L ν V).comp (z.val.comp (linkingBackward μ L ν V))) := by
  set w := (linkingForward μ L ν V).comp (z.val.comp (linkingBackward μ L ν V)) with hw
  have hz := z.property
  have ha := base_compression L ν β π π' V hV hV₁ hz.1
  have hx := vector_compression μ L ν β π π' V hV hV₁ hz.2.1
  have hy := vector_compression μ L ν β π π' V hV hV₁ hz.2.2.1
  have hc := induced_compression μ L β π π' V hV hV₁ hz.2.2.2
  have h₁₁ : (P₁').comp (w.comp J₁') =
      (V.compLpL 2 ν).comp (((P₁).comp (z.val.comp J₁)).comp ((adjoint V).compLpL 2 ν)) := by
    refine ContinuousLinearMap.ext fun h => ?_
    change P₁' (linkingForward μ L ν V (z.val (linkingBackward μ L ν V (J₁' h)))) =
      V.compLpL 2 ν (P₁ (z.val (J₁ ((adjoint V).compLpL 2 ν h))))
    rw [linkingForward_left, linkingBackward_inl]
  have h₂₁ : (P₂').comp (w.comp J₁') =
      (V.compLpL 2 μ).comp (((P₂).comp (z.val.comp J₁)).comp ((adjoint V).compLpL 2 ν)) := by
    refine ContinuousLinearMap.ext fun h => ?_
    change P₂' (linkingForward μ L ν V (z.val (linkingBackward μ L ν V (J₁' h)))) =
      V.compLpL 2 μ (P₂ (z.val (J₁ ((adjoint V).compLpL 2 ν h))))
    rw [linkingForward_right, linkingBackward_inl]
  have h₁₂ : (P₁').comp (w.comp J₂') =
      (V.compLpL 2 ν).comp (((P₁).comp (z.val.comp J₂)).comp ((adjoint V).compLpL 2 μ)) := by
    refine ContinuousLinearMap.ext fun h => ?_
    change P₁' (linkingForward μ L ν V (z.val (linkingBackward μ L ν V (J₂' h)))) =
      V.compLpL 2 ν (P₁ (z.val (J₂ ((adjoint V).compLpL 2 μ h))))
    rw [linkingForward_left, linkingBackward_inr]
  have h₂₂ : (P₂').comp (w.comp J₂') =
      (V.compLpL 2 μ).comp (((P₂).comp (z.val.comp J₂)).comp ((adjoint V).compLpL 2 μ)) := by
    refine ContinuousLinearMap.ext fun h => ?_
    change P₂' (linkingForward μ L ν V (z.val (linkingBackward μ L ν V (J₂' h)))) =
      V.compLpL 2 μ (P₂ (z.val (J₂ ((adjoint V).compLpL 2 μ h))))
    rw [linkingForward_right, linkingBackward_inr]
  have h₁₂' : adjoint ((P₁').comp (w.comp J₂')) = (V.compLpL 2 μ).comp
      ((adjoint ((P₁).comp (z.val.comp J₂))).comp ((adjoint V).compLpL 2 ν)) := by
    rw [h₁₂, adjoint_comp, adjoint_comp, adjoint_compLpL, adjoint_compLpL, adjoint_adjoint,
      ContinuousLinearMap.comp_assoc]
  refine ⟨⟨h₁₁ ▸ ha.1, h₂₁ ▸ hx.1, h₁₂' ▸ hy.1, h₂₂ ▸ hc.1⟩, ?_⟩
  have h₁₂'' : ((P₁).comp (z.val.comp J₂)).comp ((adjoint V).compLpL 2 μ) =
      ((adjoint V).compLpL 2 ν).comp ((P₁').comp (w.comp J₂')) := by
    have h := congrArg (fun T : Lp H 2 ν →L[ℂ] Lp H' 2 μ => adjoint T)
      (show (V.compLpL 2 μ).comp (adjoint ((P₁).comp (z.val.comp J₂))) =
        (adjoint ((P₁').comp (w.comp J₂'))).comp (V.compLpL 2 ν) by
          rw [h₁₂']
          exact hy.2.2)
    simpa only [adjoint_comp, adjoint_compLpL, adjoint_adjoint] using h
  have e₁ (h : Lp H' 2 ν) : (P₁).comp (z.val.comp J₁) ((adjoint V).compLpL 2 ν h) =
      (adjoint V).compLpL 2 ν ((P₁').comp (w.comp J₁') h) := by
    rw [h₁₁]
    exact DFunLike.congr_fun ha.2.1 h
  have e₂ (h : Lp H' 2 ν) : (P₂).comp (z.val.comp J₁) ((adjoint V).compLpL 2 ν h) =
      (adjoint V).compLpL 2 μ ((P₂').comp (w.comp J₁') h) := by
    rw [h₂₁]
    exact DFunLike.congr_fun hx.2.1 h
  have e₃ (h : Lp H' 2 μ) : (P₁).comp (z.val.comp J₂) ((adjoint V).compLpL 2 μ h) =
      (adjoint V).compLpL 2 ν ((P₁').comp (w.comp J₂') h) :=
    DFunLike.congr_fun h₁₂'' h
  have e₄ (h : Lp H' 2 μ) : (P₂).comp (z.val.comp J₂) ((adjoint V).compLpL 2 μ h) =
      (adjoint V).compLpL 2 μ ((P₂').comp (w.comp J₂') h) := by
    rw [h₂₂]
    exact DFunLike.congr_fun hc.2.1 h
  have hsum (y : LinkingSpace μ L ν (H := H)) : J₁ (P₁ y) + J₂ (P₂ y) = y :=
    DFunLike.congr_fun (inclusion_projection_sum (E := Lp H 2 ν) (F := Lp H 2 μ)) y
  have hsum' (y : LinkingSpace μ L ν (H := H')) : J₁' (P₁' y) + J₂' (P₂' y) = y :=
    DFunLike.congr_fun (inclusion_projection_sum (E := Lp H' 2 ν) (F := Lp H' 2 μ)) y
  have hb (y : LinkingSpace μ L ν (H := H')) : linkingBackward μ L ν V y =
      J₁ ((adjoint V).compLpL 2 ν (P₁' y)) + J₂ ((adjoint V).compLpL 2 μ (P₂' y)) := rfl
  have key₁ (h : Lp H' 2 ν) : z.val (J₁ ((adjoint V).compLpL 2 ν h)) =
      linkingBackward μ L ν V (w (J₁' h)) := by
    rw [← hsum (z.val (J₁ ((adjoint V).compLpL 2 ν h))), hb]
    exact congrArg₂ (fun a b => J₁ a + J₂ b) (e₁ h) (e₂ h)
  have key₂ (h : Lp H' 2 μ) : z.val (J₂ ((adjoint V).compLpL 2 μ h)) =
      linkingBackward μ L ν V (w (J₂' h)) := by
    rw [← hsum (z.val (J₂ ((adjoint V).compLpL 2 μ h))), hb]
    exact congrArg₂ (fun a b => J₁ a + J₂ b) (e₃ h) (e₄ h)
  refine ContinuousLinearMap.ext fun y => ?_
  change z.val (linkingBackward μ L ν V y) = linkingBackward μ L ν V (w y)
  conv_rhs => rw [← hsum' y]
  rw [hb y, map_add, map_add, map_add, key₁, key₂]

omit [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [BorelSpace G] [μ.IsHaarMeasure] [μ.InnerRegular] [CompactSpace ↥L] [BorelSpace ↥L] [ν.IsHaarMeasure] [IsProbabilityMeasure ν] [ν.InnerRegular] in
include hV₁ in
theorem linkingForward_backward :
    (linkingForward μ L ν V).comp (linkingBackward μ L ν V) = ContinuousLinearMap.id ℂ _ := by
  have h₁ (h : Lp H' 2 ν) : V.compLpL 2 ν ((adjoint V).compLpL 2 ν h) = h :=
    DFunLike.congr_fun (compLpL_comp_eq_id ν V (adjoint V) hV₁) h
  have h₂ (h : Lp H' 2 μ) : V.compLpL 2 μ ((adjoint V).compLpL 2 μ h) = h :=
    DFunLike.congr_fun (compLpL_comp_eq_id μ V (adjoint V) hV₁) h
  have hsum' (y : LinkingSpace μ L ν (H := H')) : J₁' (P₁' y) + J₂' (P₂' y) = y :=
    DFunLike.congr_fun (inclusion_projection_sum (E := Lp H' 2 ν) (F := Lp H' 2 μ)) y
  refine ContinuousLinearMap.ext fun y => ?_
  change J₁' (V.compLpL 2 ν (P₁ (linkingBackward μ L ν V y))) +
    J₂' (V.compLpL 2 μ (P₂ (linkingBackward μ L ν V y))) = y
  rw [linkingBackward_left, linkingBackward_right, h₁, h₂, hsum']

def compressionHom : Linking μ L ν β π →⋆ₙₐ[ℂ] Linking μ L ν β π' := by
  refine
    { toFun := fun z => ⟨(linkingForward μ L ν V).comp (z.val.comp (linkingBackward μ L ν V)),
        (linking_compression μ L ν β π π' V hV hV₁ z).1⟩
      map_smul' := fun r z => Subtype.ext ?_
      map_zero' := Subtype.ext ?_
      map_add' := fun z w => Subtype.ext ?_
      map_mul' := fun z w => Subtype.ext ?_
      map_star' := fun z => Subtype.ext ?_ }
  · change (linkingForward μ L ν V).comp ((r • z.val).comp (linkingBackward μ L ν V)) =
      r • (linkingForward μ L ν V).comp (z.val.comp (linkingBackward μ L ν V))
    rw [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul]
  · change (linkingForward μ L ν V).comp ((0 : LinkingSpace μ L ν (H := H) →L[ℂ]
      LinkingSpace μ L ν (H := H)).comp (linkingBackward μ L ν V)) = 0
    rw [ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero]
  · change (linkingForward μ L ν V).comp ((z.val + w.val).comp (linkingBackward μ L ν V)) =
      (linkingForward μ L ν V).comp (z.val.comp (linkingBackward μ L ν V)) +
        (linkingForward μ L ν V).comp (w.val.comp (linkingBackward μ L ν V))
    rw [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add]
  · change (linkingForward μ L ν V).comp ((z.val * w.val).comp (linkingBackward μ L ν V)) =
      ((linkingForward μ L ν V).comp (z.val.comp (linkingBackward μ L ν V))) *
        ((linkingForward μ L ν V).comp (w.val.comp (linkingBackward μ L ν V)))
    have h := (linking_compression μ L ν β π π' V hV hV₁ w).2
    refine ContinuousLinearMap.ext fun y => ?_
    have hy := DFunLike.congr_fun h y
    change linkingForward μ L ν V (z.val (w.val (linkingBackward μ L ν V y))) =
      linkingForward μ L ν V (z.val (linkingBackward μ L ν V (linkingForward μ L ν V
        (w.val (linkingBackward μ L ν V y)))))
    exact congrArg (fun t => linkingForward μ L ν V (z.val t)) hy
  · change (linkingForward μ L ν V).comp ((star z.val).comp (linkingBackward μ L ν V)) =
      star ((linkingForward μ L ν V).comp (z.val.comp (linkingBackward μ L ν V)))
    rw [star_eq_adjoint, star_eq_adjoint, adjoint_comp, adjoint_comp,
      ← adjoint_linkingForward μ L ν V, adjoint_adjoint, ContinuousLinearMap.comp_assoc]

theorem compressionHom_val (z : Linking μ L ν β π) :
    (compressionHom μ L ν β π π' V hV hV₁ z).val =
      (linkingForward μ L ν V).comp (z.val.comp (linkingBackward μ L ν V)) := rfl

theorem compressionHom_base (a : baseAlgebra L ν β π) :
    compressionHom μ L ν β π π' V hV hV₁ (baseCornerMap μ L ν β π a) =
      baseCornerMap μ L ν β π' ⟨_, (base_compression L ν β π π' V hV hV₁ a.property).1⟩ := by
  refine Subtype.ext (ContinuousLinearMap.ext fun y => ?_)
  change linkingForward μ L ν V (J₁ (a.val (P₁ (linkingBackward μ L ν V y)))) =
    J₁' (V.compLpL 2 ν (a.val ((adjoint V).compLpL 2 ν (P₁' y))))
  rw [linkingBackward_left, linkingForward_inl]

theorem compressionHom_vector (x : vectorSpace μ L ν β π) :
    compressionHom μ L ν β π π' V hV hV₁ (vectorElement μ L ν β π x) =
      vectorElement μ L ν β π' ⟨_, (vector_compression μ L ν β π π' V hV hV₁ x.property).1⟩ := by
  refine Subtype.ext (ContinuousLinearMap.ext fun y => ?_)
  change linkingForward μ L ν V (J₂ (x.val (P₁ (linkingBackward μ L ν V y)))) =
    J₂' (V.compLpL 2 μ (x.val ((adjoint V).compLpL 2 ν (P₁' y))))
  rw [linkingBackward_left, linkingForward_inr]

theorem compressionHom_induced (c : inducedAlgebra μ L β π) :
    compressionHom μ L ν β π π' V hV hV₁ (inducedCornerMap μ L ν β π c) =
      inducedCornerMap μ L ν β π' ⟨_, (induced_compression μ L β π π' V hV hV₁ c.property).1⟩ := by
  refine Subtype.ext (ContinuousLinearMap.ext fun y => ?_)
  change linkingForward μ L ν V (J₂ (c.val (P₂ (linkingBackward μ L ν V y)))) =
    J₂' (V.compLpL 2 μ (c.val ((adjoint V).compLpL 2 μ (P₂' y))))
  rw [linkingBackward_right, linkingForward_inr]

theorem compressionHom_injective (hπ : Injective π) (hπ' : Injective π') :
    Injective (compressionHom μ L ν β π π' V hV hV₁) := by
  have hbase : ∀ a ∈ baseAlgebra L ν β π,
      ‖(V.compLpL 2 ν).comp (a.comp ((adjoint V).compLpL 2 ν))‖ = ‖a‖ := by
    intro a ha
    have hc : Continuous fun a : Lp H 2 ν →L[ℂ] Lp H 2 ν =>
        (V.compLpL 2 ν).comp (a.comp ((adjoint V).compLpL 2 ν)) :=
      continuous_const.clm_comp (continuous_id.clm_comp continuous_const)
    refine closure_minimal (t := {a | ‖(V.compLpL 2 ν).comp (a.comp ((adjoint V).compLpL 2 ν))‖ =
      ‖a‖}) ?_ (isClosed_eq hc.norm continuous_norm) ha
    rintro _ ⟨f, rfl⟩
    have he : (V.compLpL 2 ν).comp ((baseIntegrated L ν β π f).comp ((adjoint V).compLpL 2 ν)) =
        baseIntegrated L ν β π' f := by
      rw [← ContinuousLinearMap.comp_assoc, base_intertwine L ν β π π' V hV f,
        ContinuousLinearMap.comp_assoc, compLpL_comp_eq_id ν V (adjoint V) hV₁,
        ContinuousLinearMap.comp_id]
    change ‖(V.compLpL 2 ν).comp ((baseIntegrated L ν β π f).comp ((adjoint V).compLpL 2 ν))‖ =
      ‖baseIntegrated L ν β π f‖
    rw [he]
    let : PartialOrder D := CStarAlgebra.spectralOrder D
    let : StarOrderedRing D := CStarAlgebra.spectralOrderedRing D
    exact norm_haarRegular_eq_of_faithful β ν π' hπ' π hπ (show Lp D 1 ν from f)
  refine (injective_iff_map_eq_zero _).mpr fun z hz => ?_
  have hcol (u : Linking μ L ν β π) (hu : u ∈ baseColumns μ L ν β π) : z * u = 0 := by
    have hue : u.val.comp ((J₁).comp P₁) = u.val := by
      rcases hu with ⟨a, rfl⟩ | ⟨x, rfl⟩ <;>
        refine ContinuousLinearMap.ext fun y => ?_
      · change J₁ (a.val (P₁ (J₁ (P₁ y)))) = J₁ (a.val (P₁ y))
        rfl
      · change J₂ (x.val (P₁ (J₁ (P₁ y)))) = J₂ (x.val (P₁ y))
        rfl
    set w := star (z * u) * (z * u) with hw
    set b := (P₁).comp (w.val.comp J₁) with hb
    have hbmem : b ∈ baseAlgebra L ν β π := w.property.1
    have hwe : w = baseCornerMap μ L ν β π ⟨b, hbmem⟩ := by
      have hr : w.val.comp ((J₁).comp P₁) = w.val := by
        change ((star (z * u)).val.comp (z.val.comp u.val)).comp ((J₁).comp P₁) =
          (star (z * u)).val.comp (z.val.comp u.val)
        rw [ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc, hue]
      have hl : ((J₁).comp P₁).comp w.val = w.val := by
        have h := congrArg (fun T => adjoint T) hr
        have hs : adjoint w.val = w.val := by
          rw [← star_eq_adjoint]
          exact congrArg Subtype.val (show star w = w by rw [hw, star_mul, star_star])
        simpa only [adjoint_comp, adjoint_leftInclusion, adjoint_leftProjection, hs] using h
      refine Subtype.ext ?_
      change w.val = (J₁).comp (b.comp P₁)
      conv_lhs => rw [← hl, ← hr]
      rfl
    have h0 : compressionHom μ L ν β π π' V hV hV₁ w = 0 := by
      rw [hw, map_mul, map_star, map_mul, hz, zero_mul, mul_zero]
    rw [hwe, compressionHom_base] at h0
    have h1 : (V.compLpL 2 ν).comp (b.comp ((adjoint V).compLpL 2 ν)) = 0 := by
      have h := congrArg (fun t : Linking μ L ν β π' =>
        (leftProjection (Lp H' 2 ν) (Lp H' 2 μ)).comp
          (t.val.comp (leftInclusion (Lp H' 2 ν) (Lp H' 2 μ)))) h0
      refine Eq.trans ?_ (h.trans ?_)
      · rfl
      · change (P₁').comp ((0 : LinkingSpace μ L ν (H := H') →L[ℂ]
          LinkingSpace μ L ν (H := H')).comp J₁') = 0
        rw [ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero]
    have hb0 : b = 0 := by
      rw [← norm_eq_zero, ← hbase b hbmem, h1, norm_zero]
    have hw0 : w.val = 0 := by
      rw [hwe]
      change (J₁).comp (b.comp P₁) = 0
      rw [hb0, ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero]
    have hn : ‖(z * u).val‖ * ‖(z * u).val‖ = 0 := by
      rw [← CStarRing.norm_star_mul_self]
      change ‖w.val‖ = 0
      rw [hw0, norm_zero]
    exact Subtype.ext (norm_eq_zero.mp (mul_self_eq_zero.mp hn))
  have hzz : z.val.comp (star z).val = 0 := by
    have hcl : IsClosed {t : LinkingSpace μ L ν (H := H) →L[ℂ] LinkingSpace μ L ν (H := H) |
        z.val.comp t = 0} :=
      isClosed_eq (continuous_const.clm_comp continuous_id) continuous_const
    have hsub : columnSpan μ L ν β π (baseColumns μ L ν β π) ≤
        LinearMap.ker (compL ℂ (LinkingSpace μ L ν (H := H)) (LinkingSpace μ L ν (H := H))
          (LinkingSpace μ L ν (H := H)) z.val).toLinearMap := by
      refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) hcl
      rintro _ ⟨u, hu, v, hv, rfl⟩
      change (z * (u * star v)).val = 0
      rw [← mul_assoc, hcol u hu, zero_mul]
      rfl
    exact hsub (linking_mem_baseColumnSpan μ L ν β π (star z))
  have hn : ‖star z.val‖ * ‖star z.val‖ = 0 := by
    rw [← CStarRing.norm_star_mul_self, star_star]
    change ‖z.val.comp (star z).val‖ = 0
    rw [hzz, norm_zero]
  have h0 := norm_eq_zero.mp (mul_self_eq_zero.mp hn)
  exact Subtype.ext (star_eq_zero.mp h0)

end Bost.Criterion.Haar.Green
