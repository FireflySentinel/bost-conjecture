module

public import Bost.Criterion.Haar.GreenCompression
public import Bost.Criterion.Haar.GreenReducedNorm

@[expose] public noncomputable section

open CategoryTheory MeasureTheory MeasureTheory.Measure ContinuousLinearMap Set Function
  TopologicalSpace
open scoped CompactlySupported BoundedContinuousFunction ENNReal InnerProductSpace CStarAlgebra
  Topology ZeroAtInfty

namespace Bost.Criterion.Haar.Green

open LocallyCompact Lafforgue.Dirac Analytic TopSide KK Statement MeyerNest

universe u v w

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ]
  (L : Subgroup G) [hL : IsClosed (L : Set G)] [CompactSpace L]

local instance isoCountableSubgroup : SecondCountableTopology L :=
  TopologicalSpace.Subtype.secondCountableTopology (L : Set G)

local instance isoLocallyCompactSubgroup : LocallyCompactSpace L := hL.locallyCompactSpace

variable [MeasurableSpace L] [BorelSpace L] (ν : Measure L) [IsHaarMeasure ν] [IsProbabilityMeasure ν]
  [InnerRegular ν]

section Separable

variable {D : Type u} [NonUnitalCStarAlgebra D] (β : IsometricAction ℂ L D) [β.PreservesStar]
  [β.StronglyContinuous]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (π : D →⋆ₙₐ[ℂ] (H →L[ℂ] H))

omit [μ.InnerRegular] [IsProbabilityMeasure ν] [ν.InnerRegular] [β.PreservesStar] in
theorem creation_sub (ξ η : C_c(G, D)) :
    creation μ L ν β π (ξ - η) = creation μ L ν β π ξ - creation μ L ν β π η := by
  refine ContinuousLinearMap.ext fun h => Lp.ext ?_
  filter_upwards [kernelCLM_ae μ ν (creationKernel L β π (ξ - η)) h,
    kernelCLM_ae μ ν (creationKernel L β π ξ) h, kernelCLM_ae μ ν (creationKernel L β π η) h,
    Lp.coeFn_sub (creation μ L ν β π ξ h) (creation μ L ν β π η h)] with x h₁ h₂ h₃ h₄
  change (creation μ L ν β π (ξ - η) h : G → H) x =
    ((creation μ L ν β π ξ h - creation μ L ν β π η h : Lp H 2 μ) : G → H) x
  rw [h₄, Pi.sub_apply]
  unfold creation
  rw [h₁, h₂, h₃, ← integral_sub (integrable_kernel _ _ _) (integrable_kernel _ _ _)]
  refine integral_congr_ae (ae_of_all _ fun m => ?_)
  change π (β m⁻¹ (ξ (x * (m : G)⁻¹) - η (x * (m : G)⁻¹))) (h m) =
    π (β m⁻¹ (ξ (x * (m : G)⁻¹))) (h m) - π (β m⁻¹ (η (x * (m : G)⁻¹))) (h m)
  rw [map_sub (β m⁻¹), map_sub, _root_.sub_apply]

omit [μ.InnerRegular] [ν.InnerRegular] in
theorem norm_creation_sq_le (ξ : C_c(G, D)) :
    ‖creation μ L ν β π ξ‖ ^ 2 ≤ ∫ x, ‖ξ x‖ ^ 2 ∂μ := by
  have hsq : Integrable (fun x => ‖ξ x‖ ^ 2) μ := by
    refine Continuous.integrable_of_hasCompactSupport (ξ.continuous.norm.pow 2) ?_
    exact ξ.hasCompactSupport.comp_left (g := fun d : D => ‖d‖ ^ 2) (by simp)
  have hp (l : L) : ‖pairingValue μ L β ξ ξ l‖ ≤ ∫ x, ‖ξ x‖ ^ 2 ∂μ := by
    have hsq' : Integrable (fun x => ‖ξ (x * l)‖ ^ 2) μ :=
      (measurePreserving_mul_subgroup μ L l).integrable_comp_of_integrable hsq
    refine (norm_integral_le_of_norm_le ((hsq.add hsq').const_mul (1 / 2))
      (ae_of_all _ fun x => ?_)).trans_eq ?_
    · refine (norm_mul_le _ _).trans ?_
      rw [norm_star, β.norm_apply]
      change ‖ξ x‖ * ‖ξ (x * l)‖ ≤ 1 / 2 * (‖ξ x‖ ^ 2 + ‖ξ (x * l)‖ ^ 2)
      nlinarith [sq_nonneg (‖ξ x‖ - ‖ξ (x * l)‖)]
    · change ∫ x, 1 / 2 * (‖ξ x‖ ^ 2 + ‖ξ (x * l)‖ ^ 2) ∂μ = _
      rw [integral_const_mul, integral_add hsq hsq',
        integral_mul_subgroup μ L (fun x => ‖ξ x‖ ^ 2) l]
      ring
  have h0 : (0 : ℝ) ≤ ∫ x, ‖ξ x‖ ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  have he : ‖creation μ L ν β π ξ‖ ^ 2 =
      ‖baseIntegrated L ν β π (baseElement L ν β (pairing μ L β ξ ξ))‖ := by
    rw [← adjoint_creation_comp_creation μ L ν β π ξ ξ, norm_adjoint_comp_self, pow_two]
  rw [he]
  exact ((baseCovariant L ν β π).integratedHaarAlgHom_norm_le ν _).trans
    ((norm_baseElement_le L ν β _).trans ((ContinuousMap.norm_le _ h0).mpr hp))

omit [μ.InnerRegular] [ν.InnerRegular] in
theorem isSeparable_creation [SeparableSpace D] :
    IsSeparable (range (creation μ L ν β π)) := by
  have : SecondCountableTopology D := UniformSpace.secondCountable_of_separable D
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩
  have hm (ξ : C_c(G, D)) : MemLp ξ 2 μ :=
    ξ.continuous.memLp_of_hasCompactSupport ξ.hasCompactSupport
  let t : C_c(G, D) → Lp D 2 μ := fun ξ => (hm ξ).toLp _
  have ht : IsSeparable (range t) := IsSeparable.of_separableSpace _
  obtain ⟨c, hcs, hc, hdense⟩ := ht.exists_countable_dense_subset
  choose! ξ hξ using fun y (hy : y ∈ c) => hcs hy
  refine ⟨(fun y => creation μ L ν β π (ξ y)) '' c, hc.image _, ?_⟩
  rintro _ ⟨η, rfl⟩
  refine (Metric.mem_closure_iff (α := Lp H 2 ν →L[ℂ] Lp H 2 μ)).mpr fun ε hε => ?_
  have hη : t η ∈ closure c := hdense (show t η ∈ range t from ⟨η, rfl⟩)
  obtain ⟨y, hy, h⟩ := Metric.mem_closure_iff.mp hη ε hε
  refine ⟨_, ⟨y, hy, rfl⟩, ?_⟩
  refine lt_of_eq_of_lt (dist_eq_norm (creation μ L ν β π η) (creation μ L ν β π (ξ y))) ?_
  rw [← creation_sub]
  have hn : ‖t η - y‖ ^ 2 = ∫ x, ‖(η - ξ y) x‖ ^ 2 ∂μ := by
    have he : t η - y = t (η - ξ y) := by
      conv_lhs => rw [← hξ y hy]
      exact (MemLp.toLp_sub (hm η) (hm (ξ y))).symm
    have h0 : (0 : ℝ) ≤ ∫ x, ‖(η - ξ y) x‖ ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
    have hv : ‖t (η - ξ y)‖ = (∫ x, ‖(η - ξ y) x‖ ^ 2 ∂μ) ^ (2⁻¹ : ℝ) := by
      rw [Lp.norm_toLp, (hm (η - ξ y)).eLpNorm_eq_integral_rpow_norm two_ne_zero
        ENNReal.ofNat_ne_top]
      have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
      simp only [h2, Real.rpow_two]
      exact ENNReal.toReal_ofReal (Real.rpow_nonneg h0 _)
    rw [he, hv, ← Real.rpow_natCast, ← Real.rpow_mul h0]
    norm_num
  have h' : ‖creation μ L ν β π (η - ξ y)‖ ≤ ‖t η - y‖ := by
    have h2 : ‖creation μ L ν β π (η - ξ y)‖ ^ 2 ≤ ‖t η - y‖ ^ 2 :=
      (norm_creation_sq_le μ L ν β π _).trans_eq hn.symm
    exact le_of_sq_le_sq h2 (norm_nonneg (t η - y))
  rw [dist_eq_norm] at h
  exact h'.trans_lt h

omit [MeasurableSpace G] [BorelSpace G] [IsProbabilityMeasure ν] in
theorem isSeparable_baseAlgebra [SeparableSpace D] :
    IsSeparable (baseAlgebra L ν β π : Set (Lp H 2 ν →L[ℂ] Lp H 2 ν)) := by
  have : SecondCountableTopology D := UniformSpace.secondCountable_of_separable D
  have : Fact ((1 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.one_ne_top⟩
  have h : IsSeparable (range ((baseCovariant L ν β π).integratedHaar ν)) :=
    isSeparable_range ((baseCovariant L ν β π).integratedHaar ν).continuous
  exact h.closure

omit hL [CompactSpace ↥L] [MeasurableSpace ↥L] [BorelSpace ↥L] [β.StronglyContinuous] in
theorem isSeparable_inducedAlgebra [SeparableSpace (Induced L β)] :
    IsSeparable (inducedAlgebra μ L β π : Set (Lp H 2 μ →L[ℂ] Lp H 2 μ)) := by
  have : SecondCountableTopology (Induced L β) := UniformSpace.secondCountable_of_separable _
  have : Fact ((1 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.one_ne_top⟩
  have h : IsSeparable (range ((inducedCovariant μ L β π).integratedHaar μ)) :=
    isSeparable_range ((inducedCovariant μ L β π).integratedHaar μ).continuous
  exact h.closure

theorem separableSpace_linking [SeparableSpace D] [SeparableSpace (Induced L β)] :
    SeparableSpace (Linking μ L ν β π) := by
  have hX : IsSeparable (vectorSpace μ L ν β π : Set (Lp H 2 ν →L[ℂ] Lp H 2 μ)) :=
    ((isSeparable_creation μ L ν β π).span (R := ℂ)).closure
  have hXa : IsSeparable ((fun x : Lp H 2 ν →L[ℂ] Lp H 2 μ => adjoint x) ''
      (vectorSpace μ L ν β π : Set (Lp H 2 ν →L[ℂ] Lp H 2 μ))) :=
    hX.image (ContinuousLinearMap.adjoint (𝕜 := ℂ) (E := Lp H 2 ν) (F := Lp H 2 μ)).continuous
  let J₁ := leftInclusion (Lp H 2 ν) (Lp H 2 μ)
  let J₂ := rightInclusion (Lp H 2 ν) (Lp H 2 μ)
  let P₁ := leftProjection (Lp H 2 ν) (Lp H 2 μ)
  let P₂ := rightProjection (Lp H 2 ν) (Lp H 2 μ)
  have h₁ := (isSeparable_baseAlgebra L ν β π).image
    (f := fun a => J₁.comp (a.comp P₁))
    (continuous_const.clm_comp (continuous_id.clm_comp continuous_const))
  have h₂ := hXa.image (f := fun a => J₁.comp (a.comp P₂))
    (continuous_const.clm_comp (continuous_id.clm_comp continuous_const))
  have h₃ := hX.image (f := fun a => J₂.comp (a.comp P₁))
    (continuous_const.clm_comp (continuous_id.clm_comp continuous_const))
  have h₄ := (isSeparable_inducedAlgebra μ L β π).image
    (f := fun a => J₂.comp (a.comp P₂))
    (continuous_const.clm_comp (continuous_id.clm_comp continuous_const))
  have h := IsSeparable.image (f := fun p : (LinkingSpace μ L ν (H := H) →L[ℂ]
      LinkingSpace μ L ν (H := H)) × (LinkingSpace μ L ν (H := H) →L[ℂ]
      LinkingSpace μ L ν (H := H)) × (LinkingSpace μ L ν (H := H) →L[ℂ]
      LinkingSpace μ L ν (H := H)) × (LinkingSpace μ L ν (H := H) →L[ℂ]
      LinkingSpace μ L ν (H := H)) => p.1 + p.2.1 + p.2.2.1 + p.2.2.2)
    (h₁.prod (h₂.prod (h₃.prod h₄)))
    (((continuous_fst.add (continuous_fst.comp continuous_snd)).add
      (continuous_fst.comp (continuous_snd.comp continuous_snd))).add
      (continuous_snd.comp (continuous_snd.comp continuous_snd)))
  refine (h.mono ?_).separableSpace
  intro z hz
  refine ⟨(J₁.comp ((P₁.comp (z.comp J₁)).comp P₁), J₁.comp ((P₁.comp (z.comp J₂)).comp P₂),
    J₂.comp ((P₂.comp (z.comp J₁)).comp P₁), J₂.comp ((P₂.comp (z.comp J₂)).comp P₂)),
    ⟨⟨_, hz.1, rfl⟩, ⟨_, ⟨_, hz.2.2.1, adjoint_adjoint _⟩, rfl⟩, ⟨_, hz.2.1, rfl⟩,
      ⟨_, hz.2.2.2, rfl⟩⟩, ?_⟩
  exact (block_decomposition z).symm

end Separable

end Bost.Criterion.Haar.Green
