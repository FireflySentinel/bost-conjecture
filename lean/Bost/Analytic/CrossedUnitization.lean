module

public import Bost.Analytic.Unitization
public import Bost.Analytic.CoefficientMap
public import Bost.Analytic.SplitUnits

@[expose] public section

noncomputable section

namespace Bost.Analytic

open WithLp

variable {𝕜 G A : Type*} [NormedField 𝕜] [Group G] [NonUnitalNormedRing A]
    [NormedSpace 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
    (α : IsometricAction 𝕜 G A)

def unitizationAction : IsometricAction 𝕜 G (BanachUnitization 𝕜 A) where
  toMonoidHom :=
    { toFun := fun g => unitizationEquiv 𝕜 (α g) (α.map_smul g)
      map_one' := by
        apply RingEquiv.ext
        intro a
        apply ofLp_injective 1
        exact Unitization.ext rfl (by simp)
      map_mul' g h := by
        apply RingEquiv.ext
        intro a
        apply ofLp_injective 1
        exact Unitization.ext rfl (by
          change α (g * h) (ofLp a).snd = α g (α h (ofLp a).snd)
          exact α.mul_apply _ _ _) }
  norm_toMonoidHom g a := by
    change ‖unitizationEquiv 𝕜 (α g) (α.map_smul g) a‖ = ‖a‖
    simp only [unitization_norm_def, unitizationEquiv_first, unitizationEquiv_second, α.norm_apply]
  smul_toMonoidHom g r a := by
    apply ofLp_injective 1
    exact Unitization.ext rfl (by
      change α g (r • (ofLp a).snd) = r • α g (ofLp a).snd
      exact α.map_smul _ _ _)

abbrev ScalarCrossedProduct (𝕜 G : Type*) [NormedField 𝕜] [Group G] :=
  CrossedProduct (IsometricAction.trivial : IsometricAction 𝕜 G 𝕜)

theorem unitizationAction_quotient (g : G) (a : BanachUnitization 𝕜 A) :
    scalarQuotient 𝕜 (unitizationAction α g a) = scalarQuotient 𝕜 a := rfl

theorem unitizationAction_section (g : G) (r : 𝕜) :
    unitizationAction α g (scalarSection 𝕜 r) = scalarSection 𝕜 r := by
  apply ofLp_injective 1
  exact Unitization.ext rfl (map_zero (α g))

theorem unitizationAction_include (g : G) (a : A) :
    unitizationAction α g (includeIdeal 𝕜 a) = includeIdeal 𝕜 (α g a) := rfl

variable [CompleteSpace 𝕜] [CompleteSpace A]

def crossedScalarQuotient : CrossedProduct (unitizationAction α) →A[𝕜]
    ScalarCrossedProduct 𝕜 G where
  toAlgHom :=
    { CrossedProduct.mapCoefficients (scalarQuotient 𝕜).toAlgHom.toNonUnitalAlgHom
        (scalarQuotient_norm_le 𝕜) (unitizationAction_quotient α) with
      map_one' := by
        classical
        apply CrossedProduct.ext
        intro g
        change scalarQuotient 𝕜 ((1 : CrossedProduct (unitizationAction α)) g) =
          (1 : ScalarCrossedProduct 𝕜 G) g
        by_cases hg : g = 1 <;> simp [CrossedProduct.one_apply, hg]
      commutes' c := by
        classical
        apply CrossedProduct.ext
        intro g
        change scalarQuotient 𝕜 ((algebraMap 𝕜 (CrossedProduct (unitizationAction α)) c) g) =
          (algebraMap 𝕜 (ScalarCrossedProduct 𝕜 G) c) g
        rw [CrossedProduct.algebraMap_eq_single, CrossedProduct.algebraMap_eq_single]
        by_cases hg : g = 1
        · subst g
          rw [CrossedProduct.single_apply_self, CrossedProduct.single_apply_self]
          exact (scalarQuotient 𝕜 (I := A)).toAlgHom.commutes c
        · simp [CrossedProduct.single_apply_of_ne hg] }
  cont := CrossedProduct.continuous_coefficientLinearMap _ _

@[simp] theorem crossedScalarQuotient_apply (a : CrossedProduct (unitizationAction α)) (g : G) :
    crossedScalarQuotient α a g = scalarQuotient 𝕜 (a g) := rfl

def crossedScalarSection : ScalarCrossedProduct 𝕜 G →A[𝕜]
    CrossedProduct (unitizationAction α) where
  toAlgHom :=
    { CrossedProduct.mapCoefficients (scalarSection 𝕜).toAlgHom.toNonUnitalAlgHom
        (fun r => (scalarSection_norm (I := A) 𝕜 r).le)
        (fun g r => (unitizationAction_section α g r).symm) with
      map_one' := by
        classical
        apply CrossedProduct.ext
        intro g
        change scalarSection 𝕜 ((1 : ScalarCrossedProduct 𝕜 G) g) =
          (1 : CrossedProduct (unitizationAction α)) g
        by_cases hg : g = 1 <;> simp [CrossedProduct.one_apply, hg]
      commutes' c := by
        classical
        apply CrossedProduct.ext
        intro g
        change scalarSection 𝕜 ((algebraMap 𝕜 (ScalarCrossedProduct 𝕜 G) c) g) =
          (algebraMap 𝕜 (CrossedProduct (unitizationAction α)) c) g
        rw [CrossedProduct.algebraMap_eq_single, CrossedProduct.algebraMap_eq_single]
        by_cases hg : g = 1
        · subst g
          rw [CrossedProduct.single_apply_self, CrossedProduct.single_apply_self]
          exact (scalarSection 𝕜 (I := A)).toAlgHom.commutes c
        · simp [CrossedProduct.single_apply_of_ne hg] }
  cont := CrossedProduct.continuous_coefficientLinearMap _ _

@[simp] theorem crossedScalarSection_apply (a : ScalarCrossedProduct 𝕜 G) (g : G) :
    crossedScalarSection α a g = scalarSection 𝕜 (a g) := rfl

@[simp] theorem crossedScalarQuotient_section :
    (crossedScalarQuotient α).comp (crossedScalarSection α) = ContinuousAlgHom.id _ _ := by
  apply ContinuousAlgHom.ext
  intro a
  exact CrossedProduct.ext (fun _ => rfl)

def includeCrossedIdeal : CrossedProduct α →ₙₐ[𝕜] CrossedProduct (unitizationAction α) :=
  CrossedProduct.mapCoefficients (includeIdeal 𝕜) (fun a => (includeIdeal_norm 𝕜 a).le)
    (fun g a => (unitizationAction_include α g a).symm)

@[simp] theorem includeCrossedIdeal_apply (a : CrossedProduct α) (g : G) :
    includeCrossedIdeal α a g = includeIdeal 𝕜 (a g) := rfl

@[simp] theorem norm_includeCrossedIdeal (a : CrossedProduct α) :
    ‖includeCrossedIdeal α a‖ = ‖a‖ := by
  simp only [CrossedProduct.norm_eq_tsum, includeCrossedIdeal_apply, includeIdeal_norm]

theorem isometry_includeCrossedIdeal : Isometry (includeCrossedIdeal α) :=
  AddMonoidHomClass.isometry_of_norm _ (norm_includeCrossedIdeal α)

theorem mem_range_includeCrossedIdeal (a : CrossedProduct (unitizationAction α)) :
    a ∈ Set.range (includeCrossedIdeal α) ↔ crossedScalarQuotient α a = 0 := by
  constructor
  · rintro ⟨b, rfl⟩
    exact CrossedProduct.ext (fun g => scalarQuotient_includeIdeal 𝕜 (b g))
  · intro ha
    have hs : ∀ g, (ofLp (a g)).fst = 0 := fun g => congrArg (fun b : ScalarCrossedProduct 𝕜 G => b g) ha
    have hb : Summable fun g => ‖(ofLp (a g)).snd‖ :=
      a.summable_norm.of_nonneg_of_le (fun _ => norm_nonneg _) (fun g => by
        rw [unitization_norm_def]
        exact le_add_of_nonneg_left (norm_nonneg _))
    refine ⟨CrossedProduct.mk _ hb, CrossedProduct.ext (fun g => ?_)⟩
    apply ofLp_injective 1
    exact Unitization.ext (hs g).symm rfl

def crossedSplitGL {ι : Type*} [Fintype ι] [DecidableEq ι] :
    (Matrix ι ι (CrossedProduct (unitizationAction α)))ˣ ≃ₜ
      (mapGL (ι := ι) (crossedScalarQuotient α).toAlgHom.toRingHom).ker ×
      (Matrix ι ι (ScalarCrossedProduct 𝕜 G))ˣ :=
  splitGL (crossedScalarQuotient α).toAlgHom.toRingHom
    (crossedScalarSection α).toAlgHom.toRingHom
    (by
      apply RingHom.ext
      intro a
      exact DFunLike.congr_fun (crossedScalarQuotient_section α) a)
    (crossedScalarQuotient α).continuous (crossedScalarSection α).continuous

def crossedUnitizationLift : BanachUnitization 𝕜 (CrossedProduct α) →ₐ[𝕜]
    CrossedProduct (unitizationAction α) :=
  (Unitization.lift (includeCrossedIdeal α)).comp (unitizationAlgEquiv 𝕜).toAlgHom

@[simp] theorem crossedUnitizationLift_apply (a : BanachUnitization 𝕜 (CrossedProduct α)) :
    crossedUnitizationLift α a = algebraMap 𝕜 _ (ofLp a).fst +
      includeCrossedIdeal α (ofLp a).snd := rfl

theorem crossedUnitizationLift_scalar (a : BanachUnitization 𝕜 (CrossedProduct α)) :
    crossedScalarQuotient α (crossedUnitizationLift α a) =
      algebraMap 𝕜 (ScalarCrossedProduct 𝕜 G) (scalarQuotient 𝕜 a) := by
  have h : crossedScalarQuotient α (includeCrossedIdeal α (ofLp a).snd) = 0 :=
    (mem_range_includeCrossedIdeal α _).mp ⟨_, rfl⟩
  rw [crossedUnitizationLift_apply, map_add, h, add_zero, scalarQuotient_apply]
  exact (crossedScalarQuotient α).toAlgHom.commutes _

theorem crossedUnitizationLift_injective : Function.Injective (crossedUnitizationLift α) := by
  intro a b hab
  have hscalar := congrArg (crossedScalarQuotient α) hab
  rw [crossedUnitizationLift_scalar, crossedUnitizationLift_scalar] at hscalar
  have hfst : (ofLp a).fst = (ofLp b).fst := by
    have h := congrArg (fun z : ScalarCrossedProduct 𝕜 G => z 1) hscalar
    simpa only [CrossedProduct.algebraMap_eq_single, CrossedProduct.single_apply_self,
      Algebra.algebraMap_self_apply, scalarQuotient_apply] using h
  have hsnd : (ofLp a).snd = (ofLp b).snd := by
    apply (isometry_includeCrossedIdeal α).injective
    rw [crossedUnitizationLift_apply, crossedUnitizationLift_apply, hfst] at hab
    exact add_left_cancel hab
  exact ofLp_injective 1 (Unitization.ext hfst hsnd)

theorem crossedUnitizationLift_of_quotient_zero (a : CrossedProduct (unitizationAction α))
    (ha : crossedScalarQuotient α a = 0) :
    ∃ b : BanachUnitization 𝕜 (CrossedProduct α),
      scalarQuotient 𝕜 b = 0 ∧ crossedUnitizationLift α b = a := by
  obtain ⟨b, rfl⟩ := (mem_range_includeCrossedIdeal α a).mpr ha
  exact ⟨includeIdeal 𝕜 b, rfl, by simp only [crossedUnitizationLift_apply,
    show (ofLp (includeIdeal 𝕜 b)).fst = 0 from rfl, map_zero, zero_add, includeIdeal_second]⟩

theorem crossedNormalizedUnits_bijective {ι : Type*} [Fintype ι] [DecidableEq ι] :
    Function.Bijective (normalizedUnitsMap (ι := ι)
      (scalarQuotient 𝕜).toAlgHom.toRingHom (crossedScalarQuotient α).toAlgHom.toRingHom
      (crossedUnitizationLift α).toRingHom (algebraMap 𝕜 (ScalarCrossedProduct 𝕜 G))
      (RingHom.ext (crossedUnitizationLift_scalar α))) :=
  normalizedUnitsMap_bijective _ _ _ _ _ (crossedUnitizationLift_injective α)
    (crossedUnitizationLift_of_quotient_zero α)

theorem crossedScalarQuotient_norm_le (a : CrossedProduct (unitizationAction α)) :
    ‖crossedScalarQuotient α a‖ ≤ ‖a‖ := by
  simp only [CrossedProduct.norm_eq_tsum]
  apply (crossedScalarQuotient α a).summable_norm.tsum_le_tsum _ a.summable_norm
  intro g
  exact scalarQuotient_norm_le 𝕜 (a g)

theorem crossedUnitizationLift_norm_le (a : BanachUnitization 𝕜 (CrossedProduct α)) :
    ‖crossedUnitizationLift α a‖ ≤ ‖a‖ := by
  rw [crossedUnitizationLift_apply, unitization_norm_def]
  simpa only [norm_algebraMap', norm_includeCrossedIdeal] using
    norm_add_le (algebraMap 𝕜 (CrossedProduct (unitizationAction α)) (ofLp a).fst)
      (includeCrossedIdeal α (ofLp a).snd)

theorem crossedUnitizationLift_norm_ge (a : BanachUnitization 𝕜 (CrossedProduct α)) :
    ‖a‖ ≤ 3 * ‖crossedUnitizationLift α a‖ := by
  let r := (ofLp a).fst
  let b := (ofLp a).snd
  have hr : ‖r‖ ≤ ‖crossedUnitizationLift α a‖ := by
    simpa only [crossedUnitizationLift_scalar, norm_algebraMap', scalarQuotient_apply, r] using
      crossedScalarQuotient_norm_le α (crossedUnitizationLift α a)
  have he : includeCrossedIdeal α b = crossedUnitizationLift α a -
      algebraMap 𝕜 (CrossedProduct (unitizationAction α)) r := by
    rw [crossedUnitizationLift_apply]
    change includeCrossedIdeal α b =
      algebraMap 𝕜 _ r + includeCrossedIdeal α b - algebraMap 𝕜 _ r
    abel
  have hb : ‖b‖ ≤ ‖crossedUnitizationLift α a‖ + ‖r‖ := by
    rw [← norm_includeCrossedIdeal α b, he]
    simpa only [norm_algebraMap'] using
      norm_sub_le (crossedUnitizationLift α a)
        (algebraMap 𝕜 (CrossedProduct (unitizationAction α)) r)
  rw [unitization_norm_def]
  change ‖r‖ + ‖b‖ ≤ 3 * ‖crossedUnitizationLift α a‖
  linarith

theorem crossedUnitizationLift_closedEmbedding : Topology.IsClosedEmbedding (crossedUnitizationLift α) := by
  have hl : LipschitzWith 1 (crossedUnitizationLift α) :=
    LipschitzWith.of_dist_le_mul fun a b => by
      simpa only [dist_eq_norm, map_sub, NNReal.coe_one, one_mul] using
        crossedUnitizationLift_norm_le α (a - b)
  have ha : AntilipschitzWith 3 (crossedUnitizationLift α) :=
    AntilipschitzWith.of_le_mul_dist fun a b => by
      simpa only [dist_eq_norm, map_sub, NNReal.coe_ofNat] using
        crossedUnitizationLift_norm_ge α (a - b)
  exact ha.isClosedEmbedding hl.uniformContinuous

def crossedNormalizedUnits {ι : Type*} [Fintype ι] [DecidableEq ι] :
    (mapGL (ι := ι) (scalarQuotient 𝕜 (I := CrossedProduct α)).toAlgHom.toRingHom).ker ≃ₜ
    (mapGL (ι := ι) (crossedScalarQuotient α).toAlgHom.toRingHom).ker := by
  apply normalizedUnitsHomeomorph _ _ _ (algebraMap 𝕜 (ScalarCrossedProduct 𝕜 G))
    (RingHom.ext (crossedUnitizationLift_scalar α)) (crossedUnitizationLift_injective α)
    (crossedUnitizationLift_of_quotient_zero α)
  exact ((crossedUnitizationLift_closedEmbedding α).matrix_map.units_map).isEmbedding

def crossedUnitizationGL {ι : Type*} [Fintype ι] [DecidableEq ι] :
    (Matrix ι ι (CrossedProduct (unitizationAction α)))ˣ ≃ₜ
    (mapGL (ι := ι) (scalarQuotient 𝕜 (I := CrossedProduct α)).toAlgHom.toRingHom).ker ×
      (Matrix ι ι (ScalarCrossedProduct 𝕜 G))ˣ :=
  (crossedSplitGL α).trans ((crossedNormalizedUnits α).symm.prodCongr (Homeomorph.refl _))

end Bost.Analytic
