module

public import Bost.Amenable.HigsonKasparovStageOriginElement

@[expose] public noncomputable section

open Set Filter Topology ContinuousLinearMap InnerProductSpace
open scoped ZeroAtInfty BoundedContinuousFunction InnerProductSpace

namespace Bost.Amenable.HigsonKasparov

open Deformation TensorHilbert FockSpace ContinuousField Bost.Analytic

attribute [local instance] suspendedDeformationOrder suspendedDeformationStarOrder
  suspendedOperatorOrder suspendedOperatorStarOrder

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace H] in
theorem originStage_direction : (affineOriginStage H).val.direction = ⊥ := by
  change (affineSpan ℝ ({0} : Set H)).direction = ⊥
  rw [direction_affineSpan, vectorSpan_singleton]

omit [CompleteSpace H] in
theorem mem_originNormal (x : H) : x ∈ (affineOriginStage H).val.directionᗮ := by
  refine (Submodule.mem_orthogonal _ _).mpr fun u hu => ?_
  rw [originStage_direction, Submodule.mem_bot] at hu
  rw [hu, inner_zero_left]

def originNormalIso : (affineOriginStage H).val.directionᗮ ≃ₗᵢ[ℝ] H :=
  { toFun := fun x => x.val
    invFun := fun x => ⟨x, mem_originNormal x⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
    norm_map' := fun _ => rfl }

omit [CompleteSpace H] in
theorem originNormalIso_apply (x : (affineOriginStage H).val.directionᗮ) :
    originNormalIso x = x.val := rfl

omit [CompleteSpace H] in
theorem twist_pure_vacuum_right {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (a : Fock E) :
    twist E F (TensorHilbert.pure a (FockSpace.vacuum (H := F))) =
      TensorHilbert.pure a FockSpace.vacuum := by
  refine (twistOp_pure E F _ _).trans ?_
  have hv : parity F (FockSpace.vacuum (H := F)) = FockSpace.vacuum := by
    rw [FockSpace.vacuum, parity_monomial, pow_zero, one_smul]
  have ha : (1 / 2 : ℂ) • (a + parity E a) + (1 / 2 : ℂ) • (a - parity E a) = a := by
    rw [← smul_add, add_add_sub_cancel, ← two_smul ℂ, smul_smul,
      show (1 / 2 : ℂ) * 2 = 1 by norm_num, one_smul]
  rw [hv, ← pure_add_left, ha]

theorem split_symm_pure_vacuum {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (p : Mode E) :
    (split (E := E) (F := F)).symm (TensorHilbert.pure (FockSpace.vector p) FockSpace.vacuum) =
      monomial (FockSpace.inl E F ∘ p.boson) (FockSpace.inl E F ∘ p.fermion) := by
  let q : Mode F := ⟨0, 0, Fin.elim0, Fin.elim0⟩
  have hq : FockSpace.vector q = FockSpace.vacuum (H := F) := by
    change monomial q.boson q.fermion = monomial _ _
    rfl
  rw [← hq, ← split_pairMode, LinearIsometryEquiv.symm_apply_apply]
  exact congrArg₂ (monomial (H := WithLp 2 (E × F)) (k := p.bosons) (l := p.fermions))
    (funext fun i => Fin.append_left _ _ i) (funext fun i => Fin.append_left _ _ i)

variable [TopologicalSpace.SeparableSpace H]

omit [CompleteSpace H] [TopologicalSpace.SeparableSpace H] in
theorem stageSplitting_origin (x : (affineOriginStage H).val.directionᗮ) :
    (stageSplitting (affineOriginStage H)).symm
      (FockSpace.inl _ (RealVec (finiteAffineDim H (affineOriginStage H))) x) = x.val := by
  refine (LinearIsometryEquiv.symm_apply_eq _).mpr ?_
  have h₁ : (affineOriginStage H).val.direction.orthogonalProjectionOnto x.val = 0 :=
    Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal x.property
  have h₂ : (affineOriginStage H).val.directionᗮ.orthogonalProjectionOnto x.val = x :=
    Submodule.orthogonalProjectionOnto_mem_subspace_eq_self x
  have h₃ : (affineOriginStage H).val.direction.orthogonalDecomposition x.val =
      WithLp.toLp 2 (0, x) := by
    rw [Submodule.orthogonalDecomposition_apply, h₁, h₂]
  have h₄ : (finiteAffineLinearChart H (affineOriginStage H)).symm 0 = 0 := map_zero _
  change _ = LinearIsometryEquiv.withLpProdCongr 2 (LinearIsometryEquiv.refl ℝ _)
    (finiteAffineLinearChart H (affineOriginStage H)).symm
      (LinearIsometryEquiv.withLpProdComm 2 ℝ _ _
        ((affineOriginStage H).val.direction.orthogonalDecomposition x.val))
  rw [h₃]
  change WithLp.toLp 2 (x, (0 : RealVec (finiteAffineDim H (affineOriginStage H)))) =
    WithLp.toLp 2 (x, (finiteAffineLinearChart H (affineOriginStage H)).symm 0)
  rw [h₄]

omit [CompleteSpace H] [TopologicalSpace.SeparableSpace H] in
theorem stageUnitary_pure_vacuum (a : Ioi (0 : ℝ))
    (z : Fock (affineOriginStage H).val.directionᗮ) :
    stageUnitary (affineOriginStage H) a (TensorHilbert.pure z FockSpace.vacuum) =
      secondQuantizationEquiv originNormalIso z := by
  have hs : stageShift (affineOriginStage H) a = 0 := by
    rw [stageShift, affineOriginStage_origin, smul_zero]
  let V := (secondQuantizationEquiv (originNormalIso (H := H))).toLinearIsometry.toContinuousLinearMap
  let U := (stageUnitary (affineOriginStage H) a).toLinearIsometry.toContinuousLinearMap
  have hd : Dense (Submodule.span ℂ
      (range (FockSpace.vector (H := (affineOriginStage H).val.directionᗮ))) :
        Set (Fock (affineOriginStage H).val.directionᗮ)) := by
    have h := dense_span_monomial_of (H := (affineOriginStage H).val.directionᗮ)
      (s := univ) (by rw [Submodule.span_univ]; exact dense_univ)
    refine h.mono (Submodule.span_mono ?_)
    rintro _ ⟨k, l, u, v, _, _, rfl⟩
    exact ⟨⟨k, l, u, v⟩, rfl⟩
  let W : Fock (affineOriginStage H).val.directionᗮ →L[ℂ] Fock H :=
    LinearMap.mkContinuous
      { toFun := fun z => stageUnitary (affineOriginStage H) a
          (TensorHilbert.pure z FockSpace.vacuum)
        map_add' := fun x y => by rw [pure_add_left, map_add]
        map_smul' := fun c x => by rw [pure_smul_left, map_smul, RingHom.id_apply] }
      1 fun z => by
        change ‖stageUnitary (affineOriginStage H) a (TensorHilbert.pure z FockSpace.vacuum)‖ ≤ _
        rw [LinearIsometryEquiv.norm_map, norm_pure, FockSpace.norm_vacuum, mul_one, one_mul]
  have h : W = V := by
    refine ContinuousLinearMap.ext_on hd ?_
    rintro _ ⟨p, rfl⟩
    change stageUnitary (affineOriginStage H) a
        (TensorHilbert.pure (FockSpace.vector p) FockSpace.vacuum) =
      secondQuantizationEquiv originNormalIso (monomial p.boson p.fermion)
    change translation (stageShift (affineOriginStage H) a)
      (secondQuantizationEquiv (stageSplitting (affineOriginStage H)).symm
        (split.symm (twist _ _ (TensorHilbert.pure (FockSpace.vector p) FockSpace.vacuum)))) = _
    rw [twist_pure_vacuum_right, split_symm_pure_vacuum, secondQuantizationEquiv_monomial,
      secondQuantizationEquiv_monomial, hs]
    refine (translationIsometry_zero _).trans
      (congrArg₂ monomial (funext fun i => ?_) (funext fun i => ?_))
    · exact stageSplitting_origin (p.boson i)
    · exact stageSplitting_origin (p.fermion i)
  exact DFunLike.congr_fun h z

omit [CompleteSpace H] [TopologicalSpace.SeparableSpace H] in
theorem conj_stageUnitary_tensorOp (a : Ioi (0 : ℝ))
    (S : Fock (affineOriginStage H).val.directionᗮ →L[ℂ]
      Fock (affineOriginStage H).val.directionᗮ) :
    (stageUnitary (affineOriginStage H) a).conjStarAlgEquiv
        (tensorOp S (1 : Fock (RealVec (finiteAffineDim H (affineOriginStage H))) →L[ℂ]
          Fock (RealVec (finiteAffineDim H (affineOriginStage H))))) =
      (secondQuantizationEquiv originNormalIso).conjStarAlgEquiv S := by
  have : Subsingleton (RealVec (finiteAffineDim H (affineOriginStage H))) :=
    subsingleton_realVec dim_originStage
  set U := stageUnitary (affineOriginStage H) a with hU
  set V := secondQuantizationEquiv (originNormalIso (H := H)) with hV
  have h : (U.conjStarAlgEquiv (tensorOp S 1)).comp
        U.toLinearIsometry.toContinuousLinearMap =
      (V.conjStarAlgEquiv S).comp U.toLinearIsometry.toContinuousLinearMap := by
    refine ext_pure fun x b => ?_
    have hb := fock_eq_inner_smul_vacuum b
    have hx (z : Fock (affineOriginStage H).val.directionᗮ) :
        U (TensorHilbert.pure z FockSpace.vacuum) = V z := stageUnitary_pure_vacuum a z
    change U (tensorOp S 1 (U.symm (U (TensorHilbert.pure x b)))) =
      V (S (V.symm (U (TensorHilbert.pure x b))))
    rw [U.symm_apply_apply, hb, pure_smul_right, map_smul, map_smul, map_smul, map_smul,
      map_smul, map_smul, tensorOp_pure, one_apply_eq_self, hx, hx, V.symm_apply_apply]
  refine ContinuousLinearMap.ext fun v => ?_
  obtain ⟨w, rfl⟩ := U.surjective v
  exact DFunLike.congr_fun h w

omit [TopologicalSpace.SeparableSpace H] in
theorem secondQuantization_vacuum {K K' : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    [NormedAddCommGroup K'] [InnerProductSpace ℝ K'] (U : K ≃ₗᵢ[ℝ] K') :
    secondQuantizationEquiv U FockSpace.vacuum = FockSpace.vacuum := by
  rw [FockSpace.vacuum, secondQuantizationEquiv_monomial, FockSpace.vacuum]
  exact congrArg₂ monomial (funext fun i : Fin 0 => i.elim0) (funext fun i : Fin 0 => i.elim0)

omit [TopologicalSpace.SeparableSpace H] in
theorem fiberHom_originLift (h : CompactWeight H) (P : FiniteAffineStage H)
    (hm : finiteAffineDim H P = 0) (a : Time) (g : C₀(ℝ, ℂ)) (x : ℝ) :
    fiberHom h P a (originLift hm g) x =
      (stageUnitary P (positiveTime a)).conjStarAlgEquiv
        (tensorOp ((normalData h P (positiveTime a)).oddTransform.fieldHom g x)
          (1 : StageFiber P →L[ℂ] StageFiber P)) := by
  have h₁ : stagePositive P a (originLift hm g) =
      scalarCoefficientSection g (1 : SpinSpace P →L[ℂ] SpinSpace P) :=
    deformationStagePositive_originLift hm a g
  have h₂ : stageSpectral h P (positiveTime a)
        (scalarCoefficientSection g (1 : SpinSpace P →L[ℂ] SpinSpace P)) x =
      tensorOp ((normalData h P (positiveTime a)).oddTransform.fieldHom g x)
        (1 : StageFiber P →L[ℂ] StageFiber P) :=
    (stageSpectral_elementary h P g 1 (positiveTime a) x).trans
      (congrArg (tensorOp ((normalData h P (positiveTime a)).oddTransform.fieldHom g x))
        (map_one (fiberUnitary P (positiveTime a)).conjStarAlgEquiv))
  exact (congrArg (fun z => stageEmbedding h P (positiveTime a) z x) h₁).trans
    (congrArg (stageUnitary P (positiveTime a)).conjStarAlgEquiv h₂)

omit [TopologicalSpace.SeparableSpace H] in
theorem fiberHom_originElement (h : CompactWeight H) (a : Time) (g : C₀(ℝ, ℂ)) (x : ℝ) :
    fiberHom h (affineOriginStage H) a (originElement g) x =
      (secondQuantizationEquiv originNormalIso).conjStarAlgEquiv
        ((normalData h (affineOriginStage H) (positiveTime a)).oddTransform.fieldHom g x) :=
  (fiberHom_originLift h (affineOriginStage H) dim_originStage a g x).trans
    (conj_stageUnitary_tensorOp (positiveTime a) _)

end Bost.Amenable.HigsonKasparov
