module

public import Bost.Amenable.HigsonKasparovVacuumScalar

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace BoundedContinuousFunction
open scoped ZeroAtInfty

namespace Bost.Amenable.HigsonKasparov

open Bost.Analytic Bost.Statement Bost.Asymptotic ContinuousField FockSpace OAI.Pureness

universe u v

local instance vacuumFieldOpenTime : LocallyCompactSpace OpenTime :=
  isOpen_Ioo.locallyCompactSpace

local instance vacuumFieldDiracBase : LocallyCompactSpace DiracBase.{u} :=
  Homeomorph.ulift.isClosedEmbedding.locallyCompactSpace

theorem cfc_mul_projection {M : Type*} [CStarAlgebra M] {w p : M} (hw : IsSelfAdjoint w)
    (hp : IsStarProjection p) (hc : Commute w p) (h : ℂ → ℂ) (hh : Continuous h) (h0 : h 0 = 0) :
    cfc h w * p = cfc h (w * p) := by
  let D : StarSubalgebra ℂ M := StarSubalgebra.centralizer ℂ {p}
  have hmem (y : M) (hy : y ∈ D) : Commute y p := by
    have h := (StarSubalgebra.mem_centralizer_iff (R := ℂ)).mp hy p (mem_singleton p)
    exact h.1.symm
  have hwD : w ∈ D := by
    refine (StarSubalgebra.mem_centralizer_iff (R := ℂ)).mpr fun g hg => ?_
    rw [mem_singleton_iff.mp hg, hp.isSelfAdjoint.star_eq]
    exact ⟨hc.symm.eq, hc.symm.eq⟩
  have hclosed : IsClosed (D : Set M) := by
    have e : (D : Set M) = {y | y * p = p * y} := by
      ext y
      constructor
      · intro hy
        exact (hmem y hy).eq
      · intro hy
        refine (StarSubalgebra.mem_centralizer_iff (R := ℂ)).mpr fun g hg => ?_
        rw [mem_singleton_iff.mp hg, hp.isSelfAdjoint.star_eq]
        exact ⟨(show y * p = p * y from hy).symm, (show y * p = p * y from hy).symm⟩
    rw [e]
    exact isClosed_eq (continuous_id.mul continuous_const) (continuous_const.mul continuous_id)
  have : IsClosed (D : Set M) := hclosed
  let ψ : D →⋆ₙₐ[ℂ] M :=
    { toFun := fun y => (y : M) * p
      map_smul' := fun c y => smul_mul_assoc c (y : M) p
      map_zero' := zero_mul p
      map_add' := fun y z => add_mul (y : M) (z : M) p
      map_mul' := fun y z => by
        change (y : M) * (z : M) * p = (y : M) * p * ((z : M) * p)
        rw [mul_assoc (y : M) p, ← mul_assoc p, ← (hmem z z.property).eq, mul_assoc (z : M),
          hp.isIdempotentElem.eq, mul_assoc]
      map_star' := fun y => by
        change star (y : M) * p = star ((y : M) * p)
        rw [star_mul, hp.isSelfAdjoint.star_eq]
        exact (hmem (star (y : M)) (star_mem y.property)).eq }
  let w' : D := ⟨w, hwD⟩
  have hw' : IsSelfAdjoint w' := Subtype.ext hw
  have hψ : Continuous ψ := continuous_subtype_val.mul continuous_const
  have h₁ : ψ (cfcₙ h w') = cfcₙ h (ψ w') :=
    NonUnitalStarAlgHom.map_cfcₙ (S := ℂ) ψ h w' hh.continuousOn h0 hψ hw'.isStarNormal
      (hw'.map ψ).isStarNormal
  have h₂ : NonUnitalStarAlgHom.ofClass D.subtype (cfcₙ h w') = cfcₙ h w :=
    NonUnitalStarAlgHom.map_cfcₙ (S := ℂ) (NonUnitalStarAlgHom.ofClass D.subtype) h w' hh.continuousOn h0
      continuous_subtype_val hw'.isStarNormal hw.isStarNormal
  change ((cfcₙ h w' : D) : M) * p = cfcₙ h (w * p) at h₁
  change ((cfcₙ h w' : D) : M) = cfcₙ h w at h₂
  rw [h₂, cfcₙ_eq_cfc hh.continuousOn h0, cfcₙ_eq_cfc hh.continuousOn h0] at h₁
  exact h₁

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

abbrev vacuumOp (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    Fock H →L[ℂ] Fock H :=
  (vacuumProjection (H := H)).val

omit [CompleteSpace H] in
theorem isStarProjection_vacuumOperator : IsStarProjection (vacuumOp H) := by
  have h := isStarProjection_vacuumProjection (H := H)
  exact ⟨congrArg Subtype.val h.isIdempotentElem.eq, congrArg Subtype.val h.isSelfAdjoint.star_eq⟩

omit [CompleteSpace H] in
theorem vacuumOperator_mul_vacuumOperator (ξ : Fock H) : (vacuumOp H) ((vacuumOp H) ξ) = (vacuumOp H) ξ :=
  DFunLike.congr_fun (isStarProjection_vacuumOperator (H := H)).isIdempotentElem.eq ξ

def scalarVacuum : (DiracBase.{u} →ᵇ ℂ) →L[ℂ] (DiracBase.{u} →ᵇ (Fock H →L[ℂ] Fock H)) :=
  (ContinuousLinearMap.toSpanSingleton ℂ (vacuumOp H)).compLeftContinuousBounded DiracBase.{u}

omit [CompleteSpace H] in
theorem scalarVacuum_apply (F : DiracBase.{u} →ᵇ ℂ) (y : DiracBase.{u}) :
    scalarVacuum (H := H) F y = F y • (vacuumOp H) := rfl

omit [CompleteSpace H] in
theorem isAdjoint_scalarVacuum (c : ℂ) :
    (Bost.Amenable.hmod (Fock H)).IsAdjoint (c • (vacuumOp H)) (star c • (vacuumOp H)) := by
  have h : star c • (vacuumOp H) = ContinuousLinearMap.adjoint (c • (vacuumOp H)) := by
    rw [← ContinuousLinearMap.star_eq_adjoint, star_smul,
      (isStarProjection_vacuumOperator (H := H)).isSelfAdjoint.star_eq]
  rw [h]
  exact Bost.Amenable.isAdjoint_adjoint _

def vacuumFieldOperator (F : DiracBase.{u} →ᵇ ℂ) : (diracHilbert.{u} H).adjointable :=
  ⟨Bost.KK.Suspension.field (scalarVacuum F), Bost.KK.Suspension.field (scalarVacuum (star F)),
    Bost.KK.Suspension.isAdjoint_field (Bost.Criterion.Haar.scalar_isCStar ℂ)
      fun y => isAdjoint_scalarVacuum (F y)⟩

omit [CompleteSpace H] in
theorem vacuumFieldOperator_apply (F : DiracBase.{u} →ᵇ ℂ) (ξ : C₀(DiracBase.{u}, Fock H))
    (y : DiracBase.{u}) :
    (show C₀(DiracBase.{u}, Fock H) from (vacuumFieldOperator (H := H) F).val ξ) y =
      F y • (vacuumOp H) (ξ y) := rfl

omit [CompleteSpace H] in
theorem vacuumFieldOperator_ext {T S : (diracHilbert.{u} H).adjointable}
    (h : ∀ (ξ : C₀(DiracBase.{u}, Fock H)) (y : DiracBase.{u}),
      (show C₀(DiracBase.{u}, Fock H) from T.val ξ) y =
        (show C₀(DiracBase.{u}, Fock H) from S.val ξ) y) : T = S :=
  Subtype.ext (ContinuousLinearMap.ext fun ξ => ZeroAtInftyContinuousMap.ext fun y => h ξ y)

def vacuumFieldHom : (DiracBase.{u} →ᵇ ℂ) →⋆ₙₐ[ℂ] (diracHilbert.{u} H).adjointable where
  toFun := vacuumFieldOperator
  map_zero' := vacuumFieldOperator_ext fun ξ y => by
    change (0 : ℂ) • (vacuumOp H) (ξ y) = 0
    rw [zero_smul]
  map_add' F G := vacuumFieldOperator_ext fun ξ y => by
    change (F y + G y) • (vacuumOp H) (ξ y) = F y • (vacuumOp H) (ξ y) + G y • (vacuumOp H) (ξ y)
    rw [add_smul]
  map_mul' F G := vacuumFieldOperator_ext fun ξ y => by
    change (F y * G y) • (vacuumOp H) (ξ y) = F y • (vacuumOp H) (G y • (vacuumOp H) (ξ y))
    rw [map_smul, vacuumOperator_mul_vacuumOperator, mul_smul]
  map_smul' c F := vacuumFieldOperator_ext fun ξ y => by
    change (c * F y) • (vacuumOp H) (ξ y) = c • F y • (vacuumOp H) (ξ y)
    rw [mul_smul]
  map_star' F := Subtype.ext
    (((diracHilbert.{u} H).isAdjoint_star (vacuumFieldOperator F)).unique
      (show (diracHilbert.{u} H).IsAdjoint (vacuumFieldOperator F).val
          (vacuumFieldOperator (star F)).val from
        Bost.KK.Suspension.isAdjoint_field (Bost.Criterion.Haar.scalar_isCStar ℂ)
          fun y => isAdjoint_scalarVacuum (F y))).symm

omit [CompleteSpace H] in
theorem continuous_vacuumFieldHom : Continuous (vacuumFieldHom (H := H) :
    (DiracBase.{u} →ᵇ ℂ) → (diracHilbert.{u} H).adjointable) := by
  refine LipschitzWith.continuous (K := 1) (LipschitzWith.of_dist_le_mul fun F G => ?_)
  rw [NNReal.coe_one, one_mul, dist_eq_norm, ← map_sub]
  change ‖(vacuumFieldOperator (H := H) (F - G)).val‖ ≤ _
  refine (Bost.KK.Suspension.norm_field_le _).trans
    ((BoundedContinuousFunction.norm_le dist_nonneg).mpr fun y => ?_)
  rw [scalarVacuum_apply, norm_smul]
  have hP : ‖(vacuumOp H)‖ = 1 := norm_vacuumProjection
  rw [hP, mul_one, dist_eq_norm]
  exact (F - G).norm_coe_le_norm y

omit [CompleteSpace H] in
theorem vacuumFieldHom_compact (k : C₀(DiracBase.{u}, ℂ)) :
    (vacuumFieldHom (H := H) k.toBCF).val ∈ (diracHilbert.{u} H).compactOperators := by
  have h₀ : Tendsto (fun y : DiracBase.{u} => k y • (vacuumOp H)) (cocompact _) (𝓝 0) := by
    have h := (zero_at_infty k).smul_const (vacuumOp H)
    rwa [zero_smul] at h
  let T : C₀(DiracBase.{u}, Fock H →L[ℂ] Fock H) :=
    ⟨⟨fun y => k y • (vacuumOp H), k.continuous.smul continuous_const⟩, h₀⟩
  have hT : (vacuumFieldHom (H := H) k.toBCF).val =
      Bost.KK.Suspension.field (Bost.KK.Suspension.toBCFCLM (𝕜 := ℂ) T) :=
    ContinuousLinearMap.ext fun _ => ZeroAtInftyContinuousMap.ext fun _ => rfl
  rw [hT]
  change Bost.KK.Suspension.field (Bost.KK.Suspension.toBCFCLM (𝕜 := ℂ) T) ∈
    (Bost.KK.Suspension.c0Module (Bost.Criterion.Haar.scalar_isCStar ℂ)
      (Bost.Amenable.hmod (Fock H)) DiracBase.{u}).compactOperators
  rw [Bost.KK.Suspension.compact_eq_mixed]
  refine Bost.KK.Suspension.field_mem_mixedCompact (Bost.Criterion.Haar.scalar_isCStar ℂ)
    (M := Bost.Amenable.hmod (Fock H)) (Y := DiracBase.{u}) (Bost.Amenable.hmod (Fock H)) T
    fun y => ?_
  rw [← Bost.KK.Suspension.compact_eq_mixed]
  exact mem_compactOperators_hmod _ (k y • vacuumProjection (H := H)).property

variable {G : Type v} [Group G] [TopologicalSpace G] (A : AffineData H G)
  (hlinear : ∀ x, Continuous fun g => A.linear g x) (hcocycle : Continuous A.cocycle)

omit [CompleteSpace H] in
theorem translate_vacuumFieldHom (h₀ : ∀ g, A.cocycle g = 0) (g : G)
    (F : DiracBase.{u} →ᵇ ℂ) :
    (diracModule A hlinear hcocycle).translate g (vacuumFieldHom F) = vacuumFieldHom F := by
  refine Subtype.ext (ContinuousLinearMap.ext fun (ξ : C₀(DiracBase.{u}, Fock H)) => ?_)
  refine field_conj_apply (diracMove A hlinear hcocycle g) (diracMove A hlinear hcocycle g⁻¹)
    (fun y : DiracBase.{u} => fockRep A (openTime y.down.1) g) (fun _ _ => rfl) (fun η y => ?_)
    (scalarVacuum F) (scalarVacuum F) (fun y w => ?_) ξ
  · change fockRep A (openTime y.down.1) g⁻¹ (η y) = (fockRep A (openTime y.down.1) g).symm (η y)
    rw [map_inv]
    rfl
  · have h := congrArg Subtype.val (compactConj_vacuumProjection
      (fockRep A (openTime y.down.1) g) (fockRep_vacuum A h₀ (openTime y.down.1) g))
    have h' := DFunLike.congr_fun h w
    change fockRep A (openTime y.down.1) g
      ((vacuumOp H) ((fockRep A (openTime y.down.1) g).symm w)) = (vacuumOp H) w at h'
    change fockRep A (openTime y.down.1) g
      (F y • (vacuumOp H) ((fockRep A (openTime y.down.1) g).symm w)) = F y • (vacuumOp H) w
    rw [map_smul, h']

end Bost.Amenable.HigsonKasparov
