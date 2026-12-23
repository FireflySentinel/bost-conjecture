module

public import Bost.LocallyCompact.SeparableCoefficients
public import Bost.LocallyCompact.HaarFunctoriality

@[expose] public section

noncomputable section
open Set MeasureTheory MeasureTheory.Measure TopologicalSpace Topology

namespace Bost.LocallyCompact

variable {𝕜 : Type} {G A : Type*} [RCLike 𝕜] [SeparableSpace 𝕜] [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] [NonUnitalNormedRing A] [NormedSpace 𝕜 A]
  [NormedSpace ℝ A] [IsScalarTower ℝ 𝕜 A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A]
  [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [CompleteSpace A] [StarRing A] [ContinuousStar A]
  (α : IsometricAction 𝕜 G A) [α.StronglyContinuous]

local instance (B : NonUnitalStarSubalgebra 𝕜 A) : NormedSpace ℝ B :=
  inferInstanceAs (NormedSpace ℝ (B.toNonUnitalSubalgebra.toSubmodule.restrictScalars ℝ))

local instance (B : NonUnitalStarSubalgebra 𝕜 A) : IsScalarTower ℝ 𝕜 B :=
  ⟨fun a c v => Subtype.ext (smul_assoc a c v.val)⟩

local instance (B : NonUnitalStarSubalgebra 𝕜 A) : IsScalarTower ℝ B B :=
  ⟨fun a v w => Subtype.ext (smul_assoc a v.val w.val)⟩

local instance (B : NonUnitalStarSubalgebra 𝕜 A) : SMulCommClass ℝ B B :=
  ⟨fun a v w => Subtype.ext (smul_comm a v.val w.val)⟩

variable {B : NonUnitalStarSubalgebra 𝕜 A} (hB : ∀ g : G, MapsTo (α g) (B : Set A) (B : Set A))

def restrictCoefficients : IsometricAction 𝕜 G B where
  toMonoidHom :=
    { toFun := fun g =>
        { toFun := fun a => ⟨α g a.val,hB g a.property⟩
          invFun := fun a => ⟨α g⁻¹ a.val,hB g⁻¹ a.property⟩
          left_inv := fun a => Subtype.ext (by
            change α g⁻¹ (α g a.val) = a.val
            rw [← α.mul_apply, inv_mul_cancel, α.one_apply])
          right_inv := fun a => Subtype.ext (by
            change α g (α g⁻¹ a.val) = a.val
            rw [← α.mul_apply, mul_inv_cancel, α.one_apply])
          map_add' := fun a b => Subtype.ext (map_add (α g) a.val b.val)
          map_mul' := fun a b => Subtype.ext (map_mul (α g) a.val b.val) }
      map_one' := RingEquiv.ext fun a => Subtype.ext (α.one_apply a.val)
      map_mul' := fun g h => RingEquiv.ext fun a => Subtype.ext (α.mul_apply g h a.val) }
  norm_toMonoidHom g a := α.norm_apply g a.val
  smul_toMonoidHom g c a := Subtype.ext (α.map_smul g c a.val)

instance : (restrictCoefficients α hB).StronglyContinuous where
  continuous_orbit a := (IsometricAction.StronglyContinuous.continuous_orbit (α := α) a.val).subtype_mk _

variable (μ : Measure G) [IsMulLeftInvariant μ] [SFinite μ] [CompleteSpace B]

def CoefficientHaar : Type _ := HaarCrossedProduct (restrictCoefficients α hB) μ

local notation "L" => HaarCrossedProduct (restrictCoefficients α hB) μ

instance : NonUnitalNormedRing (CoefficientHaar α hB μ) := inferInstanceAs (NonUnitalNormedRing L)
instance : NormedSpace 𝕜 (CoefficientHaar α hB μ) := inferInstanceAs (NormedSpace 𝕜 L)
instance : CompleteSpace (CoefficientHaar α hB μ) := inferInstanceAs (CompleteSpace L)
instance : IsScalarTower 𝕜 (CoefficientHaar α hB μ) (CoefficientHaar α hB μ) :=
  inferInstanceAs (IsScalarTower 𝕜 L L)
instance : SMulCommClass 𝕜 (CoefficientHaar α hB μ) (CoefficientHaar α hB μ) :=
  inferInstanceAs (SMulCommClass 𝕜 L L)

def includeCoefficients (B : NonUnitalStarSubalgebra 𝕜 A) : B →ₙₐ[𝕜] A :=
  (NonUnitalStarSubalgebraClass.subtype B).toNonUnitalAlgHom

def includeCoefficientHaar : CoefficientHaar α hB μ →ₙₐ[𝕜] HaarCrossedProduct α μ :=
  HaarCrossedProduct.mapCoefficients (α := restrictCoefficients α hB) (β := α) (μ := μ)
    (includeCoefficients B) continuous_subtype_val (fun _ _ => rfl)

omit [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] in
omit [SeparableSpace 𝕜] [ContinuousStar A] in
theorem includeCoefficientHaar_ae (x : CoefficientHaar α hB μ) :
    (fun g => includeCoefficientHaar α hB μ x g) =ᵐ[μ] fun g => ((show L from x) g).val :=
  HaarCrossedProduct.coe_mapCoefficients (α := restrictCoefficients α hB) (β := α) (μ := μ)
    (includeCoefficients B) continuous_subtype_val (fun _ _ => rfl) x

omit [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] in
omit [SeparableSpace 𝕜] [ContinuousStar A] in
theorem isometry_includeCoefficientHaar : Isometry (includeCoefficientHaar α hB μ) := by
  apply AddMonoidHomClass.isometry_of_norm
  intro x
  change ‖includeCoefficientHaar α hB μ x‖ = ‖(show L from x)‖
  rw [HaarCrossedProduct.norm_eq (includeCoefficientHaar α hB μ x),
    HaarCrossedProduct.norm_eq (show L from x)]
  exact integral_congr_ae ((includeCoefficientHaar_ae α hB μ x).fun_comp norm)

omit [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] in
omit [SeparableSpace 𝕜] [ContinuousStar A] in
theorem includeCoefficientHaar_range_mono {C : NonUnitalStarSubalgebra 𝕜 A}
    (hC : ∀ g : G, MapsTo (α g) (C : Set A) (C : Set A)) [CompleteSpace C] (h : B ≤ C) :
    range (includeCoefficientHaar α hB μ) ⊆ range (includeCoefficientHaar α hC μ) := by
  let incl : B →ₙₐ[𝕜] C := (NonUnitalStarSubalgebra.inclusion h).toNonUnitalAlgHom
  have hcont : Continuous incl := continuous_subtype_val.subtype_mk _
  have hequiv (g : G) (b : B) :
      incl (restrictCoefficients α hB g b) = restrictCoefficients α hC g (incl b) :=
    Subtype.ext rfl
  rintro z ⟨x, rfl⟩
  let y : CoefficientHaar α hC μ :=
    HaarCrossedProduct.mapCoefficients (μ := μ) incl hcont hequiv x
  have hy := HaarCrossedProduct.coe_mapCoefficients (μ := μ) incl hcont hequiv x
  refine ⟨y, HaarCrossedProduct.ext ((includeCoefficientHaar_ae α hC μ y).trans ?_)⟩
  exact (hy.fun_comp Subtype.val).trans (includeCoefficientHaar_ae α hB μ x).symm

omit [CompleteSpace B] in
omit [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] in
theorem exists_separable_haar_stage {S : Set (HaarCrossedProduct α μ)} (hS : IsSeparable S) :
    ∃ (B : NonUnitalStarSubalgebra 𝕜 A) (hBc : IsClosed (B : Set A))
      (hBa : ∀ g : G, MapsTo (α g) (B : Set A) (B : Set A)), IsSeparable (B : Set A) ∧
      letI : CompleteSpace B := hBc.completeSpace_coe
      S ⊆ range (includeCoefficientHaar α hBa μ) := by
  obtain ⟨D,hDc,hSD⟩ := hS
  let : Countable D := hDc.to_subtype
  obtain ⟨B,hBc,hBs,hBa,hD⟩ := exists_separable_invariant_lift α
    (fun d : D => (d.val : G → A)) (fun d => d.val.integrable)
  let : CompleteSpace B := hBc.completeSpace_coe
  have hclosed : IsClosed (range (includeCoefficientHaar α hBa μ)) :=
    (isometry_includeCoefficientHaar α hBa μ).isClosedEmbedding.isClosed_range
  refine ⟨B,hBc,hBa,hBs,hSD.trans (closure_minimal ?_ hclosed)⟩
  intro d hd
  obtain ⟨f,hf,hdf⟩ := hD ⟨d,hd⟩
  let x : CoefficientHaar α hBa μ := HaarCrossedProduct.ofIntegrable (α := restrictCoefficients α hBa) f hf
  exact ⟨x,HaarCrossedProduct.ext ((includeCoefficientHaar_ae α hBa μ x).trans
    (((HaarCrossedProduct.coe_ofIntegrable (α := restrictCoefficients α hBa) f hf).fun_comp
      Subtype.val).trans hdf))⟩

end Bost.LocallyCompact
