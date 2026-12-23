module

public import Bost.LocallyCompact.EquivariantLinking

@[expose] public section

noncomputable section
open ContinuousLinearMap

namespace Bost.Analytic.EquivariantHilbertModule

variable {G B : Type*} [Group G] [TopologicalSpace G]
    [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    {β : IsometricAction ℂ G B} [β.PreservesStar] (E : EquivariantHilbertModule β)

local notation "D" => E.linkingModule
local notation "Q" => (HilbertModule.nonUnitalStandard (B := B))
local notation "q₀" => E.linkingSecondProjection
local notation "K" => E.linkingModule.CompactEndomorphismAlgebra


omit [TopologicalSpace G] in
theorem linkingCoefficient_leftProjection (b : B) :
    (q₀) * (show (D).hilbert.adjointable from E.hilbert.linkingCoefficient b) = E.hilbert.linkingCoefficient b := by
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro z
  let C := E.hilbert.directSumCoordinates Q
  apply C.injective
  exact Prod.ext (sub_self (0 : E.hilbert.V)) (sub_zero (b*(C z).2))

omit [TopologicalSpace G] in
theorem linkingCoefficient_rightProjection (b : B) :
    (show (D).hilbert.adjointable from E.hilbert.linkingCoefficient b) * (q₀) = E.hilbert.linkingCoefficient b := by
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro z
  let C := E.hilbert.directSumCoordinates Q
  apply C.injective
  exact Prod.ext rfl (congrArg (b*·) (sub_zero (C z).2))

omit [TopologicalSpace G] in
private theorem linkingCoefficientCompression_rankOne (x y : (D).hilbert.V) :
    (q₀) * (D).hilbert.adjointableRankOne x y * (q₀) =
      E.hilbert.linkingCoefficient (((E.hilbert.directSumCoordinates Q) x).2 *
        star ((E.hilbert.directSumCoordinates Q) y).2) := by
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro z
  let C := E.hilbert.directSumCoordinates Q
  have hproj (v : (D).hilbert.V) : C ((q₀).val v) = (0,(C v).2) :=
    Prod.ext (sub_self (C v).1) (sub_zero (C v).2)
  apply C.injective
  change C ((q₀).val (((D).hilbert.adjointableRankOne x y).val ((q₀).val z))) =
    (0, ((C x).2 * star (C y).2) * (C z).2)
  rw [hproj]
  refine Prod.ext rfl ?_
  change (C x).2 * (E.hilbert.inner (C y).1 (C ((q₀).val z)).1 + star (C y).2 * (C ((q₀).val z)).2) = _
  rw [hproj z,E.hilbert.inner_zero_right,zero_add,mul_assoc]

def linkingCoefficientIsometry : B →ₗᵢ[ℂ] (D).hilbert.adjointable where
  toLinearMap :=
    { toFun := E.hilbert.linkingCoefficient
      map_add' := E.hilbert.linkingCoefficientHom.toNonUnitalAlgHom.map_add'
      map_smul' := E.hilbert.linkingCoefficientHom.toNonUnitalAlgHom.map_smul' }
  norm_map' := E.hilbert.norm_linkingCoefficient

local instance cornerNormedAddCommGroup : NormedAddCommGroup (D).hilbert.adjointable :=
  (D).hilbert.adjointableNormedAddCommGroup

local instance cornerNormedSpace : NormedSpace ℂ (D).hilbert.adjointable :=
  (D).hilbert.adjointableNormedSpace

local instance cornerNormedRing : NormedRing (D).hilbert.adjointable :=
  (D).hilbert.adjointableNormedRing

local instance cornerNormedAlgebra : NormedAlgebra ℂ (D).hilbert.adjointable :=
  (D).hilbert.adjointableNormedAlgebra

def normedAlgebraCompression {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] (q : R) : R →L[ℂ] R :=
  ContinuousLinearMap.mulLeftRight ℂ R q q

private theorem normedAlgebraCompression_apply {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] (q T : R) :
    normedAlgebraCompression q T = q * T * q :=
  ContinuousLinearMap.mulLeftRight_apply ℂ R q q T

def linkingCoefficientCompression : (D).hilbert.adjointable →L[ℂ] (D).hilbert.adjointable :=
  @normedAlgebraCompression ((D).hilbert.adjointable) (cornerNormedRing E) (cornerNormedAlgebra E) (q₀)

private theorem linkingCoefficientCompression_apply (T : (D).hilbert.adjointable) :
    E.linkingCoefficientCompression T = (q₀) * T * (q₀) :=
  @normedAlgebraCompression_apply ((D).hilbert.adjointable) (cornerNormedRing E) (cornerNormedAlgebra E) (q₀) T

theorem linkingCoefficientCompression_mem (T : K) :
    E.linkingCoefficientCompression ((D).compactEndomorphism T) ∈ E.linkingCoefficientIsometry.toLinearMap.range := by
  let I₀ := E.linkingCoefficientIsometry
  let F := E.linkingCoefficientCompression
  have hclosed : IsClosed (I₀.toLinearMap.range : Set (D).hilbert.adjointable) :=
    I₀.isometry.isClosedEmbedding.isClosed_range
  have hs : Submodule.span ℂ (Set.range fun u : (D).hilbert.V × (D).hilbert.V => (D).hilbert.adjointableRankOne u.1 u.2) ≤
      I₀.toLinearMap.range.comap F.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨x,y⟩,rfl⟩
    refine ⟨((E.hilbert.directSumCoordinates Q) x).2 * star ((E.hilbert.directSumCoordinates Q) y).2, ?_⟩
    change E.hilbert.linkingCoefficient _ = E.linkingCoefficientCompression ((D).hilbert.adjointableRankOne x y)
    rw [linkingCoefficientCompression_apply]
    exact (E.linkingCoefficientCompression_rankOne x y).symm
  exact closure_minimal hs (hclosed.preimage F.continuous)
    (((D).hilbert.mem_closure_adjointableRankOne ((D).compactEndomorphism T)).mpr ((D).compactEndomorphism_mem T))

def linkingCompactToAdjointable : K →L[ℂ] (D).hilbert.adjointable :=
  ({ toFun := (D).compactEndomorphism
     map_add' := fun _ _ => rfl
     map_smul' := fun _ _ => rfl } : K →ₗ[ℂ] (D).hilbert.adjointable).mkContinuous 1
       (fun T => by change ‖T‖ ≤ 1*‖T‖; rw [one_mul])

def linkingCompressionCoefficient : K →L[ℂ] B :=
  E.linkingCoefficientIsometry.equivRange.symm.toLinearIsometry.toContinuousLinearMap.comp
    (((E.linkingCoefficientCompression).comp E.linkingCompactToAdjointable).codRestrict
      E.linkingCoefficientIsometry.toLinearMap.range E.linkingCoefficientCompression_mem)

theorem linkingCompressionCoefficient_spec (T : K) :
    (show (D).hilbert.adjointable from E.hilbert.linkingCoefficient (E.linkingCompressionCoefficient T)) =
      (q₀) * (D).compactEndomorphism T * (q₀) := by
  let I₀ := E.linkingCoefficientIsometry.equivRange
  let z : E.linkingCoefficientIsometry.toLinearMap.range :=
    ⟨E.linkingCoefficientCompression ((D).compactEndomorphism T), E.linkingCoefficientCompression_mem T⟩
  calc
    _ = (I₀ (I₀.symm z)).val := rfl
    _ = z.val := congrArg Subtype.val (I₀.apply_symm_apply z)
    _ = _ := linkingCoefficientCompression_apply E ((D).compactEndomorphism T)

end Bost.Analytic.EquivariantHilbertModule
