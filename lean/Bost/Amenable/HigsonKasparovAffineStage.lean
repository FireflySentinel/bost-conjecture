module

public import Bost.Amenable.HigsonKasparovStageAction
public import Mathlib.Geometry.Euclidean.Projection

@[expose] public noncomputable section

open Set
open scoped InnerProductSpace

namespace Bost.Amenable.HigsonKasparov

variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]

abbrev FiniteAffineStage :=
  {P : AffineSubspace ℝ H // Nonempty P ∧ FiniteDimensional ℝ P.direction}

instance (P : FiniteAffineStage H) : Nonempty P.val := P.property.1
instance (P : FiniteAffineStage H) : FiniteDimensional ℝ P.val.direction := P.property.2

instance : Nonempty (FiniteAffineStage H) :=
  ⟨⟨({0} : AffineSubspace ℝ H),⟨⟨⟨0,by simp⟩⟩,inferInstance⟩⟩⟩

instance : IsDirectedOrder (FiniteAffineStage H) where
  directed P Q := by
    have hP : P.val ≤ P.val ⊔ Q.val := le_sup_left
    have hQ : Q.val ≤ P.val ⊔ Q.val := le_sup_right
    let R : FiniteAffineStage H := ⟨P.val ⊔ Q.val,⟨
      ⟨⟨(Classical.arbitrary P.val : H),hP (Classical.arbitrary P.val).property⟩⟩,
      inferInstance⟩⟩
    exact ⟨R,hP,hQ⟩

def finiteAffineDim (P : FiniteAffineStage H) := Module.finrank ℝ P.val.direction

def finiteAffineOrigin (P : FiniteAffineStage H) : P.val := Classical.arbitrary P.val

def finiteAffineLinearChart (P : FiniteAffineStage H) : RealVec (finiteAffineDim H P) ≃ₗᵢ[ℝ] P.val.direction :=
  (stdOrthonormalBasis ℝ P.val.direction).repr.symm

def finiteAffineChart (P : FiniteAffineStage H) : RealVec (finiteAffineDim H P) ≃ᵃⁱ[ℝ] P.val :=
  (finiteAffineLinearChart H P).toAffineIsometryEquiv.trans
    (AffineIsometryEquiv.vaddConst ℝ (finiteAffineOrigin H P))

theorem finiteAffineChart_apply (P : FiniteAffineStage H) (x : RealVec (finiteAffineDim H P)) :
    (finiteAffineChart H P x : H) =
      (finiteAffineLinearChart H P x : H) + (finiteAffineOrigin H P : H) := rfl

def finiteAffineComplement (P Q : FiniteAffineStage H) : Submodule ℝ H :=
  Q.val.direction ⊓ P.val.directionᗮ

instance (P Q : FiniteAffineStage H) : FiniteDimensional ℝ (finiteAffineComplement H P Q) :=
  Submodule.finiteDimensional_of_le (inf_le_left : finiteAffineComplement H P Q ≤ Q.val.direction)

def finiteAffineComplementDim (P Q : FiniteAffineStage H) :=
  Module.finrank ℝ (finiteAffineComplement H P Q)

def finiteAffineComplementChart (P Q : FiniteAffineStage H) :
    RealVec (finiteAffineComplementDim H P Q) ≃ₗᵢ[ℝ] finiteAffineComplement H P Q :=
  (stdOrthonormalBasis ℝ (finiteAffineComplement H P Q)).repr.symm

theorem finiteAffineComplement_orthogonality (P Q : FiniteAffineStage H) (x : P.val.direction)
    (y : finiteAffineComplement H P Q) : ⟪(x : H),(y : H)⟫_ℝ = 0 :=
  (Submodule.mem_orthogonal _ _).mp y.property.2 x x.property

variable {H} {G : Type*} [Group G] (A : AffineData H G)

def affineIsometry (g : G) : H ≃ᵃⁱ[ℝ] H :=
  (A.linear g).toAffineIsometryEquiv.trans (AffineIsometryEquiv.vaddConst ℝ (A.cocycle g))

theorem affineIsometry_apply (g : G) (x : H) : affineIsometry A g x = A.linear g x + A.cocycle g := rfl

theorem affineIsometry_one : affineIsometry A 1 = AffineIsometryEquiv.refl ℝ H := by
  ext x
  rw [affineIsometry_apply,map_one,cocycle_one,add_zero]
  rfl

theorem affineIsometry_mul (g h : G) : affineIsometry A (g*h) = (affineIsometry A h).trans (affineIsometry A g) := by
  apply AffineIsometryEquiv.ext
  intro x
  change affineIsometry A (g*h) x = affineIsometry A g (affineIsometry A h x)
  simp only [affineIsometry_apply,A.cocycle_mul,map_mul,LinearIsometryEquiv.coe_mul,Function.comp_apply,
    map_add,add_assoc]

def finiteAffineMove (g : G) (P : FiniteAffineStage H) : FiniteAffineStage H :=
  ⟨P.val.map (affineIsometry A g).toAffineEquiv.toAffineMap,⟨
    ⟨⟨affineIsometry A g (Classical.arbitrary P.val),
      AffineSubspace.mem_map_of_mem (affineIsometry A g).toAffineEquiv.toAffineMap
        (Classical.arbitrary P.val).property⟩⟩,inferInstance⟩⟩

@[instance_reducible]
def finiteAffineMulAction : MulAction G (FiniteAffineStage H) where
  smul := finiteAffineMove A
  one_smul P := by
    apply Subtype.ext
    change P.val.map (affineIsometry A 1).toAffineEquiv.toAffineMap = P.val
    rw [affineIsometry_one]
    exact AffineSubspace.map_id _
  mul_smul g h P := by
    apply Subtype.ext
    change P.val.map (affineIsometry A (g*h)).toAffineEquiv.toAffineMap =
      (P.val.map (affineIsometry A h).toAffineEquiv.toAffineMap).map (affineIsometry A g).toAffineEquiv.toAffineMap
    rw [AffineSubspace.map_map,affineIsometry_mul]
    rfl

theorem finiteAffineMove_mono (g : G) : Monotone (finiteAffineMove A g) :=
  fun _ _ h => AffineSubspace.map_mono (affineIsometry A g).toAffineEquiv.toAffineMap h

end Bost.Amenable.HigsonKasparov
