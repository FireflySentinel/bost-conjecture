module

public import Bost.KK.RealTensor.StableCorner
public import Bost.KK.RealTensor.Object
public import Bost.Criterion.Universal.Morita

@[expose] public noncomputable section

namespace Bost.KK.RealTensor

open Analytic Statement Criterion.Universal

universe u

attribute [local instance 1800] GAlgebra.normedSpace GAlgebra.starModule GAlgebra.scalarTower
  GAlgebra.smulCommClass

variable {X : Obj.{u} ℝ PUnit.{1}} (D : CornerData X)

abbrev CornerCompact : Obj.{u} ℝ PUnit.{1} := compactObj D.E

def cornerLeft : (CornerCompact D).alg.carrier →ₗ[ℝ] (CornerCompact D).alg.carrier where
  toFun k := ⟨CornerData.cornerProjection D * (show compact D.E from k).val,
    D.E.hilbert.adjointable_mul_mem_compact _ (show compact D.E from k).property⟩
  map_add' k l := Subtype.ext (mul_add (CornerData.cornerProjection D)
    (show compact D.E from k).val (show compact D.E from l).val)
  map_smul' r k := Subtype.ext (mul_smul_comm r (CornerData.cornerProjection D)
    (show compact D.E from k).val)

theorem cornerLeft_val (k : (CornerCompact D).alg.carrier) :
    (show compact D.E from cornerLeft D k).val =
      CornerData.cornerProjection D * (show compact D.E from k).val := rfl

theorem cornerCompact_ext {k l : (CornerCompact D).alg.carrier}
    (h : (show compact D.E from k).val = (show compact D.E from l).val) : k = l :=
  Subtype.ext h

theorem cornerCompact_mul (k l : (CornerCompact D).alg.carrier) :
    (show compact D.E from k * l).val =
      (show compact D.E from k).val * (show compact D.E from l).val := rfl

theorem cornerCompact_star (k : (CornerCompact D).alg.carrier) :
    (show compact D.E from star k).val = star (show compact D.E from k).val := rfl

theorem cornerCompact_add (k l : (CornerCompact D).alg.carrier) :
    (show compact D.E from k + l).val =
      (show compact D.E from k).val + (show compact D.E from l).val := rfl

theorem cornerCompact_sub (k l : (CornerCompact D).alg.carrier) :
    (show compact D.E from k - l).val =
      (show compact D.E from k).val - (show compact D.E from l).val := rfl

theorem projection_idem {R : Type*} [Semigroup R] (p : R) (hp : p * p = p) (k : R) :
    p * (p * k) = p * k := by rw [← mul_assoc, hp]

theorem projection_balanced {R : Type*} [Semigroup R] [StarMul R] (p : R) (hs : star p = p)
    (k l : R) : star (p * star k) * l = k * (p * l) := by
  rw [star_mul, star_star, hs, mul_assoc]

theorem projection_comm {R : Type*} [Semigroup R] [StarMul R] (p : R) (hs : star p = p) (k : R) :
    p * star (p * star k) = star (p * star (p * k)) := by
  simp only [star_mul, star_star, hs, mul_assoc]

theorem projection_identity {R : Type*} [Ring R] [StarRing R] (p : R) (hs : star p = p)
    (hp : p * p = p) (j k : R) :
    star (p * j) * (p * k) + star (j - p * j) * (k - p * k) = star j * k := by
  have h (x : R) : p * (p * x) = p * x := by rw [← mul_assoc, hp]
  rw [star_sub, star_mul, hs, sub_mul, mul_sub, mul_sub, mul_assoc, mul_assoc, h]
  abel

def cornerCoefficientProjection : CoefficientProjection (CornerCompact D).alg.carrier where
  op := cornerLeft D
  idem k := cornerCompact_ext D (projection_idem (CornerData.cornerProjection D)
    (CornerData.cornerProjection_square D) (show compact D.E from k).val)
  mul k l := cornerCompact_ext D (mul_assoc (CornerData.cornerProjection D)
    (show compact D.E from k).val (show compact D.E from l).val).symm
  balanced k l := cornerCompact_ext D (projection_balanced (CornerData.cornerProjection D)
    (CornerData.cornerProjection_star D) (show compact D.E from k).val
    (show compact D.E from l).val)
  comm k := cornerCompact_ext D (projection_comm (CornerData.cornerProjection D)
    (CornerData.cornerProjection_star D) (show compact D.E from k).val)
  identity j k := cornerCompact_ext D (projection_identity (CornerData.cornerProjection D)
    (CornerData.cornerProjection_star D) (CornerData.cornerProjection_square D)
    (show compact D.E from j).val (show compact D.E from k).val)

theorem cornerLeft_corner (b : X.alg.carrier) : cornerLeft D (D.corner.toHom b) = D.corner.toHom b :=
  cornerCompact_ext D (Subtype.ext (ContinuousLinearMap.ext fun x => by
    change D.create (D.annihilate (D.create (b * D.annihilate x))) = D.create (b * D.annihilate x)
    rw [D.annihilate_create]))

end Bost.KK.RealTensor
