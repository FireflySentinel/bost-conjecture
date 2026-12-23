module

public import Bost.KK.RealTensor.StableCorner
public import Bost.KK.RealTensor.Object
public import Bost.Criterion.Universal.FullCorner

@[expose] public noncomputable section

namespace Bost.KK.RealTensor

open Analytic Statement Criterion.Universal

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G]

attribute [local instance 1800] GAlgebra.normedSpace GAlgebra.starModule GAlgebra.scalarTower
  GAlgebra.smulCommClass

variable (A : Obj.{u} ℝ G) (K : Obj.{u} ℝ PUnit.{1}) (P : CoefficientProjection K.alg.carrier)

def cornerMultiplier : CornerMultiplier (object K A) where
  left := (productProjection P : (object K A).alg.carrier →L[ℝ] (object K A).alg.carrier)
  right := (productProjectionRight P : (object K A).alg.carrier →L[ℝ] (object K A).alg.carrier)
  left_idem := productProjection_idem P
  right_idem := productProjectionRight_idem P
  left_right := productProjection_left_right P
  left_mul := productProjection_mul P
  right_mul := productProjectionRight_mul P
  balanced := productProjection_balanced P
  star_left := productProjection_star_left P
  star_right := productProjection_star_right P
  left_norm_le := productProjection_norm_le P
  right_norm_le := productProjectionRight_norm_le P
  left_equivariant g := productProjection_map P (actionStarHom A g)
  right_equivariant g := productProjectionRight_map P (actionStarHom A g)

end Bost.KK.RealTensor
