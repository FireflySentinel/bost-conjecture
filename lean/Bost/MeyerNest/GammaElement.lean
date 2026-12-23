module

public import Bost.KK.ProperSupportedObject
public import Bost.Criterion.Gamma.Element
public import Bost.Criterion.Haar.Objects

@[expose] public noncomputable section

open CategoryTheory

namespace Bost.MeyerNest

open Bost.KK Bost.Amenable.HigsonKasparov Bost.Criterion.Haar Bost.Criterion.Gamma Bost.Statement

universe u v

variable (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

structure GammaElement where
  proper : ProperSupportedObject.{max u v,v} G
  eta : (Obj.unit : Obj.{max u v} ℂ G) ⟶ proper.obj
  dirac : proper.obj ⟶ Obj.unit
  gammaClass_eq_id (X : Type (max u v)) [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    [SecondCountableTopology X] [MulAction G X] [ContinuousSMul G X] [ProperSMul G X]
    (Z : CocompactSubspace G X) :
    gammaClass eta dirac (spaceObj ℂ Z) = 𝟙 (spaceObj ℂ Z)
  res_eq_id (L : Subgroup G) [LocallyCompactSpace L] (hL : IsCompact (L : Set G)) :
    (KK.res (𝕜 := ℂ) L).map (eta ≫ dirac) = 𝟙 ((KK.res (𝕜 := ℂ) L).obj Obj.unit)

end Bost.MeyerNest
