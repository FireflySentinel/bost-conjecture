module

public import Bost.Criterion.Gamma.Assembly
public import Bost.MeyerNest.GammaElement
public import Bost.Criterion.Haar.CompactGreenJulg

@[expose] public noncomputable section

open CategoryTheory MeasureTheory MeasureTheory.Measure
open scoped ZeroAtInfty

namespace Bost.Simplicial

open KK KK.Orbit Analytic Statement LocallyCompact MeyerNest Criterion.Haar Criterion.Gamma
  Amenable.HigsonKasparov

universe u v

attribute [local instance] Top.group

variable (L : Type v) [Group L] [TopologicalSpace L] [IsTopologicalGroup L]
  [LocallyCompactSpace L] [T2Space L] [SecondCountableTopology L]

theorem gammaClass_unit (B : Obj.{max u v} ℂ L) :
    gammaClass.{max u v, v} (𝟙 (Obj.unit.{max u v} : Obj.{max u v} ℂ L))
      (𝟙 (Obj.unit.{max u v} : Obj.{max u v} ℂ L)) B = 𝟙 B := by
  unfold Criterion.Gamma.gammaClass
  rw [Category.comp_id, Criterion.Gamma.tensorDirac_unit.{max u v}]
  exact (Criterion.Gamma.rightUnit.{max u v} B).inv_hom_id

variable [CompactSpace L]

def pointProper : ProperSupportedObject.{max u v,v} L where
  obj := Obj.unit.{max u v}
  space := CompactPoint.{max u v}
  centerHom :=
    { toFun := fun f => ULift.up (f PUnit.unit)
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      map_mul' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      map_star' := fun _ => rfl }
  central _ _ := ULift.down_injective (mul_comm _ _)
  nondegenerate := by
    let one : C₀(CompactPoint.{max u v}, ℂ) :=
      ⟨ContinuousMap.const _ 1, by
        rw [Filter.cocompact_eq_bot]
        exact Filter.tendsto_bot⟩
    exact dense_univ.mono fun a _ => ⟨one, a, ULift.down_injective (one_mul _)⟩
  equivariant _ f f' h := by
    have he : f' = f := ZeroAtInftyContinuousMap.ext fun x => h x
    rw [he]
    rfl

def pointGamma : GammaElement.{u,v} L where
  proper := pointProper.{u,v} L
  eta := 𝟙 _
  dirac := 𝟙 _
  gammaClass_eq_id _ _ _ _ _ _ _ _ Z := gammaClass_unit.{u,v} L (spaceObj.{max u v, v} ℂ Z)
  res_eq_id K _ _ :=
    (congrArg (KK.res (𝕜 := ℂ) K).map
      (Category.comp_id (𝟙 (Obj.unit.{max u v} : Obj.{max u v} ℂ L)))).trans
      ((KK.res (𝕜 := ℂ) K).map_id _)

end Bost.Simplicial
