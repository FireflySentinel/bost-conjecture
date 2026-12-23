module

public import Bost.KK.Zero
public import Bost.MeyerNest.Cone

@[expose] public section

noncomputable section
open CategoryTheory

namespace Bost.Criterion.Diagonal

open KK Statement

universe u v

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]

def pairAction (A : GAlgebra.{u} 𝕜 G) : IsometricAction 𝕜 G (A.carrier × A.carrier) where
  toMonoidHom :=
    { toFun := fun g => RingEquiv.prodCongr (A.action g) (A.action g)
      map_one' := RingEquiv.ext fun a =>
        Prod.ext (A.action.one_apply a.1) (A.action.one_apply a.2)
      map_mul' := fun g h => RingEquiv.ext fun a =>
        Prod.ext (A.action.mul_apply g h a.1) (A.action.mul_apply g h a.2) }
  smul_toMonoidHom g t a := Prod.ext (A.action.map_smul g t a.1) (A.action.map_smul g t a.2)
  norm_toMonoidHom g a := by
    change ‖(A.action g a.1, A.action g a.2)‖ = ‖a‖
    rw [Prod.norm_def, Prod.norm_def, A.action.norm_apply, A.action.norm_apply]

def pairAlg (A : GAlgebra.{u} 𝕜 G) : GAlgebra.{u} 𝕜 G where
  carrier := A.carrier × A.carrier
  action := pairAction A

variable (X : StarObj.{u} 𝕜 G)

def pair (X : StarObj.{u} 𝕜 G) : StarObj.{u} 𝕜 G :=
  let Y : Obj.{u} 𝕜 G := X
  let A := Y.alg
  ({ alg := pairAlg A
     admissible := by
       refine ⟨?_, MeyerNest.Cone.isCStar_prod Y.admissible.2.1 Y.admissible.2.1,
         inferInstanceAs (TopologicalSpace.SeparableSpace (Y.alg.carrier × Y.alg.carrier))⟩
       constructor
       intro g a
       exact Prod.ext (IsometricAction.PreservesStar.map_star (α := Y.alg.action) g a.1)
         (IsometricAction.PreservesStar.map_star (α := Y.alg.action) g a.2)
     continuous := by
       constructor
       intro a
       exact Continuous.prodMk
         (IsometricAction.StronglyContinuous.continuous_orbit (α := Y.alg.action) a.1)
         (IsometricAction.StronglyContinuous.continuous_orbit (α := Y.alg.action) a.2) } :
    Obj.{u} 𝕜 G)

def left : X ⟶ pair X :=
  EquivHom.mk (X := X) (Y := pair X)
    { toFun := fun a => (a, 0)
      map_zero' := rfl
      map_add' := fun _ _ => Prod.ext rfl (zero_add _).symm
      map_mul' := fun _ _ => Prod.ext rfl (zero_mul _).symm
      map_smul' := fun _ _ => Prod.ext rfl (smul_zero _).symm
      map_star' := fun _ => Prod.ext rfl (star_zero _).symm }
    (fun g _ => Prod.ext rfl (map_zero ((X : Obj.{u} 𝕜 G).alg.action g)).symm)

def right : X ⟶ pair X :=
  EquivHom.mk (X := X) (Y := pair X)
    { toFun := fun a => (0, a)
      map_zero' := rfl
      map_add' := fun _ _ => Prod.ext (zero_add _).symm rfl
      map_mul' := fun _ _ => Prod.ext (zero_mul _).symm rfl
      map_smul' := fun _ _ => Prod.ext (smul_zero _).symm rfl
      map_star' := fun _ => Prod.ext (star_zero _).symm rfl }
    (fun g _ => Prod.ext (map_zero ((X : Obj.{u} 𝕜 G).alg.action g)).symm rfl)

def diag : X ⟶ pair X :=
  EquivHom.mk (X := X) (Y := pair X)
    { toFun := fun a => (a, a)
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      map_mul' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      map_star' := fun _ => rfl }
    (fun _ _ => rfl)

def fst : pair X ⟶ X :=
  EquivHom.mk (X := pair X) (Y := X)
    { toFun := fun a => a.1
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      map_mul' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      map_star' := fun _ => rfl }
    (fun _ _ => rfl)

def snd : pair X ⟶ X :=
  EquivHom.mk (X := pair X) (Y := X)
    { toFun := fun a => a.2
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      map_mul' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      map_star' := fun _ => rfl }
    (fun _ _ => rfl)

end Bost.Criterion.Diagonal
