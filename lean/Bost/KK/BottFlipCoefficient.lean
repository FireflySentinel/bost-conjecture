module

public import Bost.KK.BottFlipGeometry
public import Bost.KK.Suspension
public import Bost.KK.HomomorphismHomotopy

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace
open scoped ZeroAtInfty unitInterval

namespace Bost.KK.BottCube

open Statement Analytic Suspension

universe u v


variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

def flipNested (a : C₀(openCube 8,C₀(openCube 8,V))) (t : I) :
    C₀(openCube 8,C₀(openCube 8,V)) :=
  curryC0 (flipPath (uncurryC0 a) t)

theorem continuous_flipNested (a : C₀(openCube 8,C₀(openCube 8,V))) :
    Continuous (flipNested a) :=
  (curryEquiv (𝕜 := ℝ) (X := openCube 8) (Y := openCube 8) (V := V)).continuous.comp (flipPath (uncurryC0 a)).continuous

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  (X : Obj.{u} 𝕜 G)

local instance flipRealSpace : NormedSpace ℝ X.alg.carrier := NormedSpace.restrictScalars ℝ 𝕜 _

local notation "D" => Obj.suspN 8 (X.suspN 8)
local notation "B" => C₀(openCube 8,C₀(openCube 8,X.alg.carrier))

def flipPathHom : EquivHom D (D).path where
  toHom :=
    { toFun := fun a => ⟨flipNested (show B from a),continuous_flipNested _⟩
      map_zero' := ContinuousMap.ext fun _ => ZeroAtInftyContinuousMap.ext fun _ =>
        ZeroAtInftyContinuousMap.ext fun _ => rfl
      map_add' _ _ := ContinuousMap.ext fun _ => ZeroAtInftyContinuousMap.ext fun _ =>
        ZeroAtInftyContinuousMap.ext fun _ => rfl
      map_mul' _ _ := ContinuousMap.ext fun _ => ZeroAtInftyContinuousMap.ext fun _ =>
        ZeroAtInftyContinuousMap.ext fun _ => rfl
      map_smul' _ _ := ContinuousMap.ext fun _ => ZeroAtInftyContinuousMap.ext fun _ =>
        ZeroAtInftyContinuousMap.ext fun _ => rfl
      map_star' _ := ContinuousMap.ext fun _ => ZeroAtInftyContinuousMap.ext fun _ =>
        ZeroAtInftyContinuousMap.ext fun _ => rfl }
  equivariant _ _ := ContinuousMap.ext fun _ => ZeroAtInftyContinuousMap.ext fun _ =>
    ZeroAtInftyContinuousMap.ext fun _ => rfl

def flipHom : EquivHom D D := (flipPathHom X).comp ((D).ev 1)

theorem flipHom_apply (a : B) (x y : openCube 8) :
    (show B from (flipHom X).toHom a) x y = a y x := by
  change a (cubeFlip 1 (x,y)).1 (cubeFlip 1 (x,y)).2 = _
  rw [cubeFlip_one]
  rfl

variable [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

theorem ofHom_flipHom : ofHom (flipHom X) = 𝟙 D := by
  rw [← ofHom_id]
  symm
  apply ofHom_eq_of_homotopic (flipPathHom X)
  · intro a
    apply ZeroAtInftyContinuousMap.ext
    intro x
    apply ZeroAtInftyContinuousMap.ext
    intro y
    change (show B from a) (cubeFlip 0 (x,y)).1 (cubeFlip 0 (x,y)).2 = (show B from a) x y
    rw [cubeFlip_zero]
  · intro a
    rfl

end Bost.KK.BottCube
