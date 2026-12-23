module

public import Bost.KK.Descent.Factorization.CycleGraphLift
public import Bost.KK.Descent.Factorization.CycleAlgebraFull

@[expose] public noncomputable section

open ContinuousLinearMap TopologicalSpace CategoryTheory

namespace Bost.KK.Factorization

open Analytic Statement RealCStar Criterion.Universal

universe u v

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  {X X' Y Y' : Obj.{u} 𝕜 G}
  (c : X.Cycle Y) (d : X'.Cycle Y') (f : EquivHom X X')

local notation "D" => c.E.hilbert.adjointable
local notation "D'" => d.E.hilbert.adjointable
local notation "K" => compact (Matrix2.E X)

set_option backward.isDefEq.respectTransparency false

local instance cycleGraphMapCStar : Fact (IsCStar 𝕜 Y.alg.carrier) := ⟨Y.admissible.2.1⟩
local instance cycleGraphMapTargetCStar : Fact (IsCStar 𝕜 Y'.alg.carrier) := ⟨Y'.admissible.2.1⟩
local instance cycleGraphMapRealAlgebra : NormedAlgebra ℝ ↥D := NormedAlgebra.restrictScalars ℝ 𝕜 _
local instance cycleGraphMapTargetRealAlgebra : NormedAlgebra ℝ ↥D' := NormedAlgebra.restrictScalars ℝ 𝕜 _

namespace CycleGraphMapData

variable {c d f} (H : CycleGraphMapData c d f)

variable (hc : Uniqueness.IsSA c) (hd : Uniqueness.IsSA d)

local notation "A" => cycleAlgebra c hc
local notation "A'" => cycleAlgebra d hd

def graphFun (a : A) : A' :=
  ⟨((matrix2Map f).toHom a.val.1,H.amp a.val.2),by
    apply (cycleAlgebra_mem d hd _).mpr
    have ht := (cycleAlgebra_mem c hc a.val).mp a.property
    have h := H.compact (a.val.2-liftMatrix c a.val.1) ht
    have he : H.amp (a.val.2-liftMatrix c a.val.1) = H.amp a.val.2 - liftMatrix d ((matrix2Map f).toHom a.val.1) :=
      (map_sub H.amp _ _).trans (congrArg (fun z : D' => H.amp a.val.2-z) (H.amp_liftMatrix a.val.1))
    exact (congrArg (fun z : D' => z.val) he) ▸ h⟩

def graphMap : EquivHom (cycleObject c hc) (cycleObject d hd) where
  toHom :=
    { toFun := H.graphFun hc hd
      map_zero' := Subtype.ext (Prod.ext (map_zero (matrix2Map f).toHom) (map_zero H.amp))
      map_add' a b := Subtype.ext (Prod.ext (map_add (matrix2Map f).toHom a.val.1 b.val.1) (map_add H.amp a.val.2 b.val.2))
      map_smul' r a := Subtype.ext (Prod.ext (map_smul (matrix2Map f).toHom r a.val.1) (map_smul H.amp r a.val.2))
      map_mul' a b := Subtype.ext (Prod.ext (map_mul (matrix2Map f).toHom a.val.1 b.val.1) (map_mul H.amp a.val.2 b.val.2))
      map_star' a := Subtype.ext (Prod.ext (map_star (matrix2Map f).toHom a.val.1) (map_star H.amp a.val.2)) }
  equivariant g a := Subtype.ext (Prod.ext ((matrix2Map f).equivariant g a.val.1) (H.equivariant g a.val.2))

theorem graphMap_left (a : A) :
    (H.graphMap hc hd).toHom (cycleLeft c hc a) = cycleLeft d hd ((H.graphMap hc hd).toHom a) := by
  apply Subtype.ext
  exact Prod.ext (matrix2Map_left f a.val.1) (H.left a.val.2)

theorem graphMap_right (a : A) :
    (H.graphMap hc hd).toHom (cycleRight c hc a) = cycleRight d hd ((H.graphMap hc hd).toHom a) := by
  apply Subtype.ext
  exact Prod.ext (matrix2Map_right f a.val.1) (H.right a.val.2)

theorem graphMap_lift (T : K) :
    (H.graphMap hc hd).toHom (graphLift c hc T) = graphLift d hd ((matrix2Map f).toHom T) := by
  apply Subtype.ext
  exact Prod.ext rfl (H.amp_liftMatrix T)

theorem graphMap_diag (i : Fin 2) (a : X.alg.carrier) :
    (H.graphMap hc hd).toHom ((cycleDiag c hc i).toHom a) = (cycleDiag d hd i).toHom (f.toHom a) := by
  change (H.graphMap hc hd).toHom (graphLift c hc (matrixUnit i i a)) = graphLift d hd (matrixUnit i i (f.toHom a))
  exact (H.graphMap_lift hc hd (matrixUnit i i a)).trans
    (congrArg (fun z => graphLift d hd z) (matrix2Map_unit f i i a))

end CycleGraphMapData

end Bost.KK.Factorization
