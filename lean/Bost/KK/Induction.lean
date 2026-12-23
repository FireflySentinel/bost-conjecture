module

public import Bost.KK.Category
public import Bost.Lafforgue.Dirac.Induced
public import Mathlib.Analysis.CStarAlgebra.Unitization
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

@[expose] public section

noncomputable section

namespace Bost.Statement

universe u v

theorem isCStar_of_nonUnitalCStarAlgebra (A : Type*) [NonUnitalCStarAlgebra A] : IsCStar ℂ A := by
  intro a
  let : PartialOrder (Unitization ℂ A) := CStarAlgebra.spectralOrder _
  let : StarOrderedRing (Unitization ℂ A) := CStarAlgebra.spectralOrderedRing _
  exact CStarAlgebra.isUnit_of_le 1 (le_add_of_nonneg_right (star_mul_self_nonneg _))

namespace GAlgebra

variable {G : Type v} [Group G]

def ofCStar (A : Type u) [NonUnitalCStarAlgebra A] (α : IsometricAction ℂ G A) :
    GAlgebra.{u} ℂ G where
  carrier := A
  action := α

theorem ofCStar_admissible (A : Type u) [NonUnitalCStarAlgebra A] (α : IsometricAction ℂ G A)
    [α.PreservesStar] [TopologicalSpace.SeparableSpace A] : (ofCStar A α).Admissible :=
  ⟨inferInstanceAs α.PreservesStar, isCStar_of_nonUnitalCStarAlgebra A,
    inferInstanceAs (TopologicalSpace.SeparableSpace A)⟩

end GAlgebra

end Bost.Statement

namespace Bost.KK

open Statement Lafforgue.Dirac

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [T2Space G]

def Obj.ind (K : Subgroup G) [IsClosed (K : Set G)] (B : Obj.{max u v} ℂ K) : Obj.{max u v} ℂ G where
  alg := GAlgebra.ofCStar (Induced K B.alg.action) (inducedAction K B.alg.action)
  admissible := GAlgebra.ofCStar_admissible _ _
  continuous := inferInstanceAs (inducedAction K B.alg.action).StronglyContinuous

theorem Obj.ind_carrier (K : Subgroup G) [IsClosed (K : Set G)] (B : Obj.{max u v} ℂ K) :
    (B.ind K).alg.carrier = Induced K B.alg.action := rfl

theorem Obj.ind_action (K : Subgroup G) [IsClosed (K : Set G)] (B : Obj.{max u v} ℂ K) :
    (B.ind K).alg.action = inducedAction K B.alg.action := rfl

end Bost.KK
