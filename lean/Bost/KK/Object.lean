module

public import Definitions.Statement.Algebra
public import Mathlib.Analysis.CStarAlgebra.Classes

@[expose] public section

open TopologicalSpace

namespace Bost.Statement.GAlgebra

universe u v

variable {G : Type v} [Group G]

instance toNonUnitalCStarAlgebra (B : GAlgebra.{u} ℂ G) : NonUnitalCStarAlgebra B.carrier where

end Bost.Statement.GAlgebra

namespace Bost.KK

open Analytic Statement

universe u v

variable (𝕜 : Type) [RCLike 𝕜] (G : Type v) [Group G] [TopologicalSpace G]

structure Obj where
  alg : GAlgebra.{u} 𝕜 G
  admissible : alg.Admissible
  [continuous : alg.action.StronglyContinuous]

attribute [instance] Obj.continuous

namespace Obj

variable {𝕜 G}

instance (X : Obj.{u} 𝕜 G) : X.alg.action.PreservesStar := X.admissible.1

instance (X : Obj.{u} 𝕜 G) : SeparableSpace X.alg.carrier := X.admissible.2.2

abbrev Cycle (X Y : Obj.{u} 𝕜 G) := GAlgebra.Cycle.{u, v, u} X.alg Y.alg

abbrev Classes (X Y : Obj.{u} 𝕜 G) := GAlgebra.KK.{u, v, u} X.alg Y.alg

end Obj

variable {𝕜 G}

structure EquivHom (X Y : Obj.{u} 𝕜 G) where
  toHom : X.alg.carrier →⋆ₙₐ[𝕜] Y.alg.carrier
  equivariant (g : G) (a : X.alg.carrier) : toHom (X.alg.action g a) = Y.alg.action g (toHom a)

end Bost.KK
