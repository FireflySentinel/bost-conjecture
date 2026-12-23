module

public import Bost.KK.Descent.Factorization.PushMoritaHomotopy
public import Bost.Criterion.Universal.Properties

@[expose] public noncomputable section

open ContinuousLinearMap CategoryTheory TopologicalSpace
open scoped unitInterval

namespace Bost.KK.Factorization

open Analytic Statement RealCStar Criterion Criterion.Universal KK.Group Associativity

universe u v z z'

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  {X Y Y' : Obj.{u} 𝕜 G} (c : X.Cycle Y) (d : X.Cycle Y') (g : EquivHom Y Y')
  (w : KasparovCycle.PushWitness c.toKasparovCycle g.toHom d.toKasparovCycle) (s : EvenStandard c)

local notation "M" => d.E.hilbert
local notation "N" => (selfHilbertModule (𝕜:=𝕜) (B:=Y'.alg.carrier))

set_option backward.isDefEq.respectTransparency false


variable {D : Type z'} [Category.{z} D] {F : StarObj.{u} 𝕜 G ⥤ D} (hH : HomotopyInvariant F)

include hH in
theorem pushMoritaCorner_map_eq :
    F.map (X:=Y) (Y:=pushMoritaTarget d) (pushMoritaAlpha c d g w s) =
      F.map (X:=Y) (Y:=pushMoritaTarget d) (pushMoritaBeta d g) := by
  have h := hH (X:=Y) (Y:=pushMoritaTarget d) (fun t => (pushMoritaHomotopy c d g w s t).toHom)
    (pushMoritaHomotopy_continuous c d g w s) (fun t => (pushMoritaHomotopy c d g w s t).equivariant)
  change F.map (pushMoritaHomotopy c d g w s 0) = F.map (pushMoritaHomotopy c d g w s 1) at h
  rw [pushMoritaHomotopy_zero,pushMoritaHomotopy_one] at h
  exact h

end Bost.KK.Factorization
