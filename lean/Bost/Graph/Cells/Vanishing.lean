module

public import Bost.Graph.Cells.Blocks.Vanishing
public import Bost.Graph.PairVanishing
public import Bost.Graph.Cells.Matrix.Stable
public import Bost.Graph.Cells.Suspend.Step
public import Bost.Graph.Cells.Final

@[expose] public section

noncomputable section
attribute [local irreducible] HomotopyGroup.commGroup
open scoped Classical Matrix.Norms.Operator
open MeasureTheory MeasureTheory.Measure

namespace Bost.Graph

universe u w

open Cells Cells.Blocks

theorem blocksVanishing : BlocksVanishing.{u, w} := by
  intro G _ _ _ _ _ _ _ _ μ _ X _ hX A _ α _ hV ι _ _ n z T hT j
  have main := subsingleton_of_blocks α μ z T hX j
  have vanish : ∀ o, Subsingleton (Analytic.NonUnitalK ℂ (I := Block α μ z T o) j) := by
    intro o
    let r : Fib G z T o := ⟨o.out, Quotient.out_eq o⟩
    let v : Fib G z T o → EFin X := fun i => z i.val
    have hrel (i : Fib G z T o) : (matchSetOn (G := G) v T i r).Nonempty :=
      Quotient.exact (i.property.trans r.property.symm)
    choose s hs using hrel
    let S := T.image fun k : Fin n => top (v r) (k + 1)
    let H := labelStabilizer hX S
    have hH : (H : Set G) = matchSetOn v T r r := coe_labelStabilizer hX v T r
    have he := isometry_orbitHom α μ s v T r H hH hs
    have hb := Analytic.nonUnitalKComparisonMap_bijective (𝕜 := ℂ)
      (E := Matrix (Fib G z T o) (Fib G z T o) (Blocks.Sub α μ H))
      (R := ↥(allowedAlgebra α μ v T)) (orbitHom α μ s v T r H hH hs)
      he.isEmbedding (surjective_orbitHom α μ s v T r H hH hs) he.continuous j
    have hm := @Stab.matrixStable (Blocks.Sub α μ H) _ _ _ _ _ (Fib G z T o) _ _
    have hs₀ := hV S (hT.image _)
    have tr := Graph.transferSubsingleton hb
    exact @tr (@hm hs₀ j)
  exact @main vanish

theorem cellsVanishing : CellsVanishing.{u, w} :=
  cellsVanishing_of blocksVanishing suspendStep

end Bost.Graph
