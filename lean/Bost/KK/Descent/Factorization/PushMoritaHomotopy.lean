module

public import Bost.KK.Descent.Factorization.PushMoritaEntries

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

local instance pushHomotopySourceCStar : Fact (IsCStar 𝕜 Y.alg.carrier) := ⟨Y.admissible.2.1⟩
local instance pushHomotopyTargetCStar : Fact (IsCStar 𝕜 Y'.alg.carrier) := ⟨Y'.admissible.2.1⟩

theorem pushMoritaUpper_equivariant (k : G) (a : Y.alg.carrier) :
    pushMoritaUpper c d g w s (Y.alg.action k a) = (pushMoritaTarget d).alg.action k (pushMoritaUpper c d g w s a) := by
  apply Subtype.ext; apply Subtype.ext; apply ContinuousLinearMap.ext
  intro z
  apply SumSpace.ext
  · change cornerGamma c d g w s (Y.alg.action k a) z.2 =
      d.E.act k (cornerGamma c d g w s a (Y'.alg.action k⁻¹ (show Y'.alg.carrier from z.2)))
    exact (cornerGamma_equivariant c d g w s k a z.2).symm
  · change (0 : Y'.alg.carrier) = Y'.alg.action k 0
    exact (map_zero (Y'.alg.action k)).symm

theorem pushMoritaEntry_equivariant (i j : Fin 2) (k : G) (a : Y.alg.carrier) :
    pushMoritaEntry c d g w s i j (Y.alg.action k a) =
      (pushMoritaTarget d).alg.action k (pushMoritaEntry c d g w s i j a) := by
  fin_cases i <;> fin_cases j
  · exact (pushMoritaAlpha c d g w s).equivariant k a
  · exact pushMoritaUpper_equivariant c d g w s k a
  · change star (pushMoritaUpper c d g w s (star (Y.alg.action k a))) =
      (pushMoritaTarget d).alg.action k (star (pushMoritaUpper c d g w s (star a)))
    have h₁ : star (Y.alg.action k a)=Y.alg.action k (star a) :=
      (IsometricAction.PreservesStar.map_star (α:=Y.alg.action) k a).symm
    rw [h₁,pushMoritaUpper_equivariant]
    exact (IsometricAction.PreservesStar.map_star (α:=(pushMoritaTarget d).alg.action) k _).symm
  · exact (pushMoritaBeta d g).equivariant k a

def pushMoritaHomotopy (t : I) : EquivHom Y (pushMoritaTarget d) where
  toHom := (pushMoritaSystem c d g w s).hom t
  equivariant k a := by
    change (pushMoritaSystem c d g w s).hom t (Y.alg.action k a) =
      (pushMoritaTarget d).alg.action k ((pushMoritaSystem c d g w s).hom t a)
    rw [MatrixCornerSystem.hom_apply,MatrixCornerSystem.hom_apply]
    calc
      _ = ∑ i : Fin 2, ∑ j : Fin 2, (pushMoritaTarget d).alg.action k
          (pushMoritaEntry c d g w s i j ((MatrixCornerSystem.weight (𝕜:=𝕜) t i*MatrixCornerSystem.weight t j) • a)) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        change pushMoritaEntry c d g w s i j ((MatrixCornerSystem.weight (𝕜:=𝕜) t i*MatrixCornerSystem.weight t j) • Y.alg.action k a) = _
        rw [← Y.alg.action.map_smul k,pushMoritaEntry_equivariant]
      _ = _ := by
        simp only [map_sum]
        rfl

theorem pushMoritaHomotopy_zero : pushMoritaHomotopy c d g w s 0 = pushMoritaAlpha c d g w s := by
  apply EquivHom.ext
  intro a
  exact (pushMoritaSystem c d g w s).hom_zero a

theorem pushMoritaHomotopy_one : pushMoritaHomotopy c d g w s 1 = pushMoritaBeta d g := by
  apply EquivHom.ext
  intro a
  exact (pushMoritaSystem c d g w s).hom_one a

theorem pushMoritaHomotopy_continuous : Continuous (fun p : I × Y.alg.carrier => (pushMoritaHomotopy c d g w s p.1).toHom p.2) :=
  (pushMoritaSystem c d g w s).hom_continuous


end Bost.KK.Factorization
