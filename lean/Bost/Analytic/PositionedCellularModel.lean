module

public import Bost.Analytic.EfinVanishing
public import Bost.Analytic.NonUnitalAssembly
public import Bost.CrossedProduct.Subgroup

@[expose] public section

noncomputable section
open scoped Classical DirectSum Topology.Homotopy

namespace Bost.Analytic

universe u v
variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜] [NeZero (BottData.d 𝕜)]
    {G A : Type*} [Group G] [NonUnitalNormedRing A] [NormedSpace 𝕜 A]
    [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [CompleteSpace A]
    (α : IsometricAction 𝕜 G A)

abbrev SubgroupCrossedK (H : Subgroup G) (n : ℤ) :=
  NonUnitalK 𝕜 (I := CrossedProduct (α.restrict H.subtype)) n

structure PositionedCellularModel (n : ℤ) where
  Cell : ℕ → Type u
  stabilizer : ∀ a, Cell a → Subgroup G
  finite_stabilizer : ∀ a i, Finite (stabilizer a i)
  stage : ℕ → AddCommGrpCat.{v}
  transition : ∀ a b, a ≤ b → stage a →+ stage b
  relative : ∀ a, stage (a + 1) →+ ⨁ i : Cell a, SubgroupCrossedK α (stabilizer a i) (n - a)
  exact_stage : ∀ a, Function.Exact (transition a (a + 1) (Nat.le_succ a)) (relative a)
  empty_stage : Subsingleton (stage 0)
  sourceEquiv : NonUnitalAssemblySource α n ≃+
    AddCommGroup.DirectLimit (fun a => stage a) transition

namespace PositionedCellularModel

theorem source_subsingleton {n : ℤ} (M : PositionedCellularModel α n)
    (hvan : ∀ (H : Subgroup G), Finite H → ∀ k, Subsingleton (SubgroupCrossedK α H k)) :
    Subsingleton (NonUnitalAssemblySource α n) := by
  letI := efinCellular_subsingleton M.transition M.relative M.exact_stage M.empty_stage
    (fun a i => hvan (M.stabilizer a i) (M.finite_stabilizer a i) (n - a))
  exact M.sourceEquiv.injective.subsingleton

end PositionedCellularModel

end Bost.Analytic
