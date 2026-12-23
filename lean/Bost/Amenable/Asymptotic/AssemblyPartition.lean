module

public import Bost.Amenable.Asymptotic.ProductPartition
public import Bost.Amenable.Asymptotic.Cycle

@[expose] public section

noncomputable section
open Set

namespace Bost.Asymptotic

open Analytic Statement KK Criterion.Universal

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [SecondCountableTopology G] {A B : Obj.{u} ℂ G}

local instance assemblyPartitionCoefficient : Fact (IsCStar ℂ B.alg.carrier) := ⟨B.admissible.2.1⟩

theorem OddCycle.exists_productData (y : OddCycle A B)
    (P : y.target.module.hilbert.adjointable)
    (hP : Continuous fun g : G => y.target.module.translate g P)
    (hQ : Continuous fun g : G => y.target.module.translate g y.operator)
    (hPl : ∀ a, P * y.representation a ∈ range y.representation)
    (hPr : ∀ a, y.representation a * P ∈ range y.representation)
    (hP2 : P * P - P ∈ range y.representation) (hPs : star P - P ∈ range y.representation)
    (hPg : ∀ g, y.target.module.translate g P - P ∈ range y.representation) :
    ∃ m n : y.target.module.hilbert.adjointable,
      ProductData (multiplierAction y.target.module)
        (fun x => x.val ∈ y.target.module.hilbert.compactOperators) m n P y.operator ∧
      ∀ a, (m * y.representation a).val ∈ y.target.module.hilbert.compactOperators := by
  have : A.alg.action.StronglyContinuous := A.continuous
  have : TopologicalSpace.SeparableSpace A.alg.carrier := A.admissible.2.2
  exact exists_productPartition y.target.module A.alg.action y.representation
    y.representation_equivariant P y.operator hP hQ hPl hPr hP2 hPs hPg
    (fun a => by
      have h := y.target.module.hilbert.compactOperators.neg_mem (y.compact_commutator a)
      have e : (y.operator * y.representation a - y.representation a * y.operator).val =
          -(y.representation a * y.operator - y.operator * y.representation a).val :=
        (congrArg Subtype.val (neg_sub (y.representation a * y.operator)
          (y.operator * y.representation a))).symm
      rwa [e])
    y.compact_square y.compact_adjoint y.compact_translate

end Bost.Asymptotic
