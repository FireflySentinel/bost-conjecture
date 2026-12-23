module

public import Bost.KK.Gluing.Representation

@[expose] public noncomputable section
open Filter
open scoped Topology

namespace Bost.KK.Gluing

open Analytic Statement

universe u v w

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  {A B C D L : Obj.{u} 𝕜 G}

variable {R : HilbertModule.{_,_,u} 𝕜 L.alg.carrier} {P : Diagram D B C L}
namespace Agreement

variable {x : A.Cycle B} {y : A.Cycle C} {H : Matching P x.E.hilbert y.E.hilbert R}
  (K : Agreement x y H)

theorem compact_commutator (a : A.alg.carrier) :
    K.operator.val * K.representation a - K.representation a * K.operator.val ∈
      H.moduleObj.compactOperators := by
  let S := H.moduleObj.adjointable
  exact H.compact K.full (S.sub_mem (S.mul_mem K.operator.property (K.representation_mem a))
    (S.mul_mem (K.representation_mem a) K.operator.property))
    (x.compact_commutator a) (y.compact_commutator a) (fun _ => rfl) (fun _ => rfl)

theorem compact_square (a : A.alg.carrier) :
    (K.operator.val * K.operator.val - 1) * K.representation a ∈ H.moduleObj.compactOperators := by
  let S := H.moduleObj.adjointable
  exact H.compact K.full (S.mul_mem (S.sub_mem (S.mul_mem K.operator.property
    K.operator.property) S.one_mem) (K.representation_mem a))
    (x.compact_square a) (y.compact_square a) (fun _ => rfl) (fun _ => rfl)

theorem compact_adjoint (a : A.alg.carrier) :
    (K.operator.val - (star K.operator).val) * K.representation a ∈ H.moduleObj.compactOperators := by
  rw [K.operator_star,sub_self,zero_mul]
  exact Submodule.zero_mem _

def translated (g : G) : H.moduleObj.adjointable := K.E.translate g K.operator

theorem compact_equivariance (g : G) (a : A.alg.carrier) :
    ((K.translated g).val - K.operator.val) * K.representation a ∈
      H.moduleObj.compactOperators := by
  let S := H.moduleObj.adjointable
  exact H.compact K.full (S.mul_mem (S.sub_mem (K.translated g).property
    K.operator.property) (K.representation_mem a)) (x.compact_equivariance g a)
      (y.compact_equivariance g a) (fun _ => rfl) (fun _ => rfl)

theorem continuous_defect (a : A.alg.carrier) :
    Continuous fun g : G => ((K.translated g).val - K.operator.val) * K.representation a := by
  let T (g : G) := (x.E.translateMap g x.operator.val - x.operator.val) * x.representation a
  let U (g : G) := (y.E.translateMap g y.operator.val - y.operator.val) * y.representation a
  let k : ∀ g : G, H.Good (T g) (U g) :=
    fun g p => H.eq ((((K.translated g).val - K.operator.val) * K.representation a) p)
  have h := H.op_continuous T U k (x.continuous_equivariance_defect a)
    (y.continuous_equivariance_defect a)
  have he : (fun g : G => ((K.translated g).val - K.operator.val) * K.representation a) =
      (fun g : G => H.op (T g) (U g) (k g)) := by
    funext g
    apply ContinuousLinearMap.ext
    intro p
    exact Subtype.ext rfl
  rw [he]
  exact h

def cycle : A.Cycle D where
  E := K.E
  countablyGenerated := H.generated x.countablyGenerated y.countablyGenerated
  grading := K.grading
  grading_star := K.grading_star
  grading_square := K.grading_square
  grading_equivariant := K.grading_equivariant
  representation := K.representation
  representation_star := K.representation_star
  representation_bound := K.representation_bound
  representation_even := K.representation_even
  representation_equivariant := K.representation_equivariant
  operator := K.operator
  operator_odd := K.operator_odd
  compact_commutator := K.compact_commutator
  compact_square := K.compact_square
  compact_adjoint := K.compact_adjoint
  compact_equivariance := K.compact_equivariance
  continuous_domain := A.continuous
  continuous_codomain := D.continuous
  continuous_module := K.stronglyContinuous
  continuous_equivariance_defect := K.continuous_defect

theorem cycle_sa : star K.cycle.operator = K.cycle.operator := K.operator_star

end Agreement
end Bost.KK.Gluing
