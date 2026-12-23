module

public import Bost.Amenable.Asymptotic.RangeIdeal
public import Bost.Amenable.Asymptotic.ContinuousElements
public import Bost.Analytic.HilbertModuleComplete
public import Bost.KK.Object

@[expose] public section

noncomputable section
open Set

namespace Bost.Asymptotic

open Analytic Statement OAI.Pureness

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G]
  {C : Type*} [NonUnitalCStarAlgebra C] (N : HilbertModule ℂ C)
  (B : GAlgebra.{u} ℂ G) [B.action.StronglyContinuous]
  (αM : IsometricAction ℂ G N.adjointable) [αM.PreservesStar]
  (ι : B.carrier →⋆ₙₐ[ℂ] N.adjointable)

theorem exists_compactIdeal_adjointable (hι : Function.Injective ι)
    (hideal : ∀ (m : N.adjointable) (k : B.carrier), ∃ k' : B.carrier, ι k' = m * ι k)
    (hrange : ∀ x : N.adjointable, x ∈ range ι ↔ x.val ∈ N.compactOperators)
    (hιg : ∀ g k, ι (B.action g k) = αM g (ι k))
    (hinv : ∀ g (x : N.adjointable), x.val ∈ N.compactOperators →
      (αM g x).val ∈ N.compactOperators) :
    ∃ K : ClosedStarIdeal N.adjointable,
      (∀ x, x ∈ K.ideal ↔ x.val ∈ N.compactOperators) ∧
      (∀ x ∈ K.ideal, x ∈ contElems αM) ∧
      ∀ g, ∀ x ∈ K.ideal, αM g x ∈ K.ideal := by
  obtain ⟨K, hK⟩ := exists_rangeIdeal ι hι hideal
  have hKc (x : N.adjointable) : x ∈ K.ideal ↔ x.val ∈ N.compactOperators :=
    (hK x).trans (hrange x)
  refine ⟨K, hKc, fun x hx => ?_, fun g x hx => (hKc _).mpr (hinv g x ((hKc x).mp hx))⟩
  obtain ⟨k, rfl⟩ := (hK x).mp hx
  have hc : Continuous ι := AddMonoidHomClass.continuous_of_bound ι 1 fun k =>
    (NonUnitalStarAlgHom.norm_apply_le ι k).trans_eq (one_mul _).symm
  exact (hc.comp (IsometricAction.StronglyContinuous.continuous_orbit (α := B.action) k)).congr
    fun g => hιg g k

end Bost.Asymptotic
