module

public import Bost.KK.Associativity.RealTwoIdealSelection
public import Bost.KK.Associativity.CreationIdeal
public import Bost.Analytic.ClosedStarIdealQuotientMap

@[expose] public noncomputable section

namespace Bost.KK.Associativity

open Bost.Analytic

variable {G B : Type*} [Group G] [TopologicalSpace G]
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  {β : IsometricAction ℂ G B} (E : EquivariantHilbertModule β)

local notation "M" => E.hilbert
local notation "D" => HilbertModule.adjointable (M)
local notation "J" => HilbertModule.compactClosedStarIdeal (M)
local notation "q" => OAI.Pureness.ClosedStarIdeal.quotientStarHom (J)

local instance conjDOrder : PartialOrder D := CStarAlgebra.spectralOrder _
local instance conjDStarOrder : StarOrderedRing D := CStarAlgebra.spectralOrderedRing _


def calkinConjugation (g : G) : (J).Quotient →⋆ₐ[ℂ] (J).Quotient :=
  (J).mapQuotient (J) (E.conjugationStarAlgHom g) (fun _ hx => ((M).mem_compactIdeal _).mpr
    (E.translate_mem_compact g (((M).mem_compactIdeal _).mp hx)))

omit [TopologicalSpace G] [PartialOrder B] [StarOrderedRing B] in
@[simp] theorem calkinConjugation_apply (g : G) (a : D) :
    calkinConjugation E g ((q) a)=(q) (E.translate g a) := rfl

omit [TopologicalSpace G] [PartialOrder B] [StarOrderedRing B] in
theorem creationRightIdeal_invariant {X : Type*} (T : X → (J).Quotient)
    (h : ∀ g i, ∃ j, calkinConjugation E g (T i)=T j)
    (g : G) (x : (J).Quotient) (hx : x ∈ (creationRightIdeal T).submodule) :
    calkinConjugation E g x ∈ (creationRightIdeal T).submodule := by
  apply creationRightIdeal_map T _ hx
  intro i
  obtain ⟨j,hj⟩ := h g i
  rw [hj]
  exact mem_creationRightIdeal T j

omit [PartialOrder B] [StarOrderedRing B] in
theorem creationRightIdeal_invariant_lift [IsTopologicalGroup G] {X D₀ : Type*} (c : D₀ → D) (t : G → D₀ → D₀)
    (hc : ∀ g x, c (t g x)=E.translate g (c x)) (T : X → D₀) (h : ∀ g i, ∃ j, t g (T i)=T j)
    (g : G) (x : E.NormContinuousEndomorphismAlgebra)
    (hx : (q) (E.normContinuousEndomorphismsInclusion x) ∈ (creationRightIdeal fun i => (q) (c (T i))).submodule) :
    (q) (E.normContinuousEndomorphismsInclusion (E.normContinuousEndomorphismAction g x)) ∈
      (creationRightIdeal fun i => (q) (c (T i))).submodule := by
  refine creationRightIdeal_invariant E (fun i => (q) (c (T i))) (fun g i => ?_) g _ hx
  obtain ⟨j,hj⟩ := h g i
  exact ⟨j,by rw [calkinConjugation_apply,← hc,hj]⟩

end Bost.KK.Associativity
