module

public import Bost.LocallyCompact.KasparovGroupRestriction

@[expose] public section

noncomputable section
open scoped unitInterval
open ContinuousLinearMap

namespace Bost.Analytic.ContinuousKasparovCycle

variable {G A B : Type*} [Group G] [TopologicalSpace G]
    [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    [PartialOrder B] [StarOrderedRing B] [StarOrderedRing C(I,B)]
    {α : IsometricAction ℂ G A} {β : IsometricAction ℂ G B} (c : ContinuousKasparovCycle α β)

local notation "V" => c.E.hilbert.V

omit [PartialOrder B] [StarOrderedRing B] [StarOrderedRing C(↑I, B)] in
include c in
theorem stronglyContinuous_sectionAction : (sectionAction (J := I) β).StronglyContinuous := by
  let : β.StronglyContinuous := c.continuous_codomain
  constructor
  intro b
  let f : C(G × I, B) := ⟨fun z => β z.1 (b z.2),
    β.continuous_uncurry.comp (continuous_fst.prodMk (b.continuous.comp continuous_snd))⟩
  exact f.curry.continuous

theorem stronglyContinuous_sectionModule : (c.E.sectionEquivariantModule (J := I)).StronglyContinuous := by
  let : c.E.StronglyContinuous := c.continuous_module
  constructor
  intro x
  let f : C(G × I, V) := ⟨fun z => c.E.act z.1 (x z.2),
    c.E.continuous_act.comp (continuous_fst.prodMk (x.continuous.comp continuous_snd))⟩
  exact f.curry.continuous

variable {F H : c.toKasparovCycle.Operator} (P : Path F H)

def realizeContinuousOperatorPath
    (hP : ∀ a, Continuous fun z : G × I =>
      (c.E.translateMap z.1 (P z.2).val.val - (P z.2).val.val) * c.representation a) :
    ContinuousKasparovCycle α (sectionAction (J := I) β) where
  toKasparovCycle := c.toKasparovCycle.realizeOperatorHomotopy P
  continuous_domain := c.continuous_domain
  continuous_codomain := c.stronglyContinuous_sectionAction
  continuous_module := c.stronglyContinuous_sectionModule
  continuous_equivariance_defect a := by
    let Q : C(G × I, V →L[ℂ] V) := ⟨fun z =>
      (c.E.translateMap z.1 (P z.2).val.val - (P z.2).val.val) * c.representation a, hP a⟩
    have h := (c.E.hilbert.sectionOperator (J := I)).continuous.comp Q.curry.continuous
    apply h.congr
    intro g
    apply ContinuousLinearMap.ext
    intro x
    apply ContinuousMap.ext
    intro t
    rfl

end Bost.Analytic.ContinuousKasparovCycle
