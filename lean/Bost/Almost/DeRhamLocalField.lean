module

public import Bost.Almost.DeRhamRightFieldUniform

@[expose] public section
noncomputable section
open Set Filter Topology ContinuousLinearMap
open scoped ENNReal
namespace Bost.Lafforgue.Chart

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V] (C : Chart V Q)
    {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

theorem localKGraph_core (hp : p ≠ ∞) (ω : testFormSubmodule (V := V)) :
    C.localKGraph (s := s) hp (C.testFormGraphEmb ω) = C.testFormGraphEmb (C.localKTest ω) :=
  Subtype.ext (C.localKGraphMap_core hp ω)

def rhoWedgeTest (ω : testFormSubmodule (V := V)) : testFormSubmodule (V := V) :=
  ⟨rhoWedgeForm ω.val,rhoWedgeForm_isTest ω.property⟩

theorem rhoWedgeGraph_core (hp₁ : 1 < p) (hp : p ≠ ∞) (ω : testFormSubmodule (V := V)) :
    C.rhoWedgeGraph (t := s) (p := p) (C.testFormGraphEmb ω) = C.testFormGraphEmb (rhoWedgeTest ω) :=
  C.Edom_first_injective_all hp₁ hp ((C.rhoWedgeGraph_first (C.testFormGraphEmb ω)).trans (C.rhoWedgeOp_test_eq ω))

variable {Z : Type*} [TopologicalSpace Z] [CompactSpace Z]
    (ρ : Z → ℝ × Ioi (0:ℝ)) (hρ : Continuous ρ) (hp₁ : ∀ z, 1 < (ρ z).2.val)
    [∀ z, Fact (1 ≤ ENNReal.ofReal (ρ z).2.val)]

local notation "F" => C.deRhamRightField ρ hρ

abbrev deRhamLocalKRightFiber (z : Z) : (F).Fiber z →L[ℂ] (F).Fiber z :=
  C.localKGraph (s := (ρ z).1) (p := ENNReal.ofReal (ρ z).2.val) ENNReal.ofReal_ne_top

abbrev deRhamWedgeRightFiber (z : Z) : (F).Fiber z →L[ℂ] (F).Fiber z :=
  C.rhoWedgeGraph (t := (ρ z).1) (p := ENNReal.ofReal (ρ z).2.val)

theorem localKRightFiber_uniform : ∃ M : ℝ, 0 ≤ M ∧ ∀ z, ‖C.deRhamLocalKRightFiber ρ hρ z‖ ≤ M := by
  obtain ⟨A,hA⟩ := (isCompact_univ : IsCompact (univ : Set Z)).exists_bound_of_continuousOn hρ.fst.continuousOn
  obtain ⟨K,E,hK,hE,hB⟩ := C.uniformLocalRawOpBounds A
  refine ⟨1+E+2*K,by positivity,fun z => ?_⟩
  have h := hB (ρ z).1 (ENNReal.ofReal (ρ z).2.val) inferInstance ENNReal.ofReal_ne_top
    (by rw [← Real.norm_eq_abs]; exact hA z (mem_univ z))
  exact (C.localKGraph_norm ENNReal.ofReal_ne_top).trans (add_le_add (add_le_add_right h.2 1) (mul_le_mul_of_nonneg_left h.1 (by norm_num)))

omit [CompactSpace Z] in
theorem wedgeRightFiber_uniform (z : Z) : ‖C.deRhamWedgeRightFiber ρ hρ z‖ ≤ C.rhoWedgeBound*(1+C.rhoWedgeBound) :=
  C.rhoWedgeGraph_norm

omit [CompactSpace Z] in
theorem localKRightFiber_core (ω : (F).Core) (z : Z) :
    C.deRhamLocalKRightFiber ρ hρ z ((F).emb z ω) = (F).emb z (C.localKTest ω) :=
  C.localKGraph_core ENNReal.ofReal_ne_top ω

omit [CompactSpace Z] in
include hp₁ in
theorem wedgeRightFiber_core (ω : (F).Core) (z : Z) :
    C.deRhamWedgeRightFiber ρ hρ z ((F).emb z ω) = (F).emb z (rhoWedgeTest ω) :=
  C.rhoWedgeGraph_core (ENNReal.one_lt_ofReal.mpr (hp₁ z)) ENNReal.ofReal_ne_top ω

variable [T2Space Z]

def deRhamLocalKRightSectionOp : (F).sections →L[ℂ] (F).sections := by
  let h := C.localKRightFiber_uniform ρ hρ
  exact (F).fieldOp (C.deRhamLocalKRightFiber ρ hρ) (Classical.choose h) (Classical.choose_spec h).1
    (Classical.choose_spec h).2
    (fun ω _ ε hε => ⟨C.localKTest ω,Eventually.of_forall fun z => by
      rw [C.localKRightFiber_core ρ hρ ω z,sub_self,norm_zero]
      exact hε⟩)

include hp₁ in
def deRhamWedgeRightSectionOp : (F).sections →L[ℂ] (F).sections :=
  (F).fieldOp (C.deRhamWedgeRightFiber ρ hρ) (C.rhoWedgeBound*(1+C.rhoWedgeBound))
    (mul_nonneg C.rhoWedgeBound_nonneg (by have := C.rhoWedgeBound_nonneg; positivity))
    (C.wedgeRightFiber_uniform ρ hρ)
    (fun ω _ ε hε => ⟨rhoWedgeTest ω,Eventually.of_forall fun z => by
      rw [C.wedgeRightFiber_core ρ hρ hp₁ ω z,sub_self,norm_zero]
      exact hε⟩)

end Bost.Lafforgue.Chart
