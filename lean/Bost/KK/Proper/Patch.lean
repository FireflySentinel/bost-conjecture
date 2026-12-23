module

public import Bost.KK.Proper.Cover
public import Bost.KK.Proper.Division

@[expose] public noncomputable section

open scoped Classical ZeroAtInfty
open Set Topology TopologicalSpace CategoryTheory

namespace Bost.KK.Proper

open Analytic Statement LocallyCompact Criterion.Haar

universe u v



variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [SecondCountableTopology G]
    {Y : Type u} [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]
    [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]

open MeyerNest.KKCone

namespace Patch

variable (p : Patch G Y) (R : SubMulAction G Y)

def above : SubMulAction G Y where
  carrier := {y | y ∈ R ∧ 0 < p.value y}
  smul_mem' g _ h := ⟨R.smul_mem' g h.1, by rw [p.invariant]; exact h.2⟩

def below : SubMulAction G Y where
  carrier := {y | y ∈ R ∧ p.value y < 1/2}
  smul_mem' g _ h := ⟨R.smul_mem' g h.1, by rw [p.invariant]; exact h.2⟩

omit [LocallyCompactSpace G] [ContinuousSMul G Y] [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y] in
theorem above_subset : (p.above R : Set Y) ⊆ p.slice.saturation := by
  intro y hy
  have hh : 0 < p.value y := hy.2
  exact by_contra fun hn => hh.ne' (p.supported y hn)

def split : Division R (p.above R) (p.below R) where
  left _ h := h.1
  right _ h := h.1
  time := ⟨fun y => cut (2*p.value y),by fun_prop⟩
  invariant g y := by change cut (2*p.value (g • y)) = _; rw [p.invariant]; rfl
  lo y hy ha := by
    change cut (2*p.value y) = 0
    apply Set.projIcc_of_le_left
    have hn : ¬0 < p.value y := fun h => ha ⟨hy,h⟩
    linarith
  hi y hy hb := by
    change cut (2*p.value y) = 1
    apply Set.projIcc_of_right_le
    have hn : ¬p.value y < 1/2 := fun h => hb ⟨hy,h⟩
    linarith

end Patch

end Bost.KK.Proper
