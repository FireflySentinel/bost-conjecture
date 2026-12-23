module

public import Bost.Almost.TwistedGraph
public import Bost.Lafforgue.Dirac.Clifford
public import Bost.Lafforgue.Dirac.Unbounded
public import Mathlib.MeasureTheory.Function.L2Space

@[expose] public section

noncomputable section
open LinearPMap MeasureTheory
open scoped ENNReal

namespace Bost.Lafforgue.Dirac

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

def addAdjoint (d : E →ₗ.[ℂ] E) : E →ₗ.[ℂ] E := d + d†

theorem addAdjoint_selfAdjoint {d : E →ₗ.[ℂ] E} (hc : d.IsClosed) (hd : Dense (d.domain : Set E))
    (hsq : ∀ x : d.domain, ∃ h : d x ∈ d.domain, d ⟨d x,h⟩ = 0) :
    IsSelfAdjoint (addAdjoint d) := isSelfAdjoint_add_adjoint hc hd hsq

end Bost.Lafforgue.Dirac

namespace Bost.Lafforgue.Chart

set_option Elab.async false

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]
    (C : Chart V Q) {s : ℝ} (hs : C.region s 2)

local notation "L2" => Lp (Lam V) 2 C.vol
local instance twistedDiracExponent : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance twistedDiracInnerProductSpace : InnerProductSpace ℂ L2 := MeasureTheory.L2.innerProductSpace
local instance twistedDiracCompleteSpace : CompleteSpace L2 := MeasureTheory.Lp.instCompleteSpace

abbrev twistedDirac : L2 →ₗ.[ℂ] L2 :=
  Dirac.addAdjoint (E := L2) (C.twistedExteriorDerivative hs)

include hs in
theorem twistedDirac_selfAdjoint : @IsSelfAdjoint (L2 →ₗ.[ℂ] L2)
    (LinearPMap.instStar (𝕜 := ℂ) (E := L2)) (C.twistedDirac hs) := by
  let d : L2 →ₗ.[ℂ] L2 := C.twistedExteriorDerivative hs
  have hc : d.IsClosed := C.twistedExteriorDerivative_closed hs
  have hd : Dense (d.domain : Set L2) := C.twistedExteriorDerivative_dense hs
  have hsq (x : d.domain) : ∃ h : d x ∈ d.domain, d ⟨d x,h⟩ = 0 :=
    C.twistedExteriorDerivative_square hs x
  change @IsSelfAdjoint (L2 →ₗ.[ℂ] L2) (LinearPMap.instStar (𝕜 := ℂ) (E := L2))
    (Dirac.addAdjoint (E := L2) d)
  exact @Dirac.addAdjoint_selfAdjoint L2 (inferInstanceAs (NormedAddCommGroup L2))
    (inferInstanceAs (InnerProductSpace ℂ L2)) (inferInstanceAs (CompleteSpace L2)) d hc hd hsq

end Bost.Lafforgue.Chart
