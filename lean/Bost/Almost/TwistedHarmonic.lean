module

public import Bost.Almost.TwistedCohomology
public import Bost.Almost.TwistedDirac
public import Bost.Almost.GraphCohomology
public import Bost.Almost.ClosedRange
public import Bost.Almost.HarmonicLine
public import Bost.Almost.DiracGap

@[expose] public section

noncomputable section
open Set Topology LinearPMap MeasureTheory
open scoped ENNReal InnerProductSpace

namespace Bost.Lafforgue.Chart

set_option Elab.async false

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]
    (C : Chart V Q) {s : ℝ}

local instance twistedHarmonicExponent : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local notation "L2" => Lp (Lam V) 2 C.vol

variable (hs : C.region s 2)

local instance twistedHarmonicInnerProductSpace : InnerProductSpace ℂ L2 := MeasureTheory.L2.innerProductSpace
local instance twistedHarmonicCompleteSpace : CompleteSpace L2 := MeasureTheory.Lp.instCompleteSpace

theorem mem_twistedCycles (x : L2) :
    x ∈ Dirac.pker (E := L2) (C.twistedExteriorDerivative hs) ↔
      (x,0) ∈ (C.twistedExteriorDerivative hs).graph := by
  rw [Dirac.mem_pker,(C.twistedExteriorDerivative hs).mem_graph_iff]
  constructor
  · rintro ⟨h,hx⟩
    exact ⟨⟨x,h⟩,rfl,hx⟩
  · rintro ⟨⟨y,hy⟩,rfl,h⟩
    exact ⟨hy,h⟩

def twistedHarmonicVector : L2 :=
  Dirac.harmonicRepresentative (E := L2) (d := C.twistedExteriorDerivative hs)
    (C.twistedDerivativeRange_closed hs) (C.twistedCohomologyVector hs)

theorem mem_twistedRange_iff_pker (x : L2) :
    x ∈ (C.twistedExteriorDerivative hs).toFun.range ↔
      x ∈ Dirac.pker (E := L2) (C.twistedExteriorDerivative hs) ∧ C.twistedCohomologyFunctional (s := s) x = 0 := by
  rw [C.mem_twistedDerivativeRange_iff_cycle hs x,C.mem_twistedCycles hs x]

theorem twistedHarmonicVector_coefficient :
    C.twistedCohomologyFunctional (s := s) (C.twistedHarmonicVector hs) = 1 := by
  let d : L2 →ₗ.[ℂ] L2 := C.twistedExteriorDerivative hs
  let l : L2 →L[ℂ] ℂ := C.twistedCohomologyFunctional (s := s)
  let v : L2 := C.twistedCohomologyVector hs
  have hr : IsClosed (d.toFun.range : Set L2) := C.twistedDerivativeRange_closed hs
  have hl : l v = 1 := C.twistedCohomologyFunctional_vector hs
  have h (x : L2) : x ∈ d.toFun.range ↔ x ∈ Dirac.pker d ∧ l x = 0 := C.mem_twistedRange_iff_pker hs x
  exact @Dirac.harmonicRepresentative_functional L2 (inferInstanceAs (NormedAddCommGroup L2))
    (inferInstanceAs (InnerProductSpace ℂ L2)) (inferInstanceAs (CompleteSpace L2)) d hr l v hl h

theorem twistedDirac_kernel :
    Dirac.pker (E := L2) (C.twistedDirac hs) = ℂ ∙ C.twistedHarmonicVector hs := by
  let d : L2 →ₗ.[ℂ] L2 := C.twistedExteriorDerivative hs
  let l : L2 →L[ℂ] ℂ := C.twistedCohomologyFunctional (s := s)
  let v : L2 := C.twistedCohomologyVector hs
  have hd : Dense (d.domain : Set L2) := C.twistedExteriorDerivative_dense hs
  have hr : IsClosed (d.toFun.range : Set L2) := C.twistedDerivativeRange_closed hs
  have hsq (x : d.domain) : ∃ h : d x ∈ d.domain, d ⟨d x,h⟩ = 0 := C.twistedExteriorDerivative_square hs x
  have hv : v ∈ Dirac.pker d := (C.mem_twistedCycles hs v).mpr (C.twistedCohomologyVector_closed hs)
  have hl : l v = 1 := C.twistedCohomologyFunctional_vector hs
  have h (x : L2) : x ∈ d.toFun.range ↔ x ∈ Dirac.pker d ∧ l x = 0 := C.mem_twistedRange_iff_pker hs x
  exact @Dirac.harmonicRepresentative_spans L2 (inferInstanceAs (NormedAddCommGroup L2))
    (inferInstanceAs (InnerProductSpace ℂ L2)) (inferInstanceAs (CompleteSpace L2)) d hd hr hsq l v hv hl h

theorem twistedDirac_spectral_bound :
    ∃ c > 0, ∀ x : (C.twistedDirac hs).domain, (x : L2) ∈ (Dirac.pker (E := L2) (C.twistedDirac hs))ᗮ →
      ‖(x : L2)‖ ≤ c * ‖C.twistedDirac hs x‖ := by
  let d : L2 →ₗ.[ℂ] L2 := C.twistedExteriorDerivative hs
  have hc : d.IsClosed := C.twistedExteriorDerivative_closed hs
  have hd : Dense (d.domain : Set L2) := C.twistedExteriorDerivative_dense hs
  have hr : IsClosed (d.toFun.range : Set L2) := C.twistedDerivativeRange_closed hs
  have hsq (x : d.domain) : ∃ h : d x ∈ d.domain, d ⟨d x,h⟩ = 0 := C.twistedExteriorDerivative_square hs x
  exact @Dirac.add_adjoint_spectral_bound L2 (inferInstanceAs (NormedAddCommGroup L2))
    (inferInstanceAs (InnerProductSpace ℂ L2)) (inferInstanceAs (CompleteSpace L2)) d hc hd hr hsq

end Bost.Lafforgue.Chart
