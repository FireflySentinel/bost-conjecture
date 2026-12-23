module

public import Bost.Almost.InducedIdentity
public import Bost.KK.HomomorphismEquiv
public import Bost.LocallyCompact.KasparovZeroCycle

@[expose] public section

noncomputable section
open Set Filter Topology ContinuousLinearMap MeasureTheory MeasureTheory.Measure
open scoped BoundedContinuousFunction
open Bost.Analytic Bost.KK.Group

namespace Bost.Lafforgue.Dirac

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] (K : Subgroup G)
    [MeasurableSpace K] [BorelSpace K] {B : Type (max u v)} [NonUnitalCStarAlgebra B] [TopologicalSpace.SeparableSpace B]
    {β : IsometricAction ℂ K B} [β.PreservesStar] [β.StronglyContinuous]
    (μ : Measure K) [IsHaarMeasure μ] [hK : IsClosed (K : Set G)] (P : InducedCutoffPartition K μ hK)

set_option Elab.async false

omit [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace K] [BorelSpace K] [TopologicalSpace.SeparableSpace B] [β.StronglyContinuous] hK in
theorem inducedIsCStar : Bost.Statement.IsCStar ℂ (Induced K β) := by
  intro a
  let : PartialOrder (Unitization ℂ (Induced K β)) := CStarAlgebra.spectralOrder _
  let : StarOrderedRing (Unitization ℂ (Induced K β)) := CStarAlgebra.spectralOrderedRing _
  exact CStarAlgebra.isUnit_of_le 1 (le_add_of_nonneg_right (star_mul_self_nonneg _))

local notation "β'" => inducedAction K β
abbrev inducedZeroSource : ContinuousKasparovCycle.{v,0,max u v,max u v,max u v} β β :=
  ContinuousKasparovCycle.zeroCycle β β
abbrev inducedZeroTarget : ContinuousKasparovCycle.{v,0,max u v,max u v,max u v} β' β' :=
  ContinuousKasparovCycle.zeroCycle β' β'
local notation "O" => inducedZeroSource (β := β) K
local notation "O'" => inducedZeroTarget (β := β) K
local notation "Z" => inducedNormalizedCycle K μ hK P O

local instance : Subsingleton (O).E.hilbert.V := inferInstanceAs (Subsingleton PUnit)

local instance : Subsingleton (InducedSections K (O).E) := ⟨fun _ _ => Subtype.ext (BoundedContinuousFunction.ext fun _ => Subsingleton.elim _ _)⟩

def inducedZeroCycleEquiv : CycleEquiv (Z).toKasparovCycle (O').toKasparovCycle := by
  letI : Subsingleton (Z).E.hilbert.V := inferInstanceAs (Subsingleton (InducedSections K (O).E))
  letI : Subsingleton (O').E.hilbert.V := inferInstanceAs (Subsingleton PUnit)
  let e : (Z).E.hilbert.V ≃L[ℂ] (O').E.hilbert.V :=
    ContinuousLinearEquiv.equivOfInverse 0 0 (fun _ => Subsingleton.elim _ _) (fun _ => Subsingleton.elim _ _)
  refine ⟨e,fun _ _ => Subsingleton.elim _ _,?_ ,fun _ _ => Subsingleton.elim _ _,
    fun _ => Subsingleton.elim _ _,fun _ _ => Subsingleton.elim _ _,fun _ => Subsingleton.elim _ _⟩
  intro x y
  have hx : x = 0 := Subsingleton.elim _ _
  have hy : e 0 = 0 := Subsingleton.elim _ _
  rw [hx,hy,HilbertModule.inner_zero_left,HilbertModule.inner_zero_left]

theorem inducedZeroClass : inducedClass K μ hK P (Quotient.mk _ O) = Quotient.mk _ O' := by
  let : Fact (Bost.Statement.IsCStar ℂ (Induced K β)) := ⟨inducedIsCStar (β := β) K⟩
  exact (inducedZeroCycleEquiv K μ P).mk_eq

variable (hB : ∀ b : B, b ∈ closure (Submodule.span ℂ (Set.range fun p : B × B => p.1 * star p.2) : Set B))

local notation "I₀" => continuousSelfHomomorphismCycle (α := β) β (NonUnitalStarAlgHom.id ℂ B) (fun _ => le_rfl) (fun _ _ => rfl) hB

local notation "I₁" => continuousSelfHomomorphismCycle (α := β') β' (NonUnitalStarAlgHom.id ℂ (Induced K β))
    (fun _ => le_rfl) (fun _ _ => rfl) (Bost.KK.RealCStar.mem_closure_span_mul_star_rclike (inducedIsCStar (β := β) K))

theorem inducedIdentityClass : inducedClass K μ hK P (Quotient.mk _ I₀) = Quotient.mk _ I₁ := by
  let : Fact (Bost.Statement.IsCStar ℂ (Induced K β)) := ⟨inducedIsCStar (β := β) K⟩
  apply CycleEquiv.mk_eq
  exact KasparovCycle.homomorphismCycleEquiv (inducedNormalizedIdentity_homomorphism K μ hK P hB)
    (selfHomomorphismCycle_isHomomorphismCycle β' (NonUnitalStarAlgHom.id ℂ (Induced K β)) (fun _ => le_rfl) (fun _ _ => rfl) (Bost.KK.RealCStar.mem_closure_span_mul_star_rclike (inducedIsCStar (β := β) K)))

include μ P in
theorem inducedIdentity_null (h : (Quotient.mk (continuousKasparovHomotopySetoid β β) I₀ : ContinuousKasparovHomotopyClasses β β) = Quotient.mk _ O) :
    (Quotient.mk (continuousKasparovHomotopySetoid β' β') I₁ : ContinuousKasparovHomotopyClasses β' β') = Quotient.mk _ O' := by
  exact (inducedIdentityClass K μ P hB).symm.trans ((congrArg (inducedClass K μ hK P) h).trans (inducedZeroClass K μ P))

end Bost.Lafforgue.Dirac
