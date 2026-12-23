module

public import Bost.Amenable.HigsonKasparovHilbertField

@[expose] public noncomputable section

open Set Filter Topology ContinuousLinearMap TopologicalSpace
open scoped InnerProductSpace ZeroAtInfty BoundedContinuousFunction

namespace Bost.Amenable.HigsonKasparov

open Deformation ContinuousField FockSpace

attribute [local instance] suspendedDeformationOrder suspendedDeformationStarOrder
  suspendedOperatorOrder suspendedOperatorStarOrder

instance stageCoreCStar {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (P : FiniteAffineStage H) : NonUnitalCStarAlgebra (stageCore P) :=
  NonUnitalStarSubalgebra.nonUnitalCStarAlgebra (stageCore P) (h_closed := isClosed_closedKernel _)

def BasicCompatible {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [SeparableSpace H] (h : CompactWeight H) : Prop :=
  ∀ P Q : FiniteAffineStage H,P ≤ Q → (Q.val : Set H) ⊆ h.domain → ∀ x : stageCore P,
    ∃ y : stageCore Q,basicSection h Q y-basicSection h P x ∈ nullSections _ _

def basicFamily {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [SeparableSpace H] (h : CompactWeight H) (i : DomainStage h) : stageCore i.val →⋆ₙₐ[ℂ]
    Sections (HilbertAlgebra H) (C₀(ℝ,Fock H →L[ℂ] Fock H)) :=
  basicSection h i.val

theorem basicFamily_compact {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [SeparableSpace H] (h : CompactWeight H) (i : DomainStage h)
    (x : stageCore i.val) (t : Time) (s : ℝ) : IsCompactOperator ((basicFamily h i x).2 t s) :=
  basicSection_compact h i.val x t s

theorem range_basicSection_fst {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [SeparableSpace H] (h : CompactWeight H) (P : FiniteAffineStage H) :
    range (fun x : stageCore P => (basicSection h P x).1)=range (hilbertStageInclude H P) := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨x,rfl⟩
    exact ⟨stageZero P x.val,(basicSection_zero h P x).symm⟩
  · rintro _ ⟨z,rfl⟩
    exact Exists.elim (exists_stageCore_preimage P z) fun x hx =>
      ⟨x,(basicSection_zero h P x).trans (congrArg (hilbertStageInclude H P) hx)⟩

theorem dense_basicFamily {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [SeparableSpace H] (h : CompactWeight H) :
    Dense (⋃ i : DomainStage h, range fun x => (basicFamily h i x).1) := by
  have h₁ : (fun i : DomainStage h => range fun x => (basicFamily h i x).1)=
      fun i => range (hilbertStageInclude H i.val) :=
    funext fun i => range_basicSection_fst h i.val
  rw [h₁]
  exact dense_hilbertStageIncludes_of_dense (dense_compactWeight_domain h)

theorem isBasicFamily_basicFamily {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [SeparableSpace H] (h : CompactWeight H) (hc : BasicCompatible h) :
    IsBasicFamily (basicFamily h) :=
  { end_zero := fun i => basicSection_end_zero h i.val
    norm_limit := fun i => basicSection_norm_limit h i.val
    compatible := fun i j hij => hc i.val j.val hij j.property
    dense := dense_basicFamily h }

end Bost.Amenable.HigsonKasparov
