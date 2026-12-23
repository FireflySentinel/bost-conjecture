module

public import Bost.Amenable.HigsonKasparovFieldDirac
public import Bost.Amenable.HigsonKasparovDiracExtension
public import Bost.Amenable.HigsonKasparovExtensionRepresentation

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace OAI.WeakPureInfiniteness
open scoped InnerProductSpace ZeroAtInfty BoundedContinuousFunction

namespace Bost.Amenable.HigsonKasparov

open ContinuousField FockSpace Bost.Analytic Bost.Asymptotic
open Deformation (Time zeroFilter)

universe u v w

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

section Moves

variable {I : Type*} {F : I → Type*} [∀ i, NonUnitalCStarAlgebra (F i)] [CompleteSpace H]
  (σ : ∀ i,F i →⋆ₙₐ[ℂ] Sections (HilbertAlgebra H) (OperatorFiber H))
  (hc : ∀ i x t s,IsCompactOperator ((σ i x).2 t s))

def SectionsMove {M : Type*} [Group M] (B : AffineData H M) : Prop :=
  ∀ (m : M) i x,∃ j y,hilbertAlgebraAction B m (σ i x).1=(σ j y).1 ∧
    ∃ b : Time → ℝ,Tendsto b zeroFilter (𝓝 0) ∧ ∀ (a : Time) (s : ℝ),
      ‖(fockRep B a m).conjStarAlgEquiv ((σ i x).2 a s)-(σ j y).2 a s‖ ≤ b a

omit [CompleteSpace H] in
theorem diracSections_moves {M : Type*} [Group M] (B : AffineData H M) (hm : SectionsMove σ B)
    (m : M) (i : I) (x : F i) : ∃ j y,
    hilbertAlgebraAction B m (diracSections σ hc i x).1=(diracSections σ hc j y).1 ∧
    Tendsto (fun t => ‖fiberAction B t m ((diracSections σ hc i x).2 t)-
      (diracSections σ hc j y).2 t‖) zeroFilter (𝓝 0) := by
  obtain ⟨j,y,h₁,b,hb,h⟩ := hm m i x
  refine ⟨j,y,h₁,squeeze_zero (fun _ => norm_nonneg _) (fun t => ?_) hb⟩
  have h₀ : 0 ≤ b t := (norm_nonneg _).trans (h t 0)
  have hv (k : I) (z : F k) (s : ℝ) : ((diracSections σ hc k z).2 t s).val=(σ k z).2 t s := by
    have h₂ := map_restrictSections (fiberInclusion H) isometry_fiberInclusion (σ k)
      (fun x t => mem_range_fiberInclusion _ (hc k x t)) z t
    exact congrArg (fun f : OperatorFiber H => f s) h₂
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  refine (BoundedContinuousFunction.norm_le h₀).mpr fun s => ?_
  change ‖(fockRep B t m).conjStarAlgEquiv ((diracSections σ hc i x).2 t s).val-
    ((diracSections σ hc j y).2 t s).val‖ ≤ b t
  rw [hv,hv]
  exact h t s

end Moves

section Cycle

variable [CompleteSpace H] [SeparableSpace H] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G] (A : AffineData H G)
  (hlinear : ∀ x,Continuous fun g => A.linear g x) (hcocycle : Continuous A.cocycle)
  (hproper : IsProperMap (fun z : G × Center H => (centerAction H A z.1 z.2,z.2)))
  {I : Type*} [Preorder I] [IsDirectedOrder I] [Nonempty I] {F : I → Type w}
  [∀ i, NonUnitalCStarAlgebra (F i)]
  (σ : ∀ i,F i →⋆ₙₐ[ℂ] Sections (HilbertAlgebra H) (OperatorFiber H))
  (hc : ∀ i x t s,IsCompactOperator ((σ i x).2 t s)) (hσ : IsBasicFamily σ)
  (hm : SectionsMove σ A)

include hlinear hcocycle hproper hc hσ hm in
theorem exists_basicDiracCycle :
    Nonempty (OddCycle (hilbertAlgebraObject A hlinear hcocycle) (diracCoefficient.{u,v} G)) := by
  have : BaireSpace G := inferInstance
  let e := diracSections_moves σ hc A hm
  exact ProperExtension.exists_hilbertDiracCycle A hlinear hcocycle hproper
    (diracCoefficient.{u,v} G) diracCoefficient_trivial ⟨diracModule A hlinear hcocycle⟩
    (diracExtensionAction A hlinear hcocycle σ hc hσ e) (diracQuotient σ hc hσ)
    (diracQuotient_surjective σ hc hσ)
    (diracQuotient_equivariant A hlinear hcocycle σ hc hσ e)
    (extensionRepresentation A hlinear hcocycle σ hc hσ e)
    (extensionRepresentation_equivariant A hlinear hcocycle σ hc hσ e)
    (extensionRepresentation_compact A hlinear hcocycle σ hc hσ e)

end Cycle

end Bost.Amenable.HigsonKasparov
