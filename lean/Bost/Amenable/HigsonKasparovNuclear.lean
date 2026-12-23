module

public import Bost.Amenable.NuclearLimit
public import Bost.Amenable.HigsonKasparovProperAlgebra
public import Bost.Amenable.HigsonKasparovNuclearFunctions

@[expose] public noncomputable section

open Filter Topology TopologicalSpace Set OAI.WeakPureInfiniteness
open scoped CStarAlgebra ComplexOrder ZeroAtInfty BoundedContinuousFunction

namespace Bost.Amenable.HigsonKasparov.Lifting

section HilbertAlgebra

variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace H] in
theorem affineStage_injective (Q : FiniteAffineStage H) :
    Function.Injective (hilbertStageInclude H Q) := by
  let := affineStageCStar H Q
  exact (AddMonoidHomClass.isometry_of_norm (hilbertStageInclude H Q)
    (norm_hilbertStageInclude H Q)).injective

omit [CompleteSpace H] in
theorem nuclear_hilbertAlgebra [PartialOrder (HilbertAlgebra H)]
    [StarOrderedRing (HilbertAlgebra H)] : Nuclear (HilbertAlgebra H) := by
  classical
  refine nuclear_of_approximating fun S ε hε => ?_
  have happ (a : HilbertAlgebra H) : ∃ P : FiniteAffineStage H, ∃ f : finiteAffineAlg P,
      ‖hilbertStageInclude H P f - a‖ < ε := by
    obtain ⟨b, hb, hab⟩ := Metric.mem_closure_iff.mp (dense_hilbertStageIncludes H a) ε hε
    obtain ⟨P, f, rfl⟩ := mem_iUnion.mp hb
    refine ⟨P, f, ?_⟩
    rw [← dist_eq_norm, dist_comm]
    exact hab
  choose P f hf using happ
  obtain ⟨Q, hQ⟩ := Finset.exists_le (S.image P)
  let := CStarAlgebra.spectralOrder (finiteAffineAlg Q)
  let := CStarAlgebra.spectralOrderedRing (finiteAffineAlg Q)
  refine ⟨finiteAffineAlg Q, inferInstance, inferInstance, inferInstance, hilbertStageInclude H Q,
    ?_, nuclear_zeroAtInfty, fun a ha => ?_⟩
  · exact affineStage_injective H Q
  have hle : P a ≤ Q := hQ _ (Finset.mem_image_of_mem P ha)
  refine ⟨finiteAffineTransition hle (f a), ?_⟩
  rw [hilbertStageInclude_map]
  exact hf a

omit [CompleteSpace H] in
theorem hilbertAlgebra_completelyPositive_section [SeparableSpace H]
    [PartialOrder (HilbertAlgebra H)] [StarOrderedRing (HilbertAlgebra H)]
    {F : Type*} [NonUnitalCStarAlgebra F] [PartialOrder F] [StarOrderedRing F]
    (q : F →⋆ₙₐ[ℂ] HilbertAlgebra H) (hq : Function.Surjective q) :
    ∃ σ : HilbertAlgebra H →L[ℂ] F, CompletelyPositive σ ∧ ‖σ‖ ≤ 1 ∧ ∀ a, q (σ a) = a := by
  have := hilbertAlgebra_separable H
  exact exists_completelyPositive_section (nuclear_hilbertAlgebra H) q hq

end HilbertAlgebra

end Bost.Amenable.HigsonKasparov.Lifting
