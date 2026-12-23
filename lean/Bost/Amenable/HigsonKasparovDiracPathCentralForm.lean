module

public import Bost.Amenable.HigsonKasparovDiracPathBott

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace ContinuousLinearMap
open scoped unitInterval ZeroAtInfty BoundedContinuousFunction

namespace Bost.Amenable.HigsonKasparov

open Bost.Analytic Bost.Statement Bost.KK Bost.Asymptotic ContinuousField FockSpace

universe u v

local instance diracPathFormBaseCStar : Fact (IsCStar ℂ C₀(DiracBase.{u}, ℂ)) :=
  ⟨Bost.KK.Suspension.isCStar_c0 (Bost.Criterion.Haar.scalar_isCStar ℂ)⟩

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {I₀ : Type*} [Preorder I₀] [IsDirectedOrder I₀] [Nonempty I₀] {F : I₀ → Type*}
  [∀ i, NonUnitalCStarAlgebra (F i)]
  (τ : ∀ i, F i →⋆ₙₐ[ℂ] Sections (HilbertAlgebra H) (OperatorFiber H))
  (hc : ∀ i x t s, IsCompactOperator ((τ i x).2 t s)) (hτ : IsBasicFamily τ)
  {G : Type v} [Group G] [TopologicalSpace G] [SeparableSpace H]
  (S : AffineData H G) (hSl : ∀ x, Continuous fun g => S.linear g x)
  (hSc : Continuous S.cocycle)

theorem IsDiracMorphism.exists_isCentralMorphism
    (α : AsymptoticMorphism (suspensionAction (hilbertAlgebraAction S) 1)
      (diracBottTarget S hSl hSc).compacts.alg.action)
    (hα : IsDiracMorphism S hSl hSc τ hc hτ α) :
    ∃ q : HilbertAlgebra H → DiracExtension τ hc hτ,
      (∀ a, diracQuotient τ hc hτ (q a) = a) ∧
      ∃ w : QuasicentralUnit (diracBottTarget S hSl hSc).compacts.alg.action
          (diracBottTarget S hSl hSc).compactsInclusion
          (range fun a => diracBottOperator S hSl hSc τ hc hτ (q a)),
        IsCentralMorphism (diracBottTarget S hSl hSc).compactsInclusion w.unit
          (fun a => diracBottOperator S hSl hSc τ hc hτ (q a)) α :=
  hα

end Bost.Amenable.HigsonKasparov
