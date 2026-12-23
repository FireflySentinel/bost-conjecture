module

public import Bost.Criterion.Haar.TopStage
public import Bost.Criterion.Haar.ConeExact

@[expose] public noncomputable section

namespace Bost.Criterion.Haar.Top

open CategoryTheory KK Statement Analytic LocallyCompact MeyerNest

universe u v


variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    {A B : Obj.{u} 𝕜 G}
    {S : Type u} [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
    [SecondCountableTopology S] [MulAction G S] [ContinuousSMul G S]

attribute [local instance] group

open KKCone

variable (S)

theorem coneExact : ConeExact (functor (𝕜 := 𝕜) (G := G) S) := by
  intro A B f x
  constructor
  · exact factor_zero S f x
  · rintro ⟨y,rfl⟩
    rw [← ConcreteCategory.comp_apply,← Functor.map_comp,proj_comp,Functor.map_zero]
    rfl

end Bost.Criterion.Haar.Top
