module

public import Definitions.LocallyCompact.KasparovGroupRestriction

public import Bost.Analytic.KasparovGroupRestriction
public import Bost.LocallyCompact.KasparovCycle

@[expose] public section

noncomputable section
open scoped unitInterval

namespace Bost

variable {𝕜 G H A B : Type*} [RCLike 𝕜] [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
  [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [StarRing A] [CStarRing A]
  [NonUnitalNormedRing B] [NormedSpace 𝕜 B] [StarRing B] [CStarRing B] [StarModule 𝕜 B]
  {α : IsometricAction 𝕜 H A} {β : IsometricAction 𝕜 H B}

omit [StarRing A] [CStarRing A] in
theorem IsometricAction.StronglyContinuous.pullbackGroup (hα : α.StronglyContinuous)
    (q : G →* H) (hq : Continuous q) : (α.pullbackGroup q).StronglyContinuous :=
  ⟨fun a => (hα.continuous_orbit a).comp hq⟩

namespace Analytic

omit [StarModule 𝕜 B] in
theorem EquivariantHilbertModule.StronglyContinuous.pullbackGroupAs {E : EquivariantHilbertModule β}
    (hE : E.StronglyContinuous) (q : G →* H) (hq : Continuous q)
    (β' : IsometricAction 𝕜 G B) (hβ : ∀ g b, β' g b = β (q g) b) :
    (E.pullbackGroupAs q β' hβ).StronglyContinuous :=
  ⟨fun x => (hE.continuous_orbit x).comp hq⟩

def ContinuousKasparovCycle.pullbackGroupAs (c : ContinuousKasparovCycle α β)
    (q : G →* H) (hq : Continuous q) (β' : IsometricAction 𝕜 G B) (hβ : ∀ g b, β' g b = β (q g) b) :
    ContinuousKasparovCycle (α.pullbackGroup q) β' where
  toKasparovCycle := c.toKasparovCycle.pullbackGroupAs q β' hβ
  continuous_domain := c.continuous_domain.pullbackGroup q hq
  continuous_codomain := ⟨fun b => ((c.continuous_codomain.continuous_orbit b).comp hq).congr
    fun g => (hβ g b).symm⟩
  continuous_module := c.continuous_module.pullbackGroupAs q hq β' hβ
  continuous_equivariance_defect a := by
    change Continuous (fun g =>
      ((c.E.pullbackGroupAs q β' hβ).translateMap g c.operator.val - c.operator.val) * c.representation a)
    exact ((c.continuous_equivariance_defect a).comp hq).congr fun g =>
      congrArg (fun T => (T - c.operator.val) * c.representation a)
        (c.E.pullbackGroupAs_translateMap q β' hβ g c.operator.val).symm

def ContinuousKasparovCycle.pullbackGroup (c : ContinuousKasparovCycle α β)
    (q : G →* H) (hq : Continuous q) : ContinuousKasparovCycle (α.pullbackGroup q) (β.pullbackGroup q) :=
  c.pullbackGroupAs q hq _ fun _ _ => rfl

section ContinuousHomotopies

variable {A₀ B₀ : Type*} [NonUnitalNormedRing A₀] [NormedSpace 𝕜 A₀] [StarRing A₀] [CStarRing A₀]
  [NonUnitalNormedRing B₀] [NormedSpace 𝕜 B₀] [StarRing B₀] [CStarRing B₀] [StarModule 𝕜 B₀]
  {α₀ : IsometricAction 𝕜 H A₀} {β₀ : IsometricAction 𝕜 H B₀}

def ContinuousKasparovHomotopy.toKasparovHomotopy {c d : ContinuousKasparovCycle α₀ β₀}
    (P : ContinuousKasparovHomotopy c d) : KasparovHomotopy c.toKasparovCycle d.toKasparovCycle :=
  ⟨P.pathCycle.toKasparovCycle, P.start, P.finish⟩

def ContinuousKasparovHomotopy.pullbackGroup {c d : ContinuousKasparovCycle α₀ β₀}
    (P : ContinuousKasparovHomotopy c d) (q : G →* H) (hq : Continuous q) :
    ContinuousKasparovHomotopy (c.pullbackGroup q hq) (d.pullbackGroup q hq) where
  pathCycle := P.pathCycle.pullbackGroupAs q hq _ fun _ _ => ContinuousMap.ext fun _ => rfl
  start := P.start.pullbackGroup q
  finish := P.finish.pullbackGroup q

end ContinuousHomotopies

end Analytic
end Bost
