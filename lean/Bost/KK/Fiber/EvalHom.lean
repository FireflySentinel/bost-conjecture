module

public import Bost.KK.Relations
public import Bost.LocallyCompact.KasparovCycle
public import Definitions.Analytic.KasparovHomotopy

@[expose] public noncomputable section
open ContinuousLinearMap
open scoped unitInterval

namespace Bost.KK.Fiber

open Analytic

variable {𝕜 : Type} [RCLike 𝕜] {B : Type*} [NonUnitalNormedRing B] [StarRing B] [CStarRing B]
  [NormedSpace 𝕜 B] [StarModule 𝕜 B]

def evalCoefficientHom (t : I) : C(I, B) →⋆ₙₐ[𝕜] B where
  toFun b := b t
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_smul' _ _ := rfl
  map_star' _ := rfl

variable {G C : Type*} [Group G] [TopologicalSpace G]
  [NonUnitalNormedRing C] [StarRing C] [CStarRing C] [NormedSpace 𝕜 C] [StarModule 𝕜 C]
  {β : IsometricAction 𝕜 G B} {γ : IsometricAction 𝕜 G C}

def evalPullback (d : ContinuousKasparovCycle β γ) (t : I) :
    ContinuousKasparovCycle (sectionAction (J := I) β) γ where
  toKasparovCycle := d.toKasparovCycle.pullback (evalCoefficientHom t) (fun f => f.norm_coe_le_norm t)
    (fun _ _ => rfl)
  continuous_domain := by
    let : β.StronglyContinuous := d.continuous_domain
    refine ⟨fun b => ?_⟩
    let f : C(G × I, B) := ⟨fun z => β z.1 (b z.2),
      β.continuous_uncurry.comp (continuous_fst.prodMk (b.continuous.comp continuous_snd))⟩
    exact f.curry.continuous
  continuous_codomain := d.continuous_codomain
  continuous_module := d.continuous_module
  continuous_equivariance_defect a := d.continuous_equivariance_defect (a t)

end Bost.KK.Fiber
