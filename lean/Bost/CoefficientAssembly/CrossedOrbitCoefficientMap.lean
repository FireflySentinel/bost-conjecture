module

public import Bost.CoefficientAssembly.CrossedOrbit
public import Bost.CoefficientAssembly.CrossedCoefficientMap

@[expose] public section

noncomputable section
open scoped Classical Topology
open Topology Bost.Spec Bost.TopK

namespace Bost.CoefficientAssembly

variable {𝕜 : Type} [RCLike 𝕜] {G A D : Type*} [Group G]
    [NormedRing A] [NormedAlgebra 𝕜 A] [CompleteSpace A]
    [NormedRing D] [NormedAlgebra 𝕜 D] [CompleteSpace D]
    {α : IsometricAction 𝕜 G A} {β : IsometricAction 𝕜 G D}
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [MulAction G X] [MulAction G Y]
    {ι : Type} [Fintype ι] [DecidableEq ι]

variable (f : CrossedProduct α →A[𝕜] CrossedProduct β)
    (hf : ∀ a g, a g = 0 → f a g = 0)

def crossedOrbitCoefficientMap :
    CrossedOrbitCoend α X ι → CrossedOrbitCoend β X ι :=
  Quot.map (fun x : CrossedOrbitRaw α X ι => ⟨x.1, x.2.1, crossedPositionedMap f hf x.2.2⟩) (by
    intro x y h
    cases h with
    | bal a w p => exact CrossedOrbitRel.bal a w (crossedPositionedMap f hf p)
    | pt x y hx hy =>
      exact CrossedOrbitRel.pt _ _
        ((congrArg (onProj f) hx).trans (onProj_ref f))
        ((congrArg (onProj f) hy).trans (onProj_ref f)))

theorem continuous_crossedOrbitCoefficientMap :
    Continuous (crossedOrbitCoefficientMap (X := X) (ι := ι) f hf) := by
  apply isQuotientMap_quot_mk.continuous_iff.mpr
  apply continuous_quot_mk.comp
  apply continuous_sigma_iff.mpr
  intro T
  exact continuous_sigmaMk.comp
    (continuous_fst.prodMk ((continuous_crossedPositionedMap f hf).comp continuous_snd))

theorem crossedOrbitEval_coefficientMap (p : CrossedOrbitCoend α X ι) :
    crossedOrbitEval (crossedOrbitCoefficientMap f hf p) =
      crossedProjectionMap f hf (crossedOrbitEval p) :=
  Quot.inductionOn p fun _ => rfl

theorem crossedOrbitMap_coefficientMap (k : X → Y) (hk : ∀ (g : G) x, k (g • x) = g • k x)
    (p : CrossedOrbitCoend α X ι) :
    crossedOrbitMap k hk (crossedOrbitCoefficientMap f hf p) =
      crossedOrbitCoefficientMap f hf (crossedOrbitMap k hk p) :=
  Quot.inductionOn p fun _ => rfl

end Bost.CoefficientAssembly
