module

public import Bost.Criterion.Gamma.CornerSourceIso
public import Bost.Criterion.Gamma.CornerComplete

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure Filter ContinuousLinearMap Set
open scoped ENNReal NNReal InnerProductSpace TensorProduct CStarAlgebra ComplexOrder

namespace Bost.Criterion.Gamma

open Analytic Statement LocallyCompact KK Haar OAI.WeakPureInfiniteness

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]

variable (D : Obj.{max u v} ℂ G)

omit [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G] [BorelSpace G]
  [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ] in
theorem sourceCorner_apply (K : Obj.{max u v} ℂ G)
    (σ' : K.alg.carrier →⋆ₙₐ[ℂ] (cornerHilbert μ D →L[ℂ] cornerHilbert μ D)) (m : EquivHom D K)
    (hsecond : ∀ (d : D.alg.carrier) (z : essentialHilbert D),
      σ' (m.toHom d) (cornerSecond μ D z) = cornerSecond μ D (essentialCoefficient D d z))
    (hfirst : ∀ (d : D.alg.carrier) (y : Lp (essentialHilbert D) 2 μ),
      σ' (m.toHom d) (cornerFirst μ D y) = 0)
    (a : D.alg.carrier) (w : cornerHilbert μ D) :
    σ' (m.toHom a) w =
      cornerSecond μ D (essentialCoefficient D a (adjoint (cornerSecond μ D) w)) :=
  (congrArg (σ' (m.toHom a)) (corner_complete μ D w)).symm.trans
    (((σ' (m.toHom a)).map_add _ _).trans
      ((congrArg₂ (· + ·) (hfirst _ _) (hsecond _ _)).trans (zero_add _)))

end Bost.Criterion.Gamma
