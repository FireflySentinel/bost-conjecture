module
public import Bost.Criterion.Haar.Plain
public import Bost.Analytic.HilbertModuleComplete
@[expose] public noncomputable section
open ContinuousLinearMap MeasureTheory MeasureTheory.Measure
namespace Bost.Criterion.Haar
open KK Statement Analytic LocallyCompact Universal
universe u v
variable {G : Type v} [Group G] [TopologicalSpace G]
  (V : GHilbertSpace ℂ G) (X : Obj.{u} ℂ G)
set_option backward.isDefEq.respectTransparency true
local notation "B" => X.alg.carrier
local notation "M" => hilb (𝕜 := ℂ) B V.H
local notation "E" => stabilizationModule V X
local notation "K" => compact E
@[instance_reducible] def compactCStarOfModule (Y : EquivariantHilbertModule X.alg.action) :
    NonUnitalCStarAlgebra (compact Y) := by
  letI : IsClosed ((compact Y) : Set Y.hilbert.adjointable) :=
    Y.hilbert.isClosed_compactOperators.preimage continuous_subtype_val
  exact NonUnitalStarSubalgebra.nonUnitalCStarAlgebra (compact Y)

instance compactCStar : NonUnitalCStarAlgebra K := compactCStarOfModule X E

instance plainAction_preservesStar : (plainAction V X).PreservesStar where
  map_star g a := by
    apply Subtype.ext
    change (stabilizationModule (trivialV V) X).translate g (star a.val) =
      star ((stabilizationModule (trivialV V) X).translate g a.val)
    exact Subtype.ext (((stabilizationModule (trivialV V) X).translate_isAdjoint g
      ((M).isAdjoint_star a.val)).unique ((M).isAdjoint_star ((stabilizationModule (trivialV V) X).translate g a.val)))


end Bost.Criterion.Haar
