module

public import Bost.CrossedProduct.Subgroup
public import Bost.LocallyCompact.WeightedBanachDefects

@[expose] public section

noncomputable section
open Bost.Analytic Bost.Analytic.BanachPair

namespace Bost.LocallyCompact

variable {𝕜 G H A B : Type*} [RCLike 𝕜] [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
    [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [NonUnitalNormedRing B] [NormedSpace 𝕜 B]
    {α : IsometricAction 𝕜 H A} {β : IsometricAction 𝕜 H B} {L : ContinuousLength H}
    {E : BanachPair 𝕜 B}

namespace WeightedCovariantRepresentation

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace 𝕜 V]

def pullbackGroup (P : WeightedCovariantRepresentation α L V) (q : G →* H) (hq : Continuous q) :
    WeightedCovariantRepresentation (α.restrict q) (L.pullback q hq) V where
  action := P.action.pullback q hq
  representation := P.representation
  representation_bound := P.representation_bound
  covariant g := P.covariant (q g)

end WeightedCovariantRepresentation

namespace WeightedPairedCovariance

variable (P : WeightedPairedCovariance α β L E) (q : G →* H) (hq : Continuous q)

def pullbackGroup : WeightedPairedCovariance (α.restrict q) (β.restrict q) (L.pullback q hq) E where
  group := P.group.pullback q hq
  right := P.right.pullbackGroup q hq
  right_group := congrArg (fun A : WeightedAction (𝕜 := 𝕜) L E.Right => A.pullback q hq) P.right_group
  left := P.left
  left_bound := P.left_bound
  left_mul := P.left_mul
  left_covariance g := P.left_covariance (q g)
  module_operator := P.module_operator

@[simp] theorem pullbackGroup_sourceOperator (a : A) :
    (P.pullbackGroup q hq).sourceOperator a = P.sourceOperator a := rfl

theorem pullbackGroup_translate (g : G) (T : E.Operator) :
    (P.pullbackGroup q hq).group.translate g T = P.group.translate (q g) T :=
  P.group.translate_pullback q hq g T

theorem HasCompactDefects.pullbackGroup {T : E.Operator} (hT : P.HasCompactDefects T) :
    (P.pullbackGroup q hq).HasCompactDefects T where
  commutator a := hT.commutator a
  localizedConjugate g a := by
    rw [P.pullbackGroup_translate, P.pullbackGroup_sourceOperator]
    exact hT.localizedConjugate (q g) a
  continuous_localizedConjugate a := by
    simp only [P.pullbackGroup_translate, P.pullbackGroup_sourceOperator]
    exact (hT.continuous_localizedConjugate a).comp hq

end WeightedPairedCovariance
end Bost.LocallyCompact
