module
public import Bost.KK.BottTensorMixed
public import Bost.KK.Relations
@[expose] public section
noncomputable section
open ContinuousLinearMap
namespace Bost.KK.BottTensor
open Analytic Criterion.Universal
variable {𝕜 : Type} [RCLike 𝕜]
  (A : Type*) [NonUnitalNormedRing A] [StarRing A] [CStarRing A] [NormedSpace 𝕜 A]
  [StarModule 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
  [CompleteSpace A] [Fact (Bost.Statement.IsCStar 𝕜 A)] (H K : Type*) [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [NormedAddCommGroup K] [InnerProductSpace 𝕜 K] [CompleteSpace H] [CompleteSpace K]
  (M : HilbertModule 𝕜 A)
local notation "L" => HilbertTensor.hilb M H
local notation "L'" => HilbertTensor.hilb M K

set_option backward.isDefEq.respectTransparency false

theorem mixedAmp_connection (T U : H →L[𝕜] K) (D : H →L[𝕜] H) (F : K →L[𝕜] K)
    (S : M.adjointable) (hT : IsCompactOperator (T.comp D-F.comp U))
    (hS : S.val ∈ M.compactOperators) :
    ((mixedAmp H K A M T).comp (coeffAmp H A M S).val).comp (scalarAmpCLM' H A M D).val -
      (scalarAmpCLM' K A M F).val.comp ((mixedAmp H K A M U).comp (coeffAmp H A M S).val) ∈
      (L).mixedCompactOperators (L') := by
  have he : ((mixedAmp H K A M T).comp (coeffAmp H A M S).val).comp (scalarAmpCLM' H A M D).val -
      (scalarAmpCLM' K A M F).val.comp ((mixedAmp H K A M U).comp (coeffAmp H A M S).val) =
      (mixedAmp H K A M (T.comp D-F.comp U)).comp (coeffAmp H A M S).val := by
    apply mixedAmp_ext H K A M
    intro v a
    simp only [sub_apply,comp_apply,mixedAmp_tmul,coeffAmp_tmul,scalarAmpCLM'_tmul,map_sub]
  rw [he]
  exact mixedAmpCoeffAmpCompact H K A M _ hT S hS

end Bost.KK.BottTensor

namespace Bost.Analytic.KasparovCycle
variable {𝕜 G A B C : Type*} [RCLike 𝕜] [Group G]
  [NonUnitalNormedRing A] [StarRing A] [CStarRing A] [NormedSpace 𝕜 A]
  [NonUnitalNormedRing B] [StarRing B] [CStarRing B] [NormedSpace 𝕜 B] [StarModule 𝕜 B]
  [NonUnitalNormedRing C] [StarRing C] [CStarRing C] [NormedSpace 𝕜 C] [StarModule 𝕜 C]
  {α : IsometricAction 𝕜 G A} {β : IsometricAction 𝕜 G B} {γ : IsometricAction 𝕜 G C}
  (x : KasparovCycle α β) (y : KasparovCycle β γ) (z : KasparovCycle α γ)

def connectionMap (T : x.E.hilbert.V →L[𝕜] (y.E.hilbert.V →L[𝕜] z.E.hilbert.V)) :
    x.E.hilbert.V →L[𝕜] (y.E.hilbert.V →L[𝕜] z.E.hilbert.V) :=
  ((ContinuousLinearMap.compL 𝕜 y.E.hilbert.V y.E.hilbert.V z.E.hilbert.V).flip y.operator.val).comp T -
    (ContinuousLinearMap.compL 𝕜 y.E.hilbert.V z.E.hilbert.V z.E.hilbert.V z.operator.val).comp
      (T.comp x.grading.val)

omit [CStarRing A] in
theorem connectionMap_apply (T : x.E.hilbert.V →L[𝕜] (y.E.hilbert.V →L[𝕜] z.E.hilbert.V))
    (e : x.E.hilbert.V) :
    connectionMap x y z T e = (T e).comp y.operator.val-z.operator.val.comp (T (x.grading.val e)) := rfl

omit [CStarRing A] in
theorem connection_dense (T : x.E.hilbert.V →L[𝕜] (y.E.hilbert.V →L[𝕜] z.E.hilbert.V))
    (S : Set x.E.hilbert.V) (hS : Dense (Submodule.span 𝕜 S : Set x.E.hilbert.V))
    (hc : ∀ e ∈ S, connectionMap x y z T e ∈ y.E.hilbert.mixedCompactOperators z.E.hilbert) :
    ∀ e, connectionMap x y z T e ∈ y.E.hilbert.mixedCompactOperators z.E.hilbert := by
  intro e
  let K := y.E.hilbert.mixedCompactOperators z.E.hilbert
  have he : Submodule.span 𝕜 S ≤ K.comap (connectionMap x y z T).toLinearMap :=
    Submodule.span_le.mpr hc
  have hcK : IsClosed (K : Set (y.E.hilbert.V →L[𝕜] z.E.hilbert.V)) := by
    change IsClosed (↑((Submodule.span 𝕜 (Set.range fun p : z.E.hilbert.V × y.E.hilbert.V => y.E.hilbert.mixedRankOne z.E.hilbert p.1 p.2)).topologicalClosure) : Set (y.E.hilbert.V →L[𝕜] z.E.hilbert.V))
    exact Submodule.isClosed_topologicalClosure _
  have he' : (Submodule.span 𝕜 S : Set _) ⊆ (connectionMap x y z T) ⁻¹' (K : Set (y.E.hilbert.V →L[𝕜] z.E.hilbert.V)) := he
  exact closure_minimal he' (hcK.preimage (connectionMap x y z T).continuous) (hS e)

omit [CStarRing A] in
theorem lift_dense (T : x.E.hilbert.V →L[𝕜] (y.E.hilbert.V →L[𝕜] z.E.hilbert.V))
    (P : z.E.hilbert.adjointable) (S : Set x.E.hilbert.V)
    (hS : Dense (Submodule.span 𝕜 S : Set x.E.hilbert.V))
    (hc : ∀ e ∈ S, ∀ η, P.val (T e η) = T (x.operator.val e) η) :
    ∀ e η, P.val (T e η) = T (x.operator.val e) η := by
  let L := (ContinuousLinearMap.compL 𝕜 y.E.hilbert.V z.E.hilbert.V z.E.hilbert.V P.val).comp T
  let R := T.comp x.operator.val
  have hspan : Submodule.span 𝕜 S ≤ (L-R).ker := by
    apply Submodule.span_le.mpr
    intro e he
    change L e - R e = 0
    apply sub_eq_zero.mpr
    apply ContinuousLinearMap.ext
    exact hc e he
  intro e η
  have he := closure_minimal hspan (L-R).isClosed_ker (hS e)
  change L e - R e = 0 at he
  exact DFunLike.congr_fun (sub_eq_zero.mp he) η

end Bost.Analytic.KasparovCycle
