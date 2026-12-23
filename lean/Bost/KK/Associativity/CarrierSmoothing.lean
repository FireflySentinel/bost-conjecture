module

public import Bost.KK.Associativity.CarrierEquiv
public import Bost.KK.Existence.TensorAveraging

@[expose] public noncomputable section

namespace Bost.KK.Associativity

open Bost.Analytic Bost.KK.Uniqueness Bost.Statement Bost.KK.Existence
  ContinuousLinearMap MeasureTheory MeasureTheory.Measure TopologicalSpace

set_option Elab.async false

variable {𝕜 : Type} [RCLike 𝕜] {G A B C : Type*} [Group G]
  [NonUnitalNormedRing A] [StarRing A] [CStarRing A] [NormedSpace 𝕜 A] [StarModule 𝕜 A]
  [NonUnitalNormedRing B] [StarRing B] [CStarRing B] [NormedSpace 𝕜 B] [StarModule 𝕜 B]
  [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)]
  [NonUnitalNormedRing C] [StarRing C] [CStarRing C] [NormedSpace 𝕜 C] [StarModule 𝕜 C]
  [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C] [CompleteSpace C] [Fact (IsCStar 𝕜 C)]
  {α : IsometricAction 𝕜 G A} {β : IsometricAction 𝕜 G B} {γ : IsometricAction 𝕜 G C}

section Carrier

variable {x : KasparovCycle α β} {y : KasparovCycle β γ} {z : KasparovCycle α γ}
  {T : x.E.hilbert.V →L[𝕜] (y.E.hilbert.V →L[𝕜] z.E.hilbert.V)}
  (hI : ∀ e e' η η', z.E.hilbert.inner (T e η) (T e' η') =
    y.E.hilbert.inner η (y.representation (x.E.hilbert.inner e e') η'))
  (hD : Dense (Submodule.span 𝕜 (Set.range fun p : x.E.hilbert.V × y.E.hilbert.V => T p.1 p.2) : Set z.E.hilbert.V))

local notation "U" => carrierEquivOfInner hI hD
local notation "J" => y.generalTensorCreation x.E.hilbert
local notation "H" => y.tensorHilbert x.E.hilbert
local notation "N" => y.E.hilbert
local notation "W" => z.E.hilbert
local notation "E" => y.tensorEquivariant x.E

omit [CStarRing A] [StarModule 𝕜 A] in
include hI hD in
theorem creation_comp_locally_compact (D : (N).V →L[𝕜] (N).V)
    (hDloc : ∀ b, y.representation b*D ∈ (N).compactOperators) (u : x.E.hilbert.V) :
    (T u).comp D ∈ (N).mixedCompactOperators W := by
  let L := (U).toLinearIsometry.toContinuousLinearMap
  have hL (v : (H).V) (a : C) : L ((H).right a v)=(W).right a (L v) :=
    right_of_inner (U) (carrierEquivOfInner_inner hI hD) v a
  have h := comp_mem_mixedCompact L hL (y.generalTensorCreation_comp_localCompact x.E.hilbert x.countablyGenerated D hDloc u)
  have he : L.comp ((J u).comp D)=(T u).comp D := by
    ext v
    exact carrierEquivOfInner_apply hI hD u (D v)
  rwa [he] at h

omit [CStarRing A] [StarModule 𝕜 A] in
theorem carrierConnection_push (Q : (W).adjointable)
    (hQ : y.GeneralTensorConnection x (conjAdj (U) (carrierEquivOfInner_inner hI hD) Q)) :
    ∀ u, (T u).comp y.operator.val-Q.val.comp (T (x.grading.val u)) ∈ (N).mixedCompactOperators W := by
  intro u
  let L := (U).toLinearIsometry.toContinuousLinearMap
  have hL (v : (H).V) (a : C) : L ((H).right a v)=(W).right a (L v) :=
    right_of_inner (U) (carrierEquivOfInner_inner hI hD) v a
  have h := comp_mem_mixedCompact L hL (hQ (x.grading.val u))
  have hgr : x.grading.val (x.grading.val u)=u :=
    congrArg (fun P : x.E.hilbert.adjointable => P.val u) x.grading_square
  have he : L.comp ((conjAdj (U) (carrierEquivOfInner_inner hI hD) Q).val.comp (J (x.grading.val u))-
      (J (x.grading.val (x.grading.val u))).comp y.operator.val) =
      Q.val.comp (T (x.grading.val u))-(T u).comp y.operator.val := by
    ext v
    change (U) ((U).symm (Q.val ((U) ((J (x.grading.val u)) v)))-J (x.grading.val (x.grading.val u)) (y.operator.val v)) = _
    rw [map_sub,(U).apply_symm_apply,carrierEquivOfInner_apply hI hD,hgr,carrierEquivOfInner_apply hI hD]; rfl
  change L.comp ((conjAdj (U) (carrierEquivOfInner_inner hI hD) Q).val.comp (J (x.grading.val u))-
      (J (x.grading.val (x.grading.val u))).comp y.operator.val) ∈ (N).mixedCompactOperators W at h
  rw [he] at h
  rw [← neg_sub]
  exact ((N).mixedCompactOperators W).neg_mem h

variable (hAct : ∀ g u v, z.E.act g (T u v) = T (x.E.act g u) (y.E.act g v))

omit [CStarRing A] [StarModule 𝕜 A] in
include hAct in
theorem carrierOfInner_act (g : G) (v : (H).V) :
    (U) ((E).act g v)=z.E.act g ((U) v) := by
  let L := (U).toLinearIsometry.toContinuousLinearMap
  have he : L.comp ((E).act g).toLinearIsometry.toContinuousLinearMap =
      (z.E.act g).toLinearIsometry.toContinuousLinearMap.comp L := by
    apply ContinuousLinearMap.ext_on (y.generalTensorCreation_dense x.E.hilbert)
    rintro _ ⟨⟨u,v⟩,rfl⟩
    change (U) ((E).act g (J u v))=z.E.act g ((U) (J u v))
    simp only [y.tensorEquivariant_creation,carrierEquivOfInner_apply hI hD,hAct]
  exact DFunLike.congr_fun he v

include hAct in
omit [CStarRing A] [StarModule 𝕜 A] in
theorem carrierOfInner_translate (g : G) (Q : (W).V →L[𝕜] (W).V) :
    (E).translateMap g (conjL (U) Q)=conjL (U) (z.E.translateMap g Q) := by
  ext v
  change (E).act g ((U).symm (Q ((U) ((E).act g⁻¹ v)))) = (U).symm (z.E.act g (Q (z.E.act g⁻¹ ((U) v))))
  apply (U).injective
  rw [carrierOfInner_act hI hD hAct,(U).apply_symm_apply,carrierOfInner_act hI hD hAct,(U).apply_symm_apply]

variable [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [x.E.StronglyContinuous] [y.E.StronglyContinuous] [z.E.StronglyContinuous]

local instance carrierSmoothRealW : NormedSpace ℝ (W).V := NormedSpace.restrictScalars ℝ 𝕜 _
local instance carrierSmoothTowerW : IsScalarTower ℝ 𝕜 (W).V := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
local instance carrierSmoothRealH : NormedSpace ℝ (H).V := NormedSpace.restrictScalars ℝ 𝕜 _
local instance carrierSmoothTowerH : IsScalarTower ℝ 𝕜 (H).V := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
local instance carrierSmoothRealC : NormedSpace ℝ C := NormedSpace.restrictScalars ℝ 𝕜 _
local instance carrierSmoothTowerC : IsScalarTower ℝ 𝕜 C := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)

include hAct in
omit [CStarRing A] [StarModule 𝕜 A] in
theorem carrierOfInner_average (μ : Measure G) [IsMulLeftInvariant μ] [IsLocallyFiniteMeasure μ] [μ.InnerRegularCompactLTTop]
    (Q : (W).adjointable) (b : Lp ℝ 1 μ) :
    conjAdj (U) (carrierEquivOfInner_inner hI hD) (z.E.averageAdjointableL1 μ Q b) =
      (E).averageAdjointableL1 μ (conjAdj (U) (carrierEquivOfInner_inner hI hD) Q) b := by
  apply Subtype.ext
  ext v
  let L := (U).symm.toLinearIsometry.toContinuousLinearMap
  let u := (U) v
  change L (∫ g, b g • z.E.translateMap g Q.val u ∂μ) =
    ∫ g, b g • (E).translateMap g (conjL (U) Q.val) v ∂μ
  rw [← L.integral_comp_comm (z.E.integrable_weighted_orbit μ Q.val (L1.integrable_coeFn b) u)]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun g => by
    change L (b g • z.E.translateMap g Q.val u) = b g • (E).translateMap g (conjL (U) Q.val) v
    calc
      _ = b g • L (z.E.translateMap g Q.val u) := (L.restrictScalars ℝ).map_smul _ _
      _ = _ := by rw [carrierOfInner_translate hI hD hAct]; rfl

end Carrier

end Bost.KK.Associativity
