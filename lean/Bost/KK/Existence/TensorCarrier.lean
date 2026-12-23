module

public import Bost.KK.Existence.TensorRepresentation
public import Bost.KK.Existence.TensorConnectionEquivariance
public import Bost.KK.Relations
public import Bost.KK.Uniqueness.Module
public import Bost.LocallyCompact.KasparovAveraging

@[expose] public noncomputable section

namespace Bost.Analytic.KasparovCycle

open Bost.KK.Uniqueness Bost.Statement ContinuousLinearMap

variable {𝕜 : Type} [RCLike 𝕜] {G A B C : Type*} [Group G]
  [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [StarRing A] [CStarRing A] [StarModule 𝕜 A]
  [NonUnitalNormedRing B] [NormedSpace 𝕜 B] [StarRing B] [CStarRing B] [StarModule 𝕜 B]
  [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)]
  [NonUnitalNormedRing C] [NormedSpace 𝕜 C] [StarRing C] [CStarRing C] [StarModule 𝕜 C]
  [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C] [CompleteSpace C] [Fact (IsCStar 𝕜 C)]
  {α : IsometricAction 𝕜 G A} {β : IsometricAction 𝕜 G B} {γ : IsometricAction 𝕜 G C}
  (c : KasparovCycle β γ) (d : KasparovCycle α β) (e : KasparovCycle α γ)

local notation "M₀" => d.E.hilbert
local notation "N" => c.E.hilbert
local notation "H" => c.tensorHilbert (M₀)
local notation "E" => c.tensorEquivariant d.E
local notation "W" => e.E.hilbert
local notation "X" => c.generalTensorCreation (M₀)
local notation "Γ" => c.tensorGrading (M₀) d.grading d.grading_star d.grading_square
local notation "π" => c.tensorRepresentation d
local notation "amp" => c.tensorAmpHom (M₀)

variable (Y : d.E.hilbert.V →L[𝕜] (c.E.hilbert.V →L[𝕜] e.E.hilbert.V))


def tensorCarrierEquiv (hY : ProductWith d c e Y) : (H).V ≃ₗᵢ[𝕜] (W).V :=
  spanEquiv (H) (W) (fun p : (M₀).V × (N).V => (X) p.1 p.2) (fun p => Y p.1 p.2)
    (c.generalTensorCreation_dense (M₀)) hY.2.1 (fun p q =>
      (hY.1 p.1 q.1 p.2 q.2).trans (c.generalTensorCreation_inner (M₀) p.1 q.1 p.2 q.2).symm)

variable (hY : ProductWith d c e Y)

local notation "U" => c.tensorCarrierEquiv d e Y hY

omit [CStarRing A] [StarModule 𝕜 A] in
theorem tensorCarrierEquiv_apply (x : (M₀).V) (y : (N).V) : (U) ((X) x y) = Y x y :=
  spanEquiv_apply _ _ _ _ _ _ _ (x,y)

omit [CStarRing A] [StarModule 𝕜 A] in
theorem tensorCarrierEquiv_inner (x y : (H).V) :
    (W).inner ((U) x) ((U) y) = (H).inner x y :=
  spanEquiv_inner _ _ _ _ _ _ _ x y

omit [CStarRing A] [StarModule 𝕜 A] in
theorem tensorCarrierEquiv_intertwines {S : (H).V →L[𝕜] (H).V} {R : (W).V →L[𝕜] (W).V}
    (h : ∀ x y, (U) (S ((X) x y)) = R (Y x y)) (z : (H).V) :
    (U) (S z) = R ((U) z) := by
  let L := (U).toLinearIsometry.toContinuousLinearMap
  have he : L.comp S = R.comp L := by
    apply ContinuousLinearMap.ext_on (c.generalTensorCreation_dense (M₀))
    rintro _ ⟨⟨x,y⟩,rfl⟩
    change (U) (S ((X) x y)) = R ((U) ((X) x y))
    rw [c.tensorCarrierEquiv_apply d e Y hY]
    exact h x y
  exact DFunLike.congr_fun he z

omit [CStarRing A] [StarModule 𝕜 A] in
theorem tensorCarrierEquiv_repr (a : A) (z : (H).V) :
    (U) ((π) a z) = e.representation a ((U) z) :=
  c.tensorCarrierEquiv_intertwines d e Y hY (fun x y => by
    rw [c.tensorRepresentation_creation d,c.tensorCarrierEquiv_apply d e Y hY,hY.2.2.1]) z

omit [CStarRing A] [StarModule 𝕜 A] in
theorem tensorCarrierEquiv_grade (z : (H).V) :
    (U) ((Γ).val z) = e.grading.val ((U) z) :=
  c.tensorCarrierEquiv_intertwines d e Y hY (fun x y => by
    rw [c.tensorGrading_creation,c.tensorCarrierEquiv_apply d e Y hY,hY.2.2.2.1]) z

omit [CStarRing A] [StarModule 𝕜 A] in
theorem tensorCarrierEquiv_act (g : G) (z : (H).V) :
    (U) ((E).act g z) = e.E.act g ((U) z) :=
  c.tensorCarrierEquiv_intertwines d e Y hY
    (S := ((E).act g).toLinearIsometry.toContinuousLinearMap)
    (R := (e.E.act g).toLinearIsometry.toContinuousLinearMap) (fun x y => by
      change (U) ((E).act g ((X) x y)) = e.E.act g (Y x y)
      rw [c.tensorEquivariant_creation,c.tensorCarrierEquiv_apply d e Y hY,hY.2.2.2.2.1]) z

omit [CStarRing A] [StarModule 𝕜 A] in
theorem tensorCarrierEquiv_amp (P : (W).adjointable)
    (hP : ∀ x y, P.val (Y x y)=Y (d.operator.val x) y) :
    conjAdj (U) (c.tensorCarrierEquiv_inner d e Y hY) P=(amp) d.operator := by
  apply Eq.symm
  apply Subtype.ext
  apply eq_conjL_of_comm
  exact c.tensorCarrierEquiv_intertwines d e Y hY (fun x y => by
    rw [c.tensorAmpHom_creation,c.tensorCarrierEquiv_apply d e Y hY,hP])

omit [CStarRing A] [StarModule 𝕜 A] in
theorem tensorCarrierEquiv_connection (S : (W).adjointable)
    (hS : ∀ x, (Y x).comp c.operator.val-S.val.comp (Y (d.grading.val x)) ∈
      (N).mixedCompactOperators (W)) :
    c.GeneralTensorConnection d (conjAdj (U) (c.tensorCarrierEquiv_inner d e Y hY) S) := by
  intro x
  let L := (U).symm.toLinearIsometry.toContinuousLinearMap
  have hL (z : (W).V) (a : C) : L ((W).right a z)=(H).right a (L z) :=
    right_of_inner_symm (U) (c.tensorCarrierEquiv_inner d e Y hY) z a
  have h := comp_mem_mixedCompact L hL (hS (d.grading.val x))
  have hgr : d.grading.val (d.grading.val x)=x :=
    congrArg (fun F : (M₀).adjointable => F.val x) d.grading_square
  rw [hgr] at h
  have he : (conjAdj (U) (c.tensorCarrierEquiv_inner d e Y hY) S).val.comp ((X) x)-
      ((X) (d.grading.val x)).comp c.operator.val =
      -(L.comp ((Y (d.grading.val x)).comp c.operator.val-S.val.comp (Y x))) := by
    ext z
    change (U).symm (S.val ((U) ((X) x z)))-(X) (d.grading.val x) (c.operator.val z) =
      -(L (Y (d.grading.val x) (c.operator.val z)-S.val (Y x z)))
    rw [c.tensorCarrierEquiv_apply d e Y hY,map_sub,neg_sub]
    change (U).symm (S.val (Y x z))-(X) (d.grading.val x) (c.operator.val z) =
      (U).symm (S.val (Y x z))-(U).symm (Y (d.grading.val x) (c.operator.val z))
    rw [← c.tensorCarrierEquiv_apply d e Y hY (d.grading.val x) (c.operator.val z),(U).symm_apply_apply]
  rw [he]
  exact ((N).mixedCompactOperators (H)).neg_mem h

omit [CStarRing A] [StarModule 𝕜 A] in
theorem tensorCarrierEquiv_translate (g : G) (S : (W).V →L[𝕜] (W).V) :
    (E).translateMap g (conjL (U) S) = conjL (U) (e.E.translateMap g S) := by
  ext x
  change (E).act g ((U).symm (S ((U) ((E).act g⁻¹ x)))) = (U).symm (e.E.act g (S (e.E.act g⁻¹ ((U) x))))
  apply (U).injective
  rw [c.tensorCarrierEquiv_act d e Y hY,(U).apply_symm_apply,c.tensorCarrierEquiv_act d e Y hY,(U).apply_symm_apply]

omit [CStarRing A] [StarModule 𝕜 A] in
theorem tensorCarrierEquiv_translate_symm (g : G) (S : (H).V →L[𝕜] (H).V) :
    e.E.translateMap g (conjL ((U).symm) S) = conjL ((U).symm) ((E).translateMap g S) := by
  have h (x : (W).V) : (U).symm (e.E.act g⁻¹ x) = (E).act g⁻¹ ((U).symm x) := by
    apply (U).injective
    rw [(U).apply_symm_apply,c.tensorCarrierEquiv_act d e Y hY,(U).apply_symm_apply]
  ext x
  change e.E.act g ((U) (S ((U).symm (e.E.act g⁻¹ x)))) = (U) ((E).act g (S ((E).act g⁻¹ ((U).symm x))))
  rw [h,c.tensorCarrierEquiv_act d e Y hY]

omit [CStarRing A] [StarModule 𝕜 A] in
theorem tensorCarrierEquiv_repr_symm (a : A) :
    e.representation a = conjL ((U).symm) ((π) a) := by
  ext x
  change e.representation a x=(U) ((π) a ((U).symm x))
  rw [c.tensorCarrierEquiv_repr d e Y hY,(U).apply_symm_apply]

omit [CStarRing A] [StarModule 𝕜 A] in
theorem tensorCarrierEquiv_inner_symm (x y : (W).V) :
    (H).inner ((U).symm x) ((U).symm y)=(W).inner x y := by
  rw [← c.tensorCarrierEquiv_inner d e Y hY,(U).apply_symm_apply,(U).apply_symm_apply]

omit [CStarRing A] [StarModule 𝕜 A] in
theorem tensorCarrierEquiv_repr_pull (a : A) :
    (π) a = conjL (U) (e.representation a) :=
  eq_conjL_of_comm (U) (c.tensorCarrierEquiv_repr d e Y hY a)

omit [CStarRing A] [StarModule 𝕜 A] in
theorem tensorCarrierEquiv_grade_pull :
    (Γ) = conjAdj (U) (c.tensorCarrierEquiv_inner d e Y hY) e.grading :=
  Subtype.ext (eq_conjL_of_comm (U) (c.tensorCarrierEquiv_grade d e Y hY))

omit [CStarRing A] [StarModule 𝕜 A] in
theorem tensorCarrierEquiv_grade_push :
    e.grading = conjAdj ((U).symm) (c.tensorCarrierEquiv_inner_symm d e Y hY) (Γ) := by
  apply Subtype.ext
  ext x
  change e.grading.val x=(U) ((Γ).val ((U).symm x))
  rw [c.tensorCarrierEquiv_grade d e Y hY,(U).apply_symm_apply]

omit [CStarRing A] [StarModule 𝕜 A] in
theorem tensorCarrier_positive_pull (S R : (W).adjointable) (a : A)
    (h : ∃ k ∈ (W).compactOperators, IsPositiveOperator (M := (W))
      (e.representation a*(S.val*R.val+R.val*S.val)*e.representation (star a)+k)) :
    let V := conjAdj (U) (c.tensorCarrierEquiv_inner d e Y hY) S
    let L := conjAdj (U) (c.tensorCarrierEquiv_inner d e Y hY) R
    ∃ k ∈ (H).compactOperators, IsPositiveOperator (M := (H))
      ((π) a*(V.val*L.val+L.val*V.val)*(π) (star a)+k) := by
  obtain ⟨k,hk,hP⟩ := h
  refine ⟨conjL (U) k,conjL_mem_compact (U) (c.tensorCarrierEquiv_inner d e Y hY) hk,?_⟩
  change IsPositiveOperator (M := (H)) ((π) a*(conjL (U) S.val*conjL (U) R.val+
    conjL (U) R.val*conjL (U) S.val)*(π) (star a)+conjL (U) k)
  rw [c.tensorCarrierEquiv_repr_pull d e Y hY a,c.tensorCarrierEquiv_repr_pull d e Y hY (star a),
    ← conjL_mul,← conjL_mul,← map_add,← conjL_mul,← conjL_mul,← map_add]
  exact conjL_isPositive (U) (c.tensorCarrierEquiv_inner d e Y hY) hP

omit [CStarRing A] [StarModule 𝕜 A] in
theorem tensorCarrier_positive_push (S R : (H).adjointable) (a : A)
    (h : ∃ k ∈ (H).compactOperators, IsPositiveOperator (M := (H))
      ((π) a*(S.val*R.val+R.val*S.val)*(π) (star a)+k)) :
    let V := conjAdj ((U).symm) (c.tensorCarrierEquiv_inner_symm d e Y hY) S
    let L := conjAdj ((U).symm) (c.tensorCarrierEquiv_inner_symm d e Y hY) R
    ∃ k ∈ (W).compactOperators, IsPositiveOperator (M := (W))
      (e.representation a*(V.val*L.val+L.val*V.val)*e.representation (star a)+k) := by
  obtain ⟨k,hk,hP⟩ := h
  refine ⟨conjL ((U).symm) k,conjL_mem_compact ((U).symm) (c.tensorCarrierEquiv_inner_symm d e Y hY) hk,?_⟩
  change IsPositiveOperator (M := (W)) (e.representation a*(conjL ((U).symm) S.val*conjL ((U).symm) R.val+
    conjL ((U).symm) R.val*conjL ((U).symm) S.val)*e.representation (star a)+conjL ((U).symm) k)
  rw [c.tensorCarrierEquiv_repr_symm d e Y hY a,c.tensorCarrierEquiv_repr_symm d e Y hY (star a),
    ← conjL_mul,← conjL_mul,← map_add,← conjL_mul,← conjL_mul,← map_add]
  exact conjL_isPositive ((U).symm) (c.tensorCarrierEquiv_inner_symm d e Y hY) hP

omit [CStarRing A] [StarModule 𝕜 A] in
theorem tensorCarrier_conj_symm (S : (W).adjointable) :
    conjAdj ((U).symm) (c.tensorCarrierEquiv_inner_symm d e Y hY)
      (conjAdj (U) (c.tensorCarrierEquiv_inner d e Y hY) S) = S := by
  apply Subtype.ext
  ext x
  change (U) ((U).symm (S.val ((U) ((U).symm x))))=S.val x
  rw [(U).apply_symm_apply,(U).apply_symm_apply]

omit [CStarRing A] [StarModule 𝕜 A] in
theorem tensorCarrier_commutator_pull (S : (W).adjointable) (a : A)
    (h : (S.val*e.representation a-e.representation a*S.val) ∈ (W).compactOperators) :
    let V := conjAdj (U) (c.tensorCarrierEquiv_inner d e Y hY) S
    (V.val*(π) a-(π) a*V.val) ∈ (H).compactOperators := by
  change (conjL (U) S.val*(π) a-(π) a*conjL (U) S.val) ∈ (H).compactOperators
  rw [c.tensorCarrierEquiv_repr_pull d e Y hY,← conjL_mul,← conjL_mul,← map_sub]
  exact conjL_mem_compact (U) (c.tensorCarrierEquiv_inner d e Y hY) h

omit [CStarRing A] [StarModule 𝕜 A] in
theorem tensorCarrier_admissible_push (S : (H).adjointable) (hs : star S=S)
    (hO : (Γ)*S=-(S*(Γ)))
    (hC : ∀ a, (S.val*(π) a-(π) a*S.val) ∈ (H).compactOperators)
    (hSq : ∀ a, (S.val*S.val-1)*(π) a ∈ (H).compactOperators)
    (hE : ∀ g a, ((E).translateMap g S.val-S.val)*(π) a ∈ (H).compactOperators) :
    e.admissibleOperator (conjAdj ((U).symm) (c.tensorCarrierEquiv_inner_symm d e Y hY) S) := by
  let hU := c.tensorCarrierEquiv_inner_symm d e Y hY
  let L := conjAdj ((U).symm) hU S
  have hL : star L=L := by dsimp only [L]; rw [star_conjAdj,hs]
  have hΓ := c.tensorCarrierEquiv_grade_push d e Y hY
  have hπ := c.tensorCarrierEquiv_repr_symm d e Y hY
  refine ⟨?_,?_,?_,?_,?_⟩
  · change e.grading*L=-(L*e.grading)
    rw [hΓ]
    simpa only [conjAdj_mul,conjAdj_neg] using congrArg (conjAdj ((U).symm) hU) hO
  · intro a
    change (conjL ((U).symm) S.val*e.representation a-e.representation a*conjL ((U).symm) S.val) ∈ _
    rw [hπ,← conjL_mul,← conjL_mul,← map_sub]
    exact conjL_mem_compact ((U).symm) hU (hC a)
  · intro a
    change (conjL ((U).symm) S.val*conjL ((U).symm) S.val-1)*e.representation a ∈ _
    rw [hπ,← conjL_mul,← conjL_one ((U).symm),← map_sub,← conjL_mul]
    exact conjL_mem_compact ((U).symm) hU (hSq a)
  · intro a
    change (L.val-(star L).val)*e.representation a ∈ _
    rw [hL,sub_self,zero_mul]
    exact (W).compactOperators.zero_mem
  · intro g a
    change (e.E.translateMap g (conjL ((U).symm) S.val)-conjL ((U).symm) S.val)*e.representation a ∈ _
    rw [c.tensorCarrierEquiv_translate_symm d e Y hY,hπ,← map_sub,← conjL_mul]
    exact conjL_mem_compact ((U).symm) hU (hE g a)

open MeasureTheory MeasureTheory.Measure

variable [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [c.E.StronglyContinuous] [d.E.StronglyContinuous] [e.E.StronglyContinuous]

local instance carrierRealW : NormedSpace ℝ (W).V := NormedSpace.restrictScalars ℝ 𝕜 _
local instance carrierTowerW : IsScalarTower ℝ 𝕜 (W).V := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
local instance carrierRealH : NormedSpace ℝ (H).V := NormedSpace.restrictScalars ℝ 𝕜 _
local instance carrierTowerH : IsScalarTower ℝ 𝕜 (H).V := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
local instance carrierRealC : NormedSpace ℝ C := NormedSpace.restrictScalars ℝ 𝕜 _
local instance carrierTowerC : IsScalarTower ℝ 𝕜 C := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)

omit [CStarRing A] [StarModule 𝕜 A] in
theorem tensorCarrierEquiv_average (μ : Measure G) [IsMulLeftInvariant μ] [IsLocallyFiniteMeasure μ] [μ.InnerRegularCompactLTTop]
    (S : (W).adjointable) (b : Lp ℝ 1 μ) :
    conjAdj (U) (c.tensorCarrierEquiv_inner d e Y hY) (e.E.averageAdjointableL1 μ S b) =
      (E).averageAdjointableL1 μ (conjAdj (U) (c.tensorCarrierEquiv_inner d e Y hY) S) b := by
  apply Subtype.ext
  ext x
  let L := (U).symm.toLinearIsometry.toContinuousLinearMap
  let z := (U) x
  change L (∫ g, b g • e.E.translateMap g S.val z ∂μ) =
    ∫ g, b g • (E).translateMap g (conjL (U) S.val) x ∂μ
  rw [← L.integral_comp_comm (e.E.integrable_weighted_orbit μ S.val (L1.integrable_coeFn b) z)]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun g => by
    change L (b g • e.E.translateMap g S.val z) = b g • (E).translateMap g (conjL (U) S.val) x
    calc
      _ = b g • L (e.E.translateMap g S.val z) := (L.restrictScalars ℝ).map_smul _ _
      _ = _ := by rw [c.tensorCarrierEquiv_translate d e Y hY]; rfl

end Bost.Analytic.KasparovCycle
