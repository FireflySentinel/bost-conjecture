module

public import Bost.Analytic.NonUnitalComparison
public import Bost.Analytic.RelativeProjectionKComparison
public import Bost.Analytic.DenseUnitizedProjectionK
public import Bost.LocallyCompact.HaarCompactProjectionLift
public import Bost.Analytic.NearbyProjectionHomotopy

@[expose] public section

noncomputable section
open Set WithLp MeasureTheory MeasureTheory.Measure Bost.Analytic Bost.Spec Bost.TopK Bost.Telescope
open scoped Classical unitInterval Topology.Homotopy Matrix.Norms.Operator

namespace Bost.LocallyCompact

set_option backward.isDefEq.respectTransparency false

variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜] [NeZero (BottData.d 𝕜)]
    {G A H : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [NormedSpace ℝ A] [CompleteSpace A]
    [IsScalarTower ℝ 𝕜 A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A]
    [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [StarRing A] [CStarRing A]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [NormedSpace ℝ H] [IsScalarTower ℝ 𝕜 H] [CompleteSpace H]
    (α : IsometricAction 𝕜 G A) [α.StronglyContinuous]
    (μ : Measure G) [IsProbabilityMeasure μ] [IsHaarMeasure μ] [μ.InnerRegularCompactLTTop] [μ.WeaklyRegular]
    (ρ : A →ₙₐ[𝕜] (H →L[𝕜] H)) (hρ : ∀ a, ‖ρ a‖ ≤ ‖a‖)
    (hstar : ∀ a, ρ (star a) = star (ρ a)) (hiso : ∀ a, ‖ρ a‖ = ‖a‖)

local notation "B" => HaarCrossedProduct α μ
local notation "Rᵣ" => reducedHaarSubalgebra α μ ρ hρ
local notation "V" => BanachUnitization 𝕜 B
local notation "W" => BanachUnitization 𝕜 Rᵣ

def compactHaarComparison : V →A[𝕜] W :=
  ⟨compactRegularUnitizedComparison α μ ρ hρ, continuous_compactRegularUnitizedComparison α μ ρ hρ⟩

local notation "f" => compactHaarComparison α μ ρ hρ

private theorem compactHaar_isClosed_cubeBoundary {N : Type} [Finite N] : IsClosed (Cube.boundary N) := by
  have h : Cube.boundary N = ⋃ i : N, (fun u : N → I => u i) ⁻¹' ({0, 1} : Set I) := by
    ext u
    simp [Cube.boundary]
  rw [h]
  exact isClosed_iUnion_of_finite fun i => (isClosed_singleton.union isClosed_singleton).preimage (continuous_apply i)

omit [BottData 𝕜] [NeZero (BottData.d 𝕜)] [T2Space G] [IsScalarTower ℝ 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [StarRing A] [CStarRing A] [IsProbabilityMeasure μ] [μ.WeaklyRegular] in
private theorem reference_regularIdealCoordinate {ι : Type} [Fintype ι] [DecidableEq ι] :
    regularIdealCoordinate α μ ρ hρ (reference W ι).val = 0 := by
  apply Matrix.ext
  rintro (i | i) (j | j) <;> simp [regularIdealCoordinate, reference, base, Matrix.one_apply]
  all_goals first | rfl | split <;> rfl

omit [BottData 𝕜] [NeZero (BottData.d 𝕜)] [T2Space G] [StarRing A] [CStarRing A] [μ.WeaklyRegular] in
private theorem compactUnitizedHaarMatrix_reference {ι : Type} [Fintype ι] [DecidableEq ι] :
    compactUnitizedHaarMatrix α μ (unitizedMatrixScalar (reference W ι).val) 0 = (reference V ι).val := by
  have hs : unitizedMatrixScalar (reference W ι).val = base ι 𝕜 := by
    apply Matrix.ext
    rintro (i | i) (j | j) <;> simp [unitizedMatrixScalar, RingHom.mapMatrix_apply, reference, base, Matrix.one_apply]
    all_goals rfl
  rw [hs]
  apply Matrix.ext
  rintro (i | i) (j | j) <;> apply ofLp_injective 1 <;>
    simp [compactUnitizedHaarMatrix_apply, reference, base, Matrix.one_apply,
      show compactHaarClass α μ (0 : C(G, A)) = 0 from map_zero (ContinuousMap.toLp 1 μ 𝕜)]
  all_goals first | rfl | split <;> rfl

omit [NeZero (BottData.d 𝕜)] in
include hstar hiso in
theorem exists_compactHaarTopKFamily {j : ℤ} {a : ℕ} (p : Family 𝕜 W j a) :
    ∃ q : Family 𝕜 V j a, GenLoop.Homotopic p (onFamily f q) := by
  let p₀ (z : axis 𝕜 j (a+1) → I) := (p z).val
  have hp : Continuous p₀ := p.val.continuous.subtype_val
  have hb (z : axis 𝕜 j (a+1) → I) (hz : z ∈ Cube.boundary _) :
      regularIdealCoordinate α μ ρ hρ (p₀ z) = 0 := by
    exact (congrArg (fun P : Proj W (Width 𝕜 a) => regularIdealCoordinate α μ ρ hρ P.val)
      (p.property z hz)).trans (reference_regularIdealCoordinate α μ ρ hρ)
  obtain ⟨q, H, hq, hqi, _, hqE, hH, hHi, hH₀, hH₁, hHE⟩ :=
    exists_compactHaarProjectionHomotopy α μ ρ hρ hstar hiso p₀ hp (fun z => (p z).property)
      compactHaar_isClosed_cubeBoundary hb
  let q' : Family 𝕜 V j a := ⟨⟨fun z => ⟨q z, hqi z⟩, hq.subtype_mk _⟩, fun z hz => Subtype.ext (by
    change q z = (reference V (Width 𝕜 a)).val
    refine (hqE z hz).trans ?_
    exact (congrArg (fun P : Proj W (Width 𝕜 a) => compactUnitizedHaarMatrix α μ
      (unitizedMatrixScalar P.val) 0) (p.property z hz)).trans
        (compactUnitizedHaarMatrix_reference α μ ρ hρ))⟩
  exact ⟨q', post_hom (fun z => ⟨H z, hHi z⟩) (hH.subtype_mk _)
    (fun z => Subtype.ext (hH₀ z)) (fun z => Subtype.ext (hH₁ z))
    (fun t z hz => Subtype.ext ((hHE z hz t).trans (congrArg Subtype.val (p.property z hz))))⟩

include hstar hiso in
theorem compactHaarComparison_topK_surjective (j : ℤ) :
    Function.Surjective (TopK.map (𝕜 := 𝕜) (A := V) (D := W) f j) := by
  intro x
  obtain ⟨a, p, hx⟩ := exists_family (𝕜 := 𝕜) (A := W) (j := j) x
  obtain ⟨q, h⟩ := exists_compactHaarTopKFamily α μ ρ hρ hstar hiso p
  have hc := map_classOf (𝕜 := 𝕜) (A := V) (D := W) (j := j) f q
  have hh := classOf_hom (𝕜 := 𝕜) (A := W) (j := j) (a := a) h
  exact ⟨classOf q, hc.trans (hh.symm.trans hx.symm)⟩

omit [BottData 𝕜] [NeZero (BottData.d 𝕜)] in
include hstar hiso in
theorem compactHaarComparison_hasRelativeProjectionLifts :
    HasRelativeProjectionLifts (E := V) (Q := W) f := by
  intro ι Z _ _ _ _ _ p hp hi E hE href ε hε
  have hzero (z : Z) (hz : z ∈ E) : regularIdealCoordinate α μ ρ hρ (p z) = 0 :=
    (congrArg (regularIdealCoordinate α μ ρ hρ) (href z hz)).trans
      (reference_regularIdealCoordinate α μ ρ hρ)
  obtain ⟨q, hq, hqi, _, hqE, hclose⟩ :=
    exists_compactHaarProjectionLift α μ ρ hρ hstar hiso p hp hi hE hzero hε
  refine ⟨q, hq, hqi, fun z hz => (hqE z hz).1.trans ?_, hclose⟩
  rw [href z hz]
  exact compactUnitizedHaarMatrix_reference α μ ρ hρ

omit [BottData 𝕜] [NeZero (BottData.d 𝕜)] in
include hstar hiso in
private theorem compactHaarComparison_reflectsMatrixUnits {ι : Type} [Fintype ι] [DecidableEq ι]
    (x : Matrix ι ι V) (hx : IsUnit (matrixAlgebraMap (A := V) (D := W) (f).toAlgHom x)) :
    IsUnit x := by
  change IsUnit ((compactRegularUnitizedComparison α μ ρ hρ).toRingHom.mapMatrix x) at hx
  exact (isUnit_matrix_unitizedHaar_of_regular α μ ρ hρ hstar hiso x).mp hx

variable [NeZero (BottData.c 𝕜)]

local notation "r" => regularHaarComparison α μ ρ hρ

include hstar hiso in
def compactHaarSandwichComparison : UnitizedSandwichComparison (E := B) (R := ↥Rᵣ) r where
  continuous := AddMonoidHomClass.continuous_of_bound r 1 fun a =>
    (norm_regularHaarComparison_le α μ ρ hρ a).trans_eq (one_mul _).symm
  denseRange := denseRange_regularHaarComparison α μ ρ hρ
  kernels := range (compactHaarClass α μ)
  denseKernels := ContinuousMap.toLp_denseRange (p := 1) A μ 𝕜 (by norm_num)
  sandwich := by
    rintro _ ⟨b, rfl⟩ _ ⟨c, rfl⟩
    refine ⟨‖b‖ * ‖c‖, mul_nonneg (norm_nonneg _) (norm_nonneg _), ?_⟩
    let P (x : B) := ‖compactHaarClass α μ b * (x * compactHaarClass α μ c)‖ ≤ ‖b‖ * ‖c‖ * ‖r x‖
    have hd : DenseRange (compactHaarClass α μ : C(G, A) → B) :=
      ContinuousMap.toLp_denseRange (p := 1) A μ 𝕜 (by norm_num)
    apply isClosed_property (p := P) hd
    · have hr : Continuous r := AddMonoidHomClass.continuous_of_bound r 1 fun a =>
        (norm_regularHaarComparison_le α μ ρ hρ a).trans_eq (one_mul _).symm
      exact isClosed_le
        (continuous_const.mul (continuous_id.mul continuous_const)).norm (continuous_const.mul hr.norm)
    · intro x
      let := compactHaarProbability_isInvInvariant μ
      have h := compactHaarClass_sandwich_norm_le α μ ρ hρ hstar hiso b x c
      change ‖compactHaarClass α μ b * (compactHaarClass α μ x * compactHaarClass α μ c)‖ ≤
        ‖b‖ * ‖r (compactHaarClass α μ x)‖ * ‖c‖ at h
      exact h.trans_eq (by dsimp [P]; ring)
  relativeLifts := compactHaarComparison_hasRelativeProjectionLifts α μ ρ hρ hstar hiso

include hstar hiso in
omit [BottData 𝕜] [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)] in
theorem compactHaarComparison_eq_unitized :
    f = unitizedComparisonContinuous r (compactHaarSandwichComparison α μ ρ hρ hstar hiso).continuous :=
  ContinuousAlgHom.ext fun _ => rfl

omit [NeZero (BottData.c 𝕜)] in
include hstar hiso in
theorem compactHaarComparison_topK_bijective (j : ℤ) :
    type_of% ((compactHaarSandwichComparison α μ ρ hρ hstar hiso).topK_bijective j) :=
  (compactHaarSandwichComparison α μ ρ hρ hstar hiso).topK_bijective j

omit [NeZero (BottData.c 𝕜)] in
include hstar hiso in
theorem compactHaarComparison_topK_injective (j : ℤ) :
    type_of% (compactHaarComparison_topK_bijective α μ ρ hρ hstar hiso j).1 :=
  (compactHaarComparison_topK_bijective α μ ρ hρ hstar hiso j).1

include hstar hiso in
def compactHaarNonUnitalKEquiv (j : ℤ) :=
  (compactHaarSandwichComparison α μ ρ hρ hstar hiso).nonUnitalKEquiv j

end Bost.LocallyCompact
