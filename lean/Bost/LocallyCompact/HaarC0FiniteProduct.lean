module

public import Bost.LocallyCompact.HaarC0CoefficientSum
public import Bost.LocallyCompact.C0CoefficientSumCoordinates

@[expose] public section

noncomputable section
open Set Filter MeasureTheory MeasureTheory.Measure Topology
open scoped Classical ENNReal

namespace Bost.LocallyCompact


universe u v w

variable {𝕜 : Type} [RCLike 𝕜] {ι : Type v} {G : Type w} [Group G] {A : ι → Type u}
    [∀ i, NonUnitalNormedRing (A i)] [∀ i, NormedSpace 𝕜 (A i)]
    [∀ i, IsScalarTower 𝕜 (A i) (A i)] [∀ i, SMulCommClass 𝕜 (A i) (A i)]
    [∀ i, CompleteSpace (A i)] (α : ∀ i, IsometricAction 𝕜 G (A i))
    [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [∀ i, (α i).StronglyContinuous]
    (μ : Measure G) [IsMulLeftInvariant μ] [SFinite μ]

local notation "Coeffs" => c0CoefficientSum (𝕜 := 𝕜) (A := A)

attribute [local instance] coefficientSumReal coefficientSumRealTower
  coefficientSumRealMulTower coefficientSumRealMulComm

local notation "Haar" => HaarCrossedProduct (c0CoefficientAction α) μ

open Bost.Analytic Bost.TopK

section Coordinates

variable [∀ i, NormedSpace ℝ (A i)] [∀ i, IsScalarTower ℝ 𝕜 (A i)]
    [∀ i, IsScalarTower ℝ (A i) (A i)] [∀ i, SMulCommClass ℝ (A i) (A i)]

def haarC0Eval (i : ι) : Haar →ₙₐ[𝕜] HaarCrossedProduct (α i) μ :=
  HaarCrossedProduct.mapCoefficients (c0CoefficientEval i) (continuous_c0CoefficientEval i)
    (c0CoefficientEval_equivariant α i)

def haarC0Insert (i : ι) : HaarCrossedProduct (α i) μ →ₙₐ[𝕜] Haar :=
  HaarCrossedProduct.mapCoefficients (c0CoefficientInsert i) (continuous_c0CoefficientInsert i)
    (c0CoefficientInsert_equivariant α i)

omit [∀ (i : ι), IsScalarTower ℝ 𝕜 (A i)] in
theorem continuous_haarC0Eval (i : ι) : Continuous (haarC0Eval α μ i) :=
  HaarCrossedProduct.continuous_mapCoefficients _ _ _

omit [∀ (i : ι), IsScalarTower ℝ 𝕜 (A i)] in
theorem continuous_haarC0Insert (i : ι) : Continuous (haarC0Insert α μ i) :=
  HaarCrossedProduct.continuous_mapCoefficients _ _ _

omit [∀ (i : ι), IsScalarTower ℝ 𝕜 (A i)] in
theorem haarC0Eval_ae (i : ι) (x : Haar) :
    (haarC0Eval α μ i x : HaarCrossedProduct (α i) μ) =ᵐ[μ] fun g => c0CoefficientEval i (x g) :=
  HaarCrossedProduct.coe_mapCoefficients _ _ _ _

omit [∀ (i : ι), IsScalarTower ℝ 𝕜 (A i)] in
theorem haarC0Insert_ae (i : ι) (x : HaarCrossedProduct (α i) μ) :
    (haarC0Insert α μ i x : Haar) =ᵐ[μ] fun g => c0CoefficientInsert i (x g) :=
  HaarCrossedProduct.coe_mapCoefficients _ _ _ _

omit [∀ (i : ι), IsScalarTower ℝ 𝕜 (A i)] in
@[simp] theorem haarC0Eval_insert (i : ι) (x : HaarCrossedProduct (α i) μ) :
    haarC0Eval α μ i (haarC0Insert α μ i x) = x := by
  apply HaarCrossedProduct.ext
  filter_upwards [haarC0Eval_ae α μ i (haarC0Insert α μ i x), haarC0Insert_ae α μ i x] with g hg hgi
  rw [hg, hgi, c0CoefficientEval_insert]

omit [∀ (i : ι), IsScalarTower ℝ 𝕜 (A i)] in
theorem haarC0Eval_insert_of_ne {i k : ι} (hik : k ≠ i) (x : HaarCrossedProduct (α i) μ) :
    haarC0Eval α μ k (haarC0Insert α μ i x) = 0 := by
  apply HaarCrossedProduct.ext
  filter_upwards [haarC0Eval_ae α μ k (haarC0Insert α μ i x), haarC0Insert_ae α μ i x,
    HaarCrossedProduct.coe_zero (α := α k) (μ := μ)] with g hg hgi hz
  exact hg.trans ((congrArg (c0CoefficientEval k) hgi).trans
    ((c0CoefficientEval_insert_of_ne hik (x g)).trans hz.symm))

omit [∀ (i : ι), IsScalarTower ℝ 𝕜 (A i)] in
theorem haarC0Insert_mem_stage {s : Finset ι} {i : ι} (hi : i ∈ s) (x : HaarCrossedProduct (α i) μ) :
    haarC0Insert α μ i x ∈ haarC0Stage α μ s := by
  apply (mem_haarC0Stage_iff_ae α μ s _).2
  filter_upwards [haarC0Insert_ae α μ i x] with g hg
  rw [hg]
  intro k hk
  change c0CoefficientEval k (c0CoefficientInsert (𝕜 := 𝕜) i (x g)) = 0
  exact c0CoefficientEval_insert_of_ne (𝕜 := 𝕜) (fun h => hk (by subst h; exact hi)) _

omit [∀ (i : ι), IsScalarTower ℝ 𝕜 (A i)] in
theorem haarC0Eval_stage_eq_zero {s : Finset ι} {i : ι} (hi : i ∉ s) (x : haarC0Stage α μ s) :
    haarC0Eval α μ i x.val = 0 := by
  apply HaarCrossedProduct.ext
  filter_upwards [haarC0Eval_ae α μ i x.val, (mem_haarC0Stage_iff_ae α μ s _).1 x.property,
    HaarCrossedProduct.coe_zero (α := α i) (μ := μ)] with g hg hx hz
  exact hg.trans ((hx i hi).trans hz.symm)

local notation "Stage" s:max => (haarC0Stage α μ s)
abbrev haarC0CoordinatesType (s : Finset ι) :=
  ∀ i : ↥s, HaarCrossedProduct (α i.val) μ

local notation "Coords" s:max => (haarC0CoordinatesType α μ s)

def haarC0StageToProduct (s : Finset ι) : Stage s →ₙₐ[𝕜] Coords s where
  toFun x i := haarC0Eval α μ i.val x.val
  map_zero' := funext fun i => map_zero (haarC0Eval α μ i.val)
  map_add' x y := funext fun i => map_add (haarC0Eval α μ i.val) x.val y.val
  map_mul' x y := funext fun i => map_mul (haarC0Eval α μ i.val) x.val y.val
  map_smul' r x := funext fun i => map_smul (haarC0Eval α μ i.val) r x.val

omit [∀ (i : ι), IsScalarTower ℝ 𝕜 (A i)] in
theorem haarC0StageCoordinates_injective (s : Finset ι) : Function.Injective (haarC0StageToProduct α μ s) := by
  intro x y hxy
  apply Subtype.ext
  apply HaarCrossedProduct.ext
  have he : ∀ᵐ g ∂μ, ∀ i : ↥s, c0CoefficientEval i.val (x.val g) = c0CoefficientEval i.val (y.val g) := by
    apply ae_all_iff.mpr
    intro i
    have heq : haarC0Eval α μ i.val x.val = haarC0Eval α μ i.val y.val := congrFun hxy i
    have hx := haarC0Eval_ae α μ i.val x.val
    rw [heq] at hx
    exact hx.symm.trans (haarC0Eval_ae α μ i.val y.val)
  filter_upwards [he, (mem_haarC0Stage_iff_ae α μ s _).1 x.property,
    (mem_haarC0Stage_iff_ae α μ s _).1 y.property] with g hg hxs hys
  apply Subtype.ext
  apply lp.ext
  funext i
  by_cases hi : i ∈ s
  · exact hg ⟨i, hi⟩
  · exact (hxs i hi).trans (hys i hi).symm

def haarC0StageFromCoordinates (s : Finset ι) (x : Coords s) : Stage s :=
  ⟨∑ i : ↥s, haarC0Insert α μ i.val (x i),
    (haarC0Stage α μ s).sum_mem (fun i _ => haarC0Insert_mem_stage α μ i.property (x i))⟩

omit [∀ (i : ι), IsScalarTower ℝ 𝕜 (A i)] in
theorem haarC0StageCoordinates_rightInverse (s : Finset ι) :
    Function.RightInverse (haarC0StageFromCoordinates α μ s) (haarC0StageToProduct α μ s) := by
  intro x
  funext k
  change haarC0Eval α μ k.val (∑ i : ↥s, haarC0Insert α μ i.val (x i)) = x k
  rw [_root_.map_sum, Finset.sum_eq_single k]
  · exact haarC0Eval_insert α μ k.val (x k)
  · intro i _ hik
    exact haarC0Eval_insert_of_ne α μ (fun h => hik (Subtype.ext h.symm)) (x i)
  · exact fun h => (h (Finset.mem_univ k)).elim

def haarC0StageOfProduct (s : Finset ι) : Coords s →ₙₐ[𝕜] Stage s :=
  (haarC0StageToProduct α μ s).inverse (haarC0StageFromCoordinates α μ s)
    (fun _ => haarC0StageCoordinates_injective α μ s (haarC0StageCoordinates_rightInverse α μ s _))
    (haarC0StageCoordinates_rightInverse α μ s)

omit [∀ (i : ι), IsScalarTower ℝ 𝕜 (A i)] in
@[simp] theorem haarC0StageToProduct_ofProduct (s : Finset ι) (x : Coords s) :
    haarC0StageToProduct α μ s (haarC0StageOfProduct α μ s x) = x :=
  haarC0StageCoordinates_rightInverse α μ s x

omit [∀ (i : ι), IsScalarTower ℝ 𝕜 (A i)] in
@[simp] theorem haarC0StageOfProduct_toProduct (s : Finset ι) (x : Stage s) :
    haarC0StageOfProduct α μ s (haarC0StageToProduct α μ s x) = x :=
  haarC0StageCoordinates_injective α μ s (haarC0StageToProduct_ofProduct α μ s _)

omit [∀ (i : ι), IsScalarTower ℝ 𝕜 (A i)] in
theorem continuous_haarC0StageToProduct (s : Finset ι) : Continuous (haarC0StageToProduct α μ s) :=
  continuous_pi fun i => (continuous_haarC0Eval α μ i.val).comp continuous_subtype_val

omit [∀ (i : ι), IsScalarTower ℝ 𝕜 (A i)] in
theorem continuous_haarC0StageOfProduct (s : Finset ι) : Continuous (haarC0StageOfProduct α μ s) :=
  (continuous_finsetSum _ (fun i _ => (continuous_haarC0Insert α μ i.val).comp (continuous_apply i))).subtype_mk _

omit [∀ (i : ι), IsScalarTower ℝ 𝕜 (A i)] in
theorem haarC0Stage_eq_sum (s : Finset ι) (x : Stage s) :
    x.val = ∑ i : ↥s, haarC0Insert α μ i.val (haarC0Eval α μ i.val x.val) :=
  congrArg Subtype.val (haarC0StageOfProduct_toProduct α μ s x).symm

omit [∀ (i : ι), IsScalarTower ℝ 𝕜 (A i)] in
theorem haarC0StageToProduct_isEmbedding (s : Finset ι) :
    Topology.IsEmbedding (haarC0StageToProduct α μ s) := by
  have hL : Function.LeftInverse (haarC0StageOfProduct α μ s) (haarC0StageToProduct α μ s) :=
    haarC0StageOfProduct_toProduct α μ s
  exact hL.isEmbedding (continuous_haarC0StageOfProduct α μ s) (continuous_haarC0StageToProduct α μ s)

end Coordinates

end Bost.LocallyCompact
