module

public import Bost.LocallyCompact.HaarPathLocalization
public import Bost.Analytic.KHomotopy
public import Bost.Analytic.DenseSandwichMatrices

@[expose] public section

noncomputable section
open scoped unitInterval Matrix.Norms.Operator NNReal
open Filter MeasureTheory MeasureTheory.Measure Topology WithLp
open Bost.Analytic

namespace Bost.LocallyCompact.HaarCrossedProduct

variable {𝕜 : Type} {G A : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [NormedSpace ℝ A] [IsScalarTower ℝ 𝕜 A]
    [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
    [CompleteSpace A]
    (α : IsometricAction 𝕜 G A) [α.StronglyContinuous]
    (μ : Measure G) [IsMulLeftInvariant μ] [SFinite μ]

local notation "Path" => HaarCrossedProduct (sectionAction (J := I) α) μ
local notation "Fiber" => HaarCrossedProduct α μ

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "P" => Matrix ι ι (BanachUnitization 𝕜 Path)
local notation "F" => Matrix ι ι (BanachUnitization 𝕜 Fiber)

def evaluateUnitizedPathMatrix (t : I) : P →ₐ[𝕜] F :=
  matrixAlgebraMap (unitizedComparison (evaluatePathAt α μ t))

theorem continuous_evaluateUnitizedPathMatrix (t : I) :
    Continuous (evaluateUnitizedPathMatrix (ι := ι) α μ t) :=
  continuous_matrixAlgebraMap _ (continuous_unitizedComparison (evaluatePathAt α μ t)
    (continuous_evaluatePathAt_member α μ t))

theorem evaluateUnitizedPathMatrix_jointlyInjective {a b : P}
    (h : ∀ t, evaluateUnitizedPathMatrix α μ t a=evaluateUnitizedPathMatrix α μ t b) :
    a=b := by
  apply Matrix.ext
  intro i j
  apply WithLp.ofLp_injective 1
  have ht (t : I) : (⟨(ofLp (a i j)).fst,evaluatePathAt α μ t (ofLp (a i j)).snd⟩ :
      Unitization 𝕜 Fiber) =
      ⟨(ofLp (b i j)).fst,evaluatePathAt α μ t (ofLp (b i j)).snd⟩ := by
    have he := congrArg (fun c : F => ofLp (c i j)) (h t)
    simpa only [evaluateUnitizedPathMatrix,matrixAlgebraMap_apply,unitizedComparison_apply] using he
  apply Unitization.ext
  · exact congrArg (fun x : Unitization 𝕜 Fiber => x.fst) (ht 0)
  · refine (evaluatePath_injective α μ) (ContinuousMap.ext fun t => ?_)
    exact congrArg (fun x : Unitization 𝕜 Fiber => x.snd) (ht t)

def constantUnitizedPathMatrix : F →ₐ[𝕜] P :=
  matrixAlgebraMap (unitizedComparison (constantHaarPath α μ))

theorem norm_constantUnitizedPathMatrix (a : F) :
    ‖constantUnitizedPathMatrix α μ a‖=‖a‖ := by
  have hEntry (i j : ι) :
      ‖constantUnitizedPathMatrix α μ a i j‖=‖a i j‖ := by
    rw [constantUnitizedPathMatrix,matrixAlgebraMap_apply,
      unitization_norm_def,unitization_norm_def,unitizedComparison_apply]
    change ‖(ofLp (a i j)).fst‖+‖constantHaarPath α μ (ofLp (a i j)).snd‖ =
      ‖(ofLp (a i j)).fst‖+‖(ofLp (a i j)).snd‖
    exact congrArg (‖(ofLp (a i j)).fst‖ + ·)
      ((constantHaarPath_isometry α μ).norm_map_of_map_zero (map_zero _) (ofLp (a i j)).snd)
  have hEntry' (i j : ι) : ‖constantUnitizedPathMatrix α μ a i j‖₊=‖a i j‖₊ :=
    NNReal.eq (hEntry i j)
  have hEq : ‖constantUnitizedPathMatrix α μ a‖₊=‖a‖₊ := by
    simp only [Matrix.linfty_opNNNorm_def,hEntry']
  exact congrArg (fun r : ℝ≥0 => (r : ℝ)) hEq

@[simp] theorem evaluateUnitizedPathMatrix_constant (a : F) (t : I) :
    evaluateUnitizedPathMatrix α μ t (constantUnitizedPathMatrix α μ a)=a := by
  apply Matrix.ext
  intro i j
  apply ofLp_injective 1
  simp only [evaluateUnitizedPathMatrix,constantUnitizedPathMatrix,matrixAlgebraMap_apply,
    unitizedComparison_apply]
  exact Unitization.ext rfl (evaluatePath_constant α μ _ t)

def localPathMatrixDifference (t : I) (a : P) (i j : ι) : Path :=
  (ofLp (a i j)).snd - constantHaarPath α μ (evaluatePathAt α μ t (ofLp (a i j)).snd)

omit [IsScalarTower ℝ 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] in
omit [Fintype ι] [DecidableEq ι] in
private theorem localPathMatrixDifference_eval (a : P) (t s : I) (i j : ι) :
    evaluatePathAt α μ s (localPathMatrixDifference α μ t a i j)=
      evaluatePathAt α μ s (ofLp (a i j)).snd-evaluatePathAt α μ t (ofLp (a i j)).snd := by
  rw [localPathMatrixDifference,map_sub]
  exact congrArg (_ - ·) (evaluatePath_constant α μ _ s)

def localizeUnitizedPathMatrix (t : I) (φ : C(I, 𝕜)) (a : P) : P :=
  constantUnitizedPathMatrix α μ (evaluateUnitizedPathMatrix α μ t a) +
    Matrix.of fun i j => includeIdeal 𝕜 (cutoffHaarPath α μ φ (localPathMatrixDifference α μ t a i j))

theorem continuous_localizeUnitizedPathMatrix (t : I) (φ : C(I, 𝕜)) :
    Continuous (localizeUnitizedPathMatrix (ι := ι) α μ t φ) := by
  have hInclude : Continuous (includeIdeal 𝕜 («I» := Path)) :=
    AddMonoidHomClass.continuous_of_bound _ 1 (fun a => by simp)
  have hc : Continuous (constantHaarPath α μ) := (constantHaarPath_isometry α μ).continuous
  have hConst : Continuous (constantUnitizedPathMatrix (ι := ι) α μ) :=
    continuous_matrixAlgebraMap _ (continuous_unitizedComparison _ hc)
  refine (hConst.comp (continuous_evaluateUnitizedPathMatrix α μ t)).add (continuous_matrix fun i j => ?_)
  refine hInclude.comp ((cutoffHaarPath α μ φ).continuous.comp ?_)
  have hEntry := (continuous_unitizedIdealCoordinate (𝕜 := 𝕜) (E := Path)).comp
    ((continuous_id (X := P)).matrix_elem i j)
  exact hEntry.sub (hc.comp (((continuous_evaluatePathAt α μ).comp
    (continuous_const.prodMk continuous_id)).comp hEntry))

theorem evaluateUnitizedPathMatrix_localize (a : P) (t s : I) (φ : C(I, 𝕜)) (hφ : φ s=1) :
    evaluateUnitizedPathMatrix α μ s (localizeUnitizedPathMatrix α μ t φ a)=
      evaluateUnitizedPathMatrix α μ s a := by
  rw [localizeUnitizedPathMatrix,map_add,evaluateUnitizedPathMatrix_constant]
  apply Matrix.ext
  intro i j
  apply ofLp_injective 1
  simp only [Matrix.add_apply,ofLp_add,evaluateUnitizedPathMatrix,matrixAlgebraMap_apply,
    Matrix.of_apply,unitizedComparison_apply,
    includeIdeal_second]
  apply Unitization.ext
  · exact add_zero _
  · change evaluatePathAt α μ t (ofLp (a i j)).snd+
      evaluatePathAt α μ s (cutoffHaarPath α μ φ (localPathMatrixDifference α μ t a i j))=_
    rw [show evaluatePathAt α μ s (cutoffHaarPath α μ φ (localPathMatrixDifference α μ t a i j)) =
        φ s • evaluatePathAt α μ s (localPathMatrixDifference α μ t a i j)
        from evaluatePath_cutoff α μ φ _ s,
      hφ,one_smul,localPathMatrixDifference_eval]
    abel

theorem exists_small_localizedUnitizedPathMatrix (a : P) (t : I) {ε : ℝ} (hε : 0 < ε) :
    ∃ (U : Set I) (φ : C(I, 𝕜)), IsOpen U ∧ t ∈ U ∧ (∀ s ∈ U, φ s=1) ∧
      ‖localizeUnitizedPathMatrix α μ t φ a -
        constantUnitizedPathMatrix α μ (evaluateUnitizedPathMatrix α μ t a)‖ < ε := by
  let C := (Fintype.card ι : ℝ)
  let δ := ε/(C+1)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hδ : 0 < δ := div_pos hε (by positivity)
  obtain ⟨U,φ,hU,ht,hφ,hnorm⟩ := exists_cutoffHaarPaths_norm_lt α μ
    (fun p : ι × ι => localPathMatrixDifference α μ t a p.1 p.2) t
    (fun p => (localPathMatrixDifference_eval α μ a t t p.1 p.2).trans (sub_self _)) hδ
  refine ⟨U,φ,hU,ht,hφ,?_⟩
  rw [localizeUnitizedPathMatrix,add_sub_cancel_left]
  refine (LocallyCompact.norm_matrix_le_of_entry_le_operator _ δ hδ.le (fun i j => ?_)).trans_lt ?_
  · change ‖includeIdeal 𝕜 (cutoffHaarPath α μ φ (localPathMatrixDifference α μ t a i j))‖ ≤ δ
    rw [includeIdeal_norm]
    exact (hnorm (i,j)).le
  · have hεeq : (C+1)*δ=ε := by dsimp only [δ]; field_simp
    change C*δ < ε
    linarith

end Bost.LocallyCompact.HaarCrossedProduct
