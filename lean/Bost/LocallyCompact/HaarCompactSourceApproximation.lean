module

public import Bost.LocallyCompact.HaarCompactProjectionLift

@[expose] public section

noncomputable section
open Set MeasureTheory MeasureTheory.Measure WithLp Bost.Analytic
open scoped Matrix.Norms.Operator

namespace Bost.LocallyCompact


variable {𝕜 G A ι : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [NormedSpace ℝ A] [CompleteSpace A]
    [IsScalarTower ℝ 𝕜 A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A]
    [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
    (α : IsometricAction 𝕜 G A) [α.StronglyContinuous]
    (μ : Measure G) [IsProbabilityMeasure μ] [IsHaarMeasure μ] [μ.InnerRegularCompactLTTop] [μ.WeaklyRegular]
    [Fintype ι] [DecidableEq ι]

local notation "F" => Matrix ι ι C(G, A)
local notation "B" => HaarCrossedProduct α μ
local notation "V" => BanachUnitization 𝕜 B
local notation "U" => Matrix ι ι V
local notation "S" => Matrix ι ι 𝕜
local notation "scalarB" => unitizedMatrixScalar (𝕜 := 𝕜) (ι := ι) (E := B)

def compactHaarIdealCoordinate (x : U) : Matrix ι ι B := x.map fun x => (ofLp x).snd

omit [T2Space G] [μ.InnerRegularCompactLTTop] [μ.WeaklyRegular] in
theorem norm_compactHaarMatrix_sub (p : U) (f : F) :
    ‖compactUnitizedHaarMatrix α μ (scalarB p) f - p‖ =
      ‖compactHaarMatrixClass α μ f - compactHaarIdealCoordinate α μ p‖ := by
  have h (i j : ι) : ‖(compactUnitizedHaarMatrix α μ (scalarB p) f - p) i j‖₊ =
      ‖(compactHaarMatrixClass α μ f - compactHaarIdealCoordinate α μ p) i j‖₊ := by
    apply Subtype.ext
    change ‖compactUnitizedHaarMatrix α μ (scalarB p) f i j - p i j‖ = _
    rw [unitization_norm_def]
    change ‖(ofLp (p i j)).fst - (ofLp (p i j)).fst‖ +
      ‖compactHaarClass α μ (f i j) - (ofLp (p i j)).snd‖ = _
    rw [sub_self, norm_zero, zero_add]
    rfl
  simp only [Matrix.linfty_opNorm_def, h]

theorem exists_compactHaarRawApproximation {Z : Type*} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
    (p : Z → U) (hp : Continuous p) {S₀ : Set Z} (hS₀ : IsClosed S₀)
    (hzero : ∀ z ∈ S₀, compactHaarIdealCoordinate α μ (p z) = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : Z → F, Continuous f ∧ (∀ z ∈ S₀, f z = 0) ∧
      ∀ z, ‖compactUnitizedHaarMatrix α μ (scalarB (p z)) (f z) - p z‖ < ε := by
  let b (z : Z) : Matrix ι ι (Lp A 1 μ) := compactHaarIdealCoordinate α μ (p z)
  let T : C(G, A) →ₗ[𝕜] Lp A 1 μ := (ContinuousMap.toLp 1 μ 𝕜).toLinearMap
  have hT : DenseRange T := ContinuousMap.toLp_denseRange (p := 1) A μ 𝕜 (by norm_num)
  let δ := ε / ((Fintype.card ι : ℝ) + 1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hδε : (Fintype.card ι : ℝ) * δ < ε := by
    have he : ((Fintype.card ι : ℝ) + 1) * δ = ε := by dsimp [δ]; field_simp
    linarith [he]
  have hb (i j : ι) : Continuous (fun z => b z i j) :=
    (continuous_unitizedIdealCoordinate (𝕜 := 𝕜) (E := B)).comp (hp.matrix_elem i j)
  have he (i j : ι) : ∃ g : Z → C(G, A), Continuous g ∧ (∀ z ∈ S₀, g z = 0) ∧
      ∀ z, ‖T (g z) - b z i j‖ < δ := by
    exact @exists_family_approximation_through_dense 𝕜 Z C(G, A) (Lp A 1 μ) _ _ _ _ _ _ _ _ T hT
      (fun z => b z i j) (hb i j) S₀ hS₀ (fun z hz => congrFun (congrFun (hzero z hz) i) j) δ hδ
  choose g hg hg₀ hgε using he
  let f (z : Z) : F := Matrix.of fun i j => g i j z
  refine ⟨f, continuous_matrix (fun i j => hg i j), fun z hz => Matrix.ext fun i j => hg₀ i j z hz, fun z => ?_⟩
  refine (norm_compactHaarMatrix_sub α μ (p z) (f z)).trans_lt ?_
  refine (norm_matrix_le_of_entry_le_operator
    (compactHaarMatrixClass α μ (f z) - compactHaarIdealCoordinate α μ (p z)) δ hδ.le
    (fun i j => ?_)).trans_lt hδε
  change ‖T (g i j z) - b z i j‖ ≤ δ
  exact (hgε i j z).le

end Bost.LocallyCompact
