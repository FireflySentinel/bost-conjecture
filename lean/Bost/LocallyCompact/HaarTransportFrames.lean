module

public import Bost.LocallyCompact.HaarTransportSupport
public import Bost.LocallyCompact.HaarCorner
public import Mathlib.Analysis.Matrix.Normed

@[expose] public section

noncomputable section
open Filter Set MeasureTheory MeasureTheory.Measure
open scoped Matrix.Norms.Operator

namespace Bost.LocallyCompact.HaarCrossedProduct

variable {𝕜 G A X ι : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] [NonUnitalNormedRing A] [NormedSpace 𝕜 A]
  [NormedSpace ℝ A] [IsScalarTower ℝ 𝕜 A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A]
  [CompleteSpace A] [MulAction G X] [Fintype ι] [DecidableEq ι]
  [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]

variable (α : IsometricAction 𝕜 G A) [α.StronglyContinuous]
variable (μ : Measure G) [IsHaarMeasure μ] [μ.InnerRegular] [SFinite μ]

omit [SecondCountableTopology G] [T2Space G] [IsScalarTower ℝ 𝕜 A] [IsScalarTower ℝ A A]
    [SMulCommClass ℝ A A] [CompleteSpace A] in
omit [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [α.StronglyContinuous] [SFinite μ] in
theorem supported_changeFrame (s t : G) {S : Set G} {a : HaarCrossedProduct α μ}
    (ha : Supported S a) : Supported ((cornerTranslate s t).symm ⁻¹' S) (changeFrame α μ s t a) := by
  filter_upwards [coe_changeFrame α μ s t a,
    (quasiMeasurePreserving_cornerTranslate_symm μ s t).ae ha] with g hg hS hng
  rw [hg, cornerDensity, hS hng, map_zero, smul_zero]

def matrixChangeFrame (s : ι → G) : Matrix ι ι (HaarCrossedProduct α μ) ≃
    Matrix ι ι (HaarCrossedProduct α μ) where
  toFun M := Matrix.of fun i j => changeFrame α μ (s i) (s j) (M i j)
  invFun M := Matrix.of fun i j => changeFrame α μ (s i)⁻¹ (s j)⁻¹ (M i j)
  left_inv M := by ext i j; simp [changeFrame_comp]
  right_inv M := by ext i j; simp [changeFrame_comp]

omit [SecondCountableTopology G] [T2Space G] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A]
    [CompleteSpace A] [α.StronglyContinuous] [SFinite μ] in
omit [Fintype ι] [DecidableEq ι] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] in
@[simp] theorem matrixChangeFrame_apply (s : ι → G) (M : Matrix ι ι (HaarCrossedProduct α μ)) (i j : ι) :
    matrixChangeFrame α μ s M i j = changeFrame α μ (s i) (s j) (M i j) := rfl

omit [T2Space G] in
omit [DecidableEq ι] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] in
theorem matrixChangeFrame_mul (s : ι → G) (M N : Matrix ι ι (HaarCrossedProduct α μ)) :
    matrixChangeFrame α μ s (M*N) = matrixChangeFrame α μ s M * matrixChangeFrame α μ s N := by
  apply Matrix.ext
  intro i j
  simp only [matrixChangeFrame_apply, Matrix.mul_apply, changeFrame_mul]
  exact _root_.map_sum (changeFrameEquiv α μ (s i) (s j)).toLinearEquiv _ _

omit [T2Space G] in
omit [DecidableEq ι] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] in
theorem matrixChangeFrame_norm (s : ι → G) (M : Matrix ι ι (HaarCrossedProduct α μ)) :
    ‖matrixChangeFrame α μ s M‖ = ‖M‖ := by
  have h (i j : ι) : ‖matrixChangeFrame α μ s M i j‖₊ = ‖M i j‖₊ :=
    Subtype.ext (norm_changeFrame α μ (s i) (s j) (M i j))
  rw [Matrix.linfty_opNorm_def, Matrix.linfty_opNorm_def]
  simp only [h]

omit [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G] in
theorem transporter_preimage (o : X) (s t : G) :
    (cornerTranslate s t).symm ⁻¹' {g : G | g • o = o} = {g : G | g • (t • o) = s • o} := by
  ext g
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, cornerTranslate_symm_apply]
  rw [mul_assoc, mul_smul, mul_smul]
  constructor
  · intro h
    have hh := congrArg (s • ·) h
    simpa [smul_smul] using hh
  · intro h
    rw [h, smul_smul, inv_mul_cancel, one_smul]

omit [T2Space G] in
omit [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] in
theorem matrixChangeFrame_supported (o : X) (s : ι → G) {M : Matrix ι ι (HaarCrossedProduct α μ)}
    (hM : ∀ i j, Supported {g : G | g • o = o} (M i j)) :
    matrixChangeFrame α μ s M ∈ transportSubalgebra (fun i => s i • o) := by
  intro i j
  rw [matrixChangeFrame_apply, ← transporter_preimage o]
  exact supported_changeFrame α μ (s i) (s j) (hM i j)

omit [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] in
omit [T2Space G] in
theorem matrixChangeFrame_supported_iff (o : X) (s : ι → G)
    (M : Matrix ι ι (HaarCrossedProduct α μ)) :
    matrixChangeFrame α μ s M ∈ transportSubalgebra (fun i => s i • o) ↔
      M ∈ transportSubalgebra (fun _ : ι => o) := by
  refine ⟨fun h i j => ?_, matrixChangeFrame_supported α μ o s⟩
  have h' : Supported {g : G | g • (s j • o) = s i • o} (changeFrame α μ (s i) (s j) (M i j)) := h i j
  have hh := supported_changeFrame α μ (s i)⁻¹ (s j)⁻¹ h'
  rw [changeFrame_comp, inv_mul_cancel, inv_mul_cancel, changeFrame_one] at hh
  have he : (cornerTranslate (s i)⁻¹ (s j)⁻¹).symm ⁻¹' {g : G | g • (s j • o) = s i • o} =
      {g : G | g • o = o} := by
    ext g
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, cornerTranslate_symm_apply, inv_inv, mul_smul,
      inv_smul_smul]
    constructor
    · intro h
      have h' := congrArg ((s i)⁻¹ • ·) h
      simpa only [inv_smul_smul] using h'
    · intro h
      rw [h]
  rwa [he] at hh

def orbitTransportEquiv (o : X) (s : ι → G) :
    transportSubalgebra (α := α) (μ := μ) (fun _ : ι => o) ≃
      transportSubalgebra (α := α) (μ := μ) (fun i => s i • o) :=
  (matrixChangeFrame α μ s).subtypeEquiv fun M => (matrixChangeFrame_supported_iff α μ o s M).symm

omit [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] in
omit [T2Space G] in
theorem orbitTransportEquiv_mul (o : X) (s : ι → G)
    (M N : transportSubalgebra (α := α) (μ := μ) (fun _ : ι => o)) :
    orbitTransportEquiv α μ o s (M*N) = orbitTransportEquiv α μ o s M * orbitTransportEquiv α μ o s N := by
  apply Subtype.ext
  exact matrixChangeFrame_mul α μ s M N

end Bost.LocallyCompact.HaarCrossedProduct
