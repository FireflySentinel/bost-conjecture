module

public import Bost.LocallyCompact.HaarCompactPower
public import Bost.Analytic.Unitization
public import Mathlib.Analysis.Matrix.Normed

@[expose] public section

noncomputable section
open MeasureTheory MeasureTheory.Measure Bost.Analytic
open scoped Matrix.Norms.Operator

namespace Bost.LocallyCompact


variable {𝕜 G A H ι : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [NormedSpace ℝ A] [CompleteSpace A]
    [IsScalarTower ℝ 𝕜 A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A]
    [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [StarRing A] [CStarRing A]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [NormedSpace ℝ H] [IsScalarTower ℝ 𝕜 H] [CompleteSpace H]
    (α : IsometricAction 𝕜 G A) [α.StronglyContinuous]
    (μ : Measure G) [IsProbabilityMeasure μ] [IsHaarMeasure μ] [μ.InnerRegularCompactLTTop]
    (ρ : A →ₙₐ[𝕜] (H →L[𝕜] H)) (hρ : ∀ a, ‖ρ a‖ ≤ ‖a‖)
    (hstar : ∀ a, ρ (star a) = star (ρ a)) (hiso : ∀ a, ‖ρ a‖ = ‖a‖)
    [Fintype ι] [DecidableEq ι]

local notation "F" => Matrix ι ι C(G, A)
local notation "B" => Matrix ι ι (HaarCrossedProduct α μ)
local notation "U" => Matrix ι ι (BanachUnitization 𝕜 (HaarCrossedProduct α μ))
local notation "λr" => CovariantRepresentation.integratedHaarAlgHom (haarRegularCovariant α μ ρ hρ) μ

def compactHaarMatrixConvolution (f k : F) : F :=
  Matrix.of fun i j => ∑ s, compactHaarConvolution α μ (f i s) (k s j)

def compactHaarMatrixClass (f : F) : B := f.map (compactHaarClass α μ)

omit [T2Space G] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [StarRing A] [CStarRing A] [μ.InnerRegularCompactLTTop] [DecidableEq ι] in
omit [IsScalarTower ℝ 𝕜 A] in
@[simp] theorem compactHaarMatrixClass_mul (f k : F) :
    compactHaarMatrixClass α μ (compactHaarMatrixConvolution α μ f k) =
      compactHaarMatrixClass α μ f * compactHaarMatrixClass α μ k := by
  apply Matrix.ext
  intro i j
  change (ContinuousMap.toLp 1 μ 𝕜) (∑ s, compactHaarConvolution α μ (f i s) (k s j)) = _
  rw [_root_.map_sum, Matrix.mul_apply]
  exact Finset.sum_congr rfl (fun s _ => compactHaarClass_mul α μ _ _)

omit [DecidableEq ι] in
theorem norm_matrix_entry_le_operator {D : Type*} [SeminormedAddCommGroup D]
    (M : Matrix ι ι D) (i j : ι) : ‖M i j‖ ≤ ‖M‖ := by
  have h : ‖M i j‖₊ ≤ ‖M‖₊ := by
    rw [Matrix.linfty_opNNNorm_def]
    exact (Finset.single_le_sum (f := fun s => ‖M i s‖₊) (fun _ _ => zero_le) (Finset.mem_univ j)).trans
      (Finset.le_sup (f := fun k => ∑ s, ‖M k s‖₊) (Finset.mem_univ i))
  exact NNReal.coe_le_coe.mpr h

omit [DecidableEq ι] in
theorem norm_matrix_le_of_entry_le_operator {D : Type*} [SeminormedAddCommGroup D]
    (M : Matrix ι ι D) (R : ℝ) (hR : 0 ≤ R) (h : ∀ i j, ‖M i j‖ ≤ R) :
    ‖M‖ ≤ Fintype.card ι * R := by
  rw [Matrix.linfty_opNorm_def]
  have hsum (i : ι) : ∑ j, ‖M i j‖₊ ≤ ∑ _ : ι, Real.toNNReal R :=
    Finset.sum_le_sum fun j _ => (Real.le_toNNReal_iff_coe_le hR).mpr (h i j)
  have hs := (Finset.sup_le fun i _ => hsum i : (Finset.univ : Finset ι).sup (fun i => ∑ j, ‖M i j‖₊) ≤ _)
  exact (NNReal.coe_le_coe.mpr hs).trans_eq (by simp [Real.coe_toNNReal _ hR])

omit [T2Space G] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] in
include hstar hiso in
private theorem norm_compactHaarMatrix_sandwich_le [IsInvInvariant μ]
    (f g k : F) (C D : ℝ) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hf : ∀ i j, ‖f i j‖ ≤ C) (hk : ∀ i j, ‖k i j‖ ≤ D) :
    ‖compactHaarMatrixClass α μ f * (compactHaarMatrixClass α μ g * compactHaarMatrixClass α μ k)‖ ≤
      (Fintype.card ι : ℝ) ^ 3 * (C * D) * ‖(compactHaarMatrixClass α μ g).map λr‖ := by
  let r := ‖(compactHaarMatrixClass α μ g).map λr‖
  let u := compactHaarMatrixClass α μ f
  let v := compactHaarMatrixClass α μ g
  let w := compactHaarMatrixClass α μ k
  have hterm (i j s t : ι) : ‖u i s * (v s t * w t j)‖ ≤ C * r * D := calc
    _ ≤ ‖f i s‖ * ‖λr (v s t)‖ * ‖k t j‖ :=
      compactHaarClass_sandwich_norm_le α μ ρ hρ hstar hiso (f i s) (g s t) (k t j)
    _ ≤ _ := by
      gcongr
      · exact hf i s
      · exact norm_matrix_entry_le_operator (v.map λr) s t
      · exact hk t j
  have hbound (i j : ι) : ‖(u * (v * w)) i j‖ ≤ (Fintype.card ι : ℝ) ^ 2 * (C * r * D) := by
    simp only [Matrix.mul_apply, Finset.mul_sum]
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum (fun s _ => norm_sum_le _ _)).trans ?_
    refine (Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun t _ => hterm i j s t).trans_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  change ‖u * (v * w)‖ ≤ _
  refine (norm_matrix_le_of_entry_le_operator _ _ (by positivity) hbound).trans_eq ?_
  change _ = (Fintype.card ι : ℝ) ^ 3 * (C * D) * r
  ring

def compactHaarMatrixPower (f : F) : ℕ → F
  | 0 => f
  | n + 1 => compactHaarMatrixConvolution α μ f (compactHaarMatrixPower f n)

def compactHaarMatrixUnitClass (f : F) : U := (compactHaarMatrixClass α μ f).map (includeIdeal 𝕜)

omit [T2Space G] [StarRing A] [CStarRing A] [μ.InnerRegularCompactLTTop] in
theorem norm_compactHaarMatrixUnitClass (f : F) :
    ‖compactHaarMatrixUnitClass α μ f‖ = ‖compactHaarMatrixClass α μ f‖ := by
  simp only [compactHaarMatrixUnitClass, Matrix.linfty_opNorm_def, Matrix.map_apply,
    show ∀ x : HaarCrossedProduct α μ, ‖includeIdeal 𝕜 x‖₊ = ‖x‖₊ from fun x =>
      Subtype.ext (includeIdeal_norm 𝕜 x)]

omit [T2Space G] [StarRing A] [CStarRing A] [μ.InnerRegularCompactLTTop] in
theorem compactHaarMatrixPower_unitClass (f : F) (n : ℕ) :
    compactHaarMatrixUnitClass α μ (compactHaarMatrixPower α μ f n) =
      (compactHaarMatrixUnitClass α μ f) ^ (n + 1) := by
  induction n with
  | zero => rw [zero_add, pow_one, compactHaarMatrixPower]
  | succ n ih =>
    rw [compactHaarMatrixPower, pow_succ']
    change (compactHaarMatrixClass α μ (compactHaarMatrixConvolution α μ f (compactHaarMatrixPower α μ f n))).map
      (includeIdeal 𝕜) = _
    rw [compactHaarMatrixClass_mul, Matrix.map_mul]
    exact congrArg (compactHaarMatrixUnitClass α μ f * ·) ih

omit [T2Space G] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [StarRing A] [CStarRing A] in
omit [IsScalarTower ℝ 𝕜 A] in
private theorem compactHaarMatrixPower_integrated (f : F) (n : ℕ) :
    (compactHaarMatrixClass α μ (compactHaarMatrixPower α μ f n)).map λr =
      ((compactHaarMatrixClass α μ f).map λr) ^ (n + 1) := by
  induction n with
  | zero => rw [zero_add, pow_one, compactHaarMatrixPower]
  | succ n ih =>
    rw [compactHaarMatrixPower, compactHaarMatrixClass_mul, Matrix.map_mul, ih]
    exact (pow_succ' _ (n + 1)).symm

include hstar hiso in
theorem norm_compactHaarMatrixPower_le (f : F) (C : ℝ) (hC : 0 ≤ C)
    (hf : ∀ i j, ‖f i j‖ ≤ C) (n : ℕ) :
    ‖(compactHaarMatrixUnitClass α μ f) ^ (n + 3)‖ ≤
      (Fintype.card ι : ℝ) ^ 3 * C ^ 2 * ‖(compactHaarMatrixClass α μ f).map λr‖ ^ (n + 1) := by
  let : IsInvInvariant μ := compactHaarProbability_isInvInvariant μ
  let g := compactHaarMatrixPower α μ f n
  let x := compactHaarMatrixClass α μ f
  let z := x.map λr
  have hpower : compactHaarMatrixClass α μ (compactHaarMatrixPower α μ f (n + 2)) =
      x * (compactHaarMatrixClass α μ g * x) := by
    have hc (m : ℕ) : compactHaarMatrixClass α μ (compactHaarMatrixPower α μ f m) * x =
        x * compactHaarMatrixClass α μ (compactHaarMatrixPower α μ f m) := by
      induction m with
      | zero => rfl
      | succ m ih => rw [compactHaarMatrixPower, compactHaarMatrixClass_mul, mul_assoc, ih]
    change compactHaarMatrixClass α μ (compactHaarMatrixConvolution α μ f
      (compactHaarMatrixConvolution α μ f g)) = _
    rw [compactHaarMatrixClass_mul, compactHaarMatrixClass_mul, hc n]
  have hz : (compactHaarMatrixClass α μ g).map λr = z ^ (n + 1) :=
    compactHaarMatrixPower_integrated α μ ρ hρ f n
  rw [show n + 3 = (n + 2) + 1 from rfl, ← compactHaarMatrixPower_unitClass,
    norm_compactHaarMatrixUnitClass, hpower]
  calc
    _ ≤ (Fintype.card ι : ℝ) ^ 3 * (C * C) * ‖(compactHaarMatrixClass α μ g).map λr‖ :=
      norm_compactHaarMatrix_sandwich_le α μ ρ hρ hstar hiso f g f C C hC hC hf hf
    _ ≤ _ := by
      rw [hz, ← pow_two]
      exact mul_le_mul_of_nonneg_left (norm_pow_le' z (Nat.succ_pos n)) (by positivity)

end Bost.LocallyCompact
