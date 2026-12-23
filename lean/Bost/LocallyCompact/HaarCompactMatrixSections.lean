module

public import Bost.LocallyCompact.HaarCompactMatrixPower

@[expose] public section

noncomputable section
open MeasureTheory MeasureTheory.Measure WithLp Bost.Analytic
open scoped Matrix.Norms.Operator

namespace Bost.LocallyCompact


variable {𝕜 G A ι : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [NormedSpace ℝ A] [CompleteSpace A]
    [IsScalarTower ℝ 𝕜 A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A]
    [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
    (α : IsometricAction 𝕜 G A) [α.StronglyContinuous]
    (μ : Measure G) [IsProbabilityMeasure μ] [IsHaarMeasure μ] [μ.InnerRegularCompactLTTop]
    [Fintype ι] [DecidableEq ι]

local notation "F" => Matrix ι ι C(G, A)
local notation "B" => HaarCrossedProduct α μ
local notation "V" => BanachUnitization 𝕜 B
local notation "U" => Matrix ι ι V
local notation "S" => Matrix ι ι 𝕜

def compactUnitizedHaarMatrix (s : S) (f : F) : U :=
  Matrix.of fun i j => toLp 1 ⟨s i j, compactHaarClass α μ (f i j)⟩

omit [T2Space G] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [μ.InnerRegularCompactLTTop]
    [Fintype ι] [DecidableEq ι] in
omit [IsScalarTower ℝ 𝕜 A] in
@[simp] theorem compactUnitizedHaarMatrix_apply (s : S) (f : F) (i j : ι) :
    ofLp (compactUnitizedHaarMatrix α μ s f i j) = ⟨s i j, compactHaarClass α μ (f i j)⟩ := rfl

omit [T2Space G] [μ.InnerRegularCompactLTTop] [Fintype ι] [DecidableEq ι] in
theorem compactUnitizedHaarMatrix_eq (s : S) (f : F) :
    compactUnitizedHaarMatrix α μ s f = s.map (scalarSection 𝕜 (I := B)) + compactHaarMatrixUnitClass α μ f := by
  apply Matrix.ext
  intro i j
  apply ofLp_injective 1
  apply Unitization.ext
  · exact (add_zero (s i j)).symm
  · exact (zero_add (compactHaarClass α μ (f i j))).symm

omit [T2Space G] [μ.InnerRegularCompactLTTop] [Fintype ι] [DecidableEq ι] in
theorem continuous_compactUnitizedHaarMatrix {Z : Type*} [TopologicalSpace Z]
    {s : Z → S} {f : Z → F} (hs : Continuous s) (hf : Continuous f) :
    Continuous fun z => compactUnitizedHaarMatrix α μ (s z) (f z) := by
  have hi : Continuous (includeIdeal 𝕜 (I := B)) :=
    AddMonoidHomClass.continuous_of_bound (includeIdeal 𝕜 (I := B)) 1 fun x => by
      rw [includeIdeal_norm, one_mul]
  simp only [compactUnitizedHaarMatrix_eq]
  exact (continuous_matrix fun i j => (scalarSection 𝕜 (I := B)).continuous.comp (hs.matrix_elem i j)).add
    (continuous_matrix fun i j => hi.comp ((ContinuousMap.toLp 1 μ 𝕜).continuous.comp (hf.matrix_elem i j)))

def compactHaarMatrixDefect (s : S) (f : F) : F :=
  Matrix.of fun i j => f i j - ∑ k,
    (s i k • f k j + s k j • f i k + compactHaarConvolution α μ (f i k) (f k j))

omit [T2Space G] [μ.InnerRegularCompactLTTop] in
theorem compactUnitizedHaarMatrix_defect (s : S) (f : F) (hs : s * s = s) :
    compactUnitizedHaarMatrix α μ s f - compactUnitizedHaarMatrix α μ s f * compactUnitizedHaarMatrix α μ s f =
      compactHaarMatrixUnitClass α μ (compactHaarMatrixDefect α μ s f) := by
  let q := compactUnitizedHaarMatrix α μ s f
  apply Matrix.ext
  intro i j
  apply ofLp_injective 1
  apply Unitization.ext
  · have hscalar : q.map (scalarQuotient 𝕜 (I := B)) = s := rfl
    change scalarQuotient 𝕜 (I := B) ((q - q * q) i j) = 0
    change ((scalarQuotient 𝕜 (I := B)).toAlgHom.toRingHom.mapMatrix (q - q * q)) i j = 0
    rw [_root_.map_sub, _root_.map_mul]
    change (s - s * s) i j = 0
    rw [hs, sub_self, Matrix.zero_apply]
  · let e : V →+ B := { toFun := fun v => (ofLp v).snd, map_zero' := rfl, map_add' := fun _ _ => rfl }
    let L : C(G, A) →L[𝕜] Lp A 1 μ := ContinuousMap.toLp 1 μ 𝕜
    have hmul (k : ι) : e (q i k * q k j) =
        L (s i k • f k j + s k j • f i k + compactHaarConvolution α μ (f i k) (f k j)) := by
      change s i k • compactHaarClass α μ (f k j) + s k j • compactHaarClass α μ (f i k) +
        compactHaarClass α μ (f i k) * compactHaarClass α μ (f k j) = _
      simp only [L, _root_.map_add, _root_.map_smul]
      exact congrArg (fun a : B => s i k • compactHaarClass α μ (f k j) +
        s k j • compactHaarClass α μ (f i k) + a) (compactHaarClass_mul α μ (f i k) (f k j)).symm
    change e (q i j - (q * q) i j) = L (f i j - ∑ k,
      (s i k • f k j + s k j • f i k + compactHaarConvolution α μ (f i k) (f k j)))
    rw [_root_.map_sub, Matrix.mul_apply, _root_.map_sum, _root_.map_sub, _root_.map_sum]
    exact congrArg (L (f i j) - ·) (Finset.sum_congr rfl (fun k _ => hmul k))

omit [T2Space G] [CompleteSpace A] [IsScalarTower ℝ 𝕜 A] [IsScalarTower ℝ A A]
    [SMulCommClass ℝ A A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [μ.IsHaarMeasure]
    [μ.InnerRegularCompactLTTop] [DecidableEq ι] in
theorem norm_compactHaarMatrixDefect_le (s : S) (f : F) (C D : ℝ) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hs : ∀ i j, ‖s i j‖ ≤ C) (hf : ∀ i j, ‖f i j‖ ≤ D) (i j : ι) :
    ‖compactHaarMatrixDefect α μ s f i j‖ ≤ D + Fintype.card ι * (C * D + C * D + D * D) := by
  have hb (k : ι) : ‖s i k • f k j + s k j • f i k + compactHaarConvolution α μ (f i k) (f k j)‖ ≤
      C * D + C * D + D * D := by
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
    · rw [norm_smul]
      gcongr <;> first | exact hs _ _ | exact hf _ _
    · rw [norm_smul]
      gcongr <;> first | exact hs _ _ | exact hf _ _
    · refine (norm_compactHaarConvolution_le α μ _ _).trans ?_
      gcongr <;> exact hf _ _
  unfold compactHaarMatrixDefect
  change ‖f i j - ∑ k, _‖ ≤ _
  refine (norm_sub_le _ _).trans (add_le_add (hf i j) ((norm_sum_le _ _).trans ?_))
  exact (Finset.sum_le_sum fun k _ => hb k).trans_eq (by simp [nsmul_eq_mul]; ring)

end Bost.LocallyCompact
