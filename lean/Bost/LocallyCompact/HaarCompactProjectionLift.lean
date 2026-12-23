module

public import Bost.Analytic.DenseFamilyApproximation
public import Bost.Analytic.NearbyProjectionHomotopy
public import Bost.LocallyCompact.HaarCompactSpectralLift
public import Bost.LocallyCompact.HaarCompactMatrixIdempotent
public import Bost.LocallyCompact.HaarCompactMatrixSections

@[expose] public section

noncomputable section
open Set MeasureTheory MeasureTheory.Measure WithLp Bost.Analytic
open scoped Matrix.Norms.Operator

namespace Bost.LocallyCompact

set_option backward.isDefEq.respectTransparency false

variable {𝕜 G A H ι : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [NormedSpace ℝ A] [CompleteSpace A]
    [IsScalarTower ℝ 𝕜 A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A]
    [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [StarRing A] [CStarRing A]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [NormedSpace ℝ H] [IsScalarTower ℝ 𝕜 H] [CompleteSpace H]
    (α : IsometricAction 𝕜 G A) [α.StronglyContinuous]
    (μ : Measure G) [IsProbabilityMeasure μ] [IsHaarMeasure μ] [μ.InnerRegularCompactLTTop] [μ.WeaklyRegular]
    (ρ : A →ₙₐ[𝕜] (H →L[𝕜] H)) (hρ : ∀ a, ‖ρ a‖ ≤ ‖a‖)
    (hstar : ∀ a, ρ (star a) = star (ρ a)) (hiso : ∀ a, ‖ρ a‖ = ‖a‖)
    [Fintype ι] [DecidableEq ι]

local notation "F" => Matrix ι ι C(G, A)
local notation "B" => HaarCrossedProduct α μ
local notation "R" => reducedHaarSubalgebra α μ ρ hρ
local notation "V" => BanachUnitization 𝕜 B
local notation "W" => BanachUnitization 𝕜 R
local notation "U" => Matrix ι ι V
local notation "D" => Matrix ι ι W
local notation "S" => Matrix ι ι 𝕜
local notation "O" => HaarL2 (H := H) μ →L[𝕜] HaarL2 (H := H) μ
local notation "λr" => CovariantRepresentation.integratedHaarAlgHom (haarRegularCovariant α μ ρ hρ) μ

attribute [local instance] reducedAddCommMonoid reducedAddMonoid reducedModule
  compactLiftReducedRing compactLiftSourceUnitizedRing compactLiftUnitizedRing compactLiftUnitizedNormedRing
  compactLiftSourceMatrixMonoid compactLiftTargetMatrixMonoid

local instance projectionLiftSourceSemiring : NonAssocSemiring V :=
  (compactLiftSourceUnitizedRing (α := α) (μ := μ)).toSemiring.toNonAssocSemiring

local instance projectionLiftTargetSemiring : NonAssocSemiring W :=
  (compactLiftUnitizedRing (α := α) (μ := μ) (ρ := ρ) (hρ := hρ)).toSemiring.toNonAssocSemiring

local instance projectionLiftTargetAlgebra : Algebra 𝕜 W :=
  (WithLp.equiv 1 (Unitization 𝕜 ↥R)).algebra 𝕜

def compactRegularMatrixOfKernel : F →ₗ[𝕜] Matrix ι ι R where
  toFun f := f.map fun b => regularHaarComparison α μ ρ hρ (compactHaarClass α μ b)
  map_add' f g := by
    apply Matrix.ext
    intro i j
    exact (congrArg (regularHaarComparison α μ ρ hρ) (map_add (ContinuousMap.toLp 1 μ 𝕜) _ _)).trans
      (map_add (regularHaarComparison α μ ρ hρ) _ _)
  map_smul' c f := by
    apply Matrix.ext
    intro i j
    exact (congrArg (regularHaarComparison α μ ρ hρ) (map_smul (ContinuousMap.toLp 1 μ 𝕜) c _)).trans
      (map_smul (regularHaarComparison α μ ρ hρ) c _)

omit [IsScalarTower ℝ 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [StarRing A] [CStarRing A] in
omit [Fintype ι] [DecidableEq ι] in
theorem denseRange_compactRegularMatrixOfKernel : DenseRange (compactRegularMatrixOfKernel (ι := ι) α μ ρ hρ) :=
  DenseRange.piMap fun _ => DenseRange.piMap fun _ => denseRange_regular_compactHaarClass α μ ρ hρ

local notation "T" => compactRegularMatrixOfKernel (ι := ι) α μ ρ hρ

def compactRegularUnitizedMatrixComparison : U →+* D :=
  (compactRegularUnitizedComparison α μ ρ hρ).toRingHom.mapMatrix

def unitizedMatrixScalar {E : Type*} [NonUnitalNormedRing E] [NormedSpace 𝕜 E]
    [IsScalarTower 𝕜 E E] [SMulCommClass 𝕜 E E] : Matrix ι ι (BanachUnitization 𝕜 E) →+* S :=
  (scalarQuotient 𝕜 (I := E)).toAlgHom.toRingHom.mapMatrix

local notation "M" => compactRegularUnitizedMatrixComparison (ι := ι) α μ ρ hρ
local notation "scalarR" => unitizedMatrixScalar (𝕜 := 𝕜) (ι := ι) (E := R)
local notation "scalarB" => unitizedMatrixScalar (𝕜 := 𝕜) (ι := ι) (E := B)

def regularIdealCoordinate (x : D) : Matrix ι ι R := x.map fun a => (ofLp a).snd

omit [T2Space G] [StarRing A] [CStarRing A] [μ.WeaklyRegular] in
private theorem norm_regularMatrix_include (k : F) :
    ‖M (compactHaarMatrixUnitClass α μ k)‖ = ‖(compactHaarMatrixClass α μ k).map λr‖ := by
  have h (i j : ι) : ‖M (compactHaarMatrixUnitClass α μ k) i j‖₊ =
      ‖((compactHaarMatrixClass α μ k).map λr) i j‖₊ := by
    change ‖compactRegularUnitizedComparison α μ ρ hρ (includeIdeal 𝕜 (I := B)
      (compactHaarClass α μ (k i j)))‖₊ = _
    rw [compactRegularUnitizedComparison_include]
    exact Subtype.ext (includeIdeal_norm 𝕜 (regularHaarComparison α μ ρ hρ (compactHaarClass α μ (k i j))))
  simp only [Matrix.linfty_opNorm_def, h]

omit [T2Space G] [StarRing A] [CStarRing A] [μ.WeaklyRegular] in
theorem norm_compactRegularMatrix_sub (p : D) (f : F) :
    ‖M (compactUnitizedHaarMatrix α μ (scalarR p) f) - p‖ = ‖T f - regularIdealCoordinate α μ ρ hρ p‖ := by
  have h (i j : ι) : ‖(M (compactUnitizedHaarMatrix α μ (scalarR p) f) - p) i j‖₊ =
      ‖(T f - regularIdealCoordinate α μ ρ hρ p) i j‖₊ := by
    apply Subtype.ext
    change ‖compactRegularUnitizedComparison α μ ρ hρ (compactUnitizedHaarMatrix α μ (scalarR p) f i j) -
      p i j‖ = _
    rw [unitization_norm_def]
    change ‖(ofLp (compactRegularUnitizedComparison α μ ρ hρ
      (compactUnitizedHaarMatrix α μ (scalarR p) f i j))).fst - (ofLp (p i j)).fst‖ +
      ‖(ofLp (compactRegularUnitizedComparison α μ ρ hρ
        (compactUnitizedHaarMatrix α μ (scalarR p) f i j))).snd - (ofLp (p i j)).snd‖ = _
    rw [compactRegularUnitizedComparison_apply, compactUnitizedHaarMatrix_apply]
    change ‖(ofLp (p i j)).fst - (ofLp (p i j)).fst‖ + ‖(T f - regularIdealCoordinate α μ ρ hρ p) i j‖ = _
    rw [sub_self, norm_zero, zero_add]
    rfl
  simp only [Matrix.linfty_opNorm_def, h]

omit [T2Space G] [StarRing A] [CStarRing A] [IsProbabilityMeasure μ] [μ.WeaklyRegular] in
theorem norm_compactRegularUnitizedMatrixComparison_le (x : U) : ‖M x‖ ≤ ‖x‖ := by
  rw [Matrix.linfty_opNorm_def, Matrix.linfty_opNorm_def]
  apply NNReal.coe_le_coe.mpr
  apply Finset.sup_mono_fun
  intro i _
  apply Finset.sum_le_sum
  intro j _
  exact NNReal.coe_le_coe.mp (norm_compactRegularUnitizedComparison_le α μ ρ hρ (x i j))

omit [T2Space G] [StarRing A] [CStarRing A] [IsProbabilityMeasure μ] [μ.WeaklyRegular] in
theorem compactRegularUnitizedMatrixComparison_scalar (x : U) : scalarR (M x) = scalarB x := by
  apply Matrix.ext
  intro i j
  change (ofLp (compactRegularUnitizedComparison α μ ρ hρ (x i j))).fst = (ofLp (x i j)).fst
  exact congrArg (fun v : Unitization 𝕜 R => v.fst)
    (compactRegularUnitizedComparison_apply α μ ρ hρ (x i j))

omit [T2Space G] [StarRing A] [CStarRing A] [IsProbabilityMeasure μ] [μ.WeaklyRegular] in
private theorem continuous_compactRegularUnitizedMatrixComparison : Continuous (M : U → D) :=
  continuous_matrix fun i j => (continuous_compactRegularUnitizedComparison α μ ρ hρ).comp
    (continuous_apply_apply i j)

omit [T2Space G] [StarRing A] [CStarRing A] [μ.InnerRegularCompactLTTop] [μ.WeaklyRegular] [Fintype ι] [DecidableEq ι] in
private theorem compactUnitizedHaarMatrix_zero_kernel (s : S) :
    compactUnitizedHaarMatrix α μ s (0 : F) = s.map (scalarSection 𝕜 (I := B)) := by
  apply Matrix.ext
  intro i j
  apply ofLp_injective 1
  have hz : compactHaarClass α μ (0 : C(G, A)) = 0 := _root_.map_zero (ContinuousMap.toLp 1 μ 𝕜)
  exact Unitization.ext rfl hz

omit [T2Space G] [StarRing A] [CStarRing A] [μ.InnerRegularCompactLTTop] [μ.WeaklyRegular] in
private theorem compactUnitizedHaarMatrix_zero_kernel_idempotent {s : S} (hs : s * s = s) :
    let a := compactUnitizedHaarMatrix α μ s (0 : F)
    a * a = a := by
  let a := compactUnitizedHaarMatrix α μ s (0 : F)
  let j : S →+* U := (scalarSection 𝕜 (I := B)).toAlgHom.toRingHom.mapMatrix
  have ha : a = j s := compactUnitizedHaarMatrix_zero_kernel α μ s
  exact (congrArg₂ (fun x y : U => x * y) ha ha).trans
    ((_root_.map_mul j s s).symm.trans ((congrArg j hs).trans ha.symm))

private theorem exists_nonneg_uniform_norm_bound {Z E : Type*} [TopologicalSpace Z] [CompactSpace Z]
    [SeminormedAddCommGroup E] {f : Z → E} (hf : Continuous f) : ∃ C : ℝ, 0 ≤ C ∧ ∀ z, ‖f z‖ ≤ C := by
  obtain ⟨c, hc⟩ := (isCompact_univ.image hf.norm).bddAbove
  exact ⟨max c 0, le_max_right _ _, fun z => (hc ⟨z, mem_univ _, rfl⟩).trans (le_max_left _ _)⟩

omit [IsScalarTower ℝ 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [StarRing A] [CStarRing A] in
omit [DecidableEq ι] in
set_option backward.isDefEq.respectTransparency true in
private theorem exists_relativeHaarSections {Z : Type*} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
    (p : Z → D) (hp : Continuous p) {E : Set Z} (hE : IsClosed E)
    (f₀ : Z → F) (hf₀ : Continuous f₀) {δ : ℝ} (hδ : 0 < δ)
    (hf₀close : ∀ z ∈ E, ‖T (f₀ z) - regularIdealCoordinate α μ ρ hρ (p z)‖ < δ / 2) :
    ∃ f : Z → F, Continuous f ∧ (∀ z ∈ E, f z = f₀ z) ∧
      (∀ z, ‖T (f z) - regularIdealCoordinate α μ ρ hρ (p z)‖ ≤ (Fintype.card ι : ℝ) * δ) := by
  let b (z : Z) : Matrix ι ι R := regularIdealCoordinate α μ ρ hρ (p z)
  have hB : Continuous b := continuous_matrix fun i j =>
    (continuous_unitizedIdealCoordinate (𝕜 := 𝕜) (E := R)).comp (hp.matrix_elem i j)
  let T₀ : C(G, A) →ₗ[𝕜] O :=
    { toFun := fun f => λr (compactHaarClass α μ f)
      map_add' := fun f g => (congrArg λr
        (map_add (ContinuousMap.toLp 1 μ 𝕜) f g)).trans (map_add λr _ _)
      map_smul' := fun c f => (congrArg λr
        (map_smul (ContinuousMap.toLp 1 μ 𝕜) c f)).trans (map_smul λr c _) }
  have hregular : Continuous (regularHaarComparison α μ ρ hρ) :=
    AddMonoidHomClass.continuous_of_bound (regularHaarComparison α μ ρ hρ) 1 fun x =>
      (norm_regularHaarComparison_le α μ ρ hρ x).trans_eq (one_mul _).symm
  have hT : Continuous T₀ := continuous_subtype_val.comp (hregular.comp (ContinuousMap.toLp 1 μ 𝕜).continuous)
  have hb (i j : ι) (z : Z) (hz : z ∈ E) : ‖T₀ (f₀ z i j) - (b z i j).val‖ < δ / 2 :=
    (norm_matrix_entry_le_operator (T (f₀ z) - b z) i j).trans_lt (hf₀close z hz)
  have he (i j : ι) : ∃ f : Z → C(G, A), Continuous f ∧ (∀ z ∈ E, f z = f₀ z i j) ∧
      ∀ z, ‖T₀ (f z) - (b z i j).val‖ < δ := by
    have hpij : Continuous fun z => (b z i j).val := continuous_subtype_val.comp (hB.matrix_elem i j)
    have hfij : Continuous fun z => f₀ z i j := hf₀.matrix_elem i j
    have hTd (z : Z) : (b z i j).val ∈ closure (range T₀) :=
      map_mem_closure continuous_subtype_val (denseRange_regular_compactHaarClass α μ ρ hρ (b z i j))
        (fun _ ⟨v, hv⟩ => ⟨v, congrArg Subtype.val hv⟩)
    exact @exists_family_approximation_through_closure_along 𝕜 Z C(G, A) O _ _ _ _ _ _ _ _
      T₀ hT (fun z => (b z i j).val) hpij E hE (fun z => f₀ z i j) hfij δ hδ hTd (hb i j)
  choose f hf hfE hfδ using he
  let q (z : Z) : F := Matrix.of fun i j => f i j z
  refine ⟨q, continuous_matrix (fun i j => hf i j), fun z hz => Matrix.ext fun i j => hfE i j z hz, fun z => ?_⟩
  exact norm_matrix_le_of_entry_le_operator (T (q z) - b z) δ hδ.le fun i j => (hfδ i j z).le

private theorem norm_near_idempotent_bounds {L : Type*} [NormedRing L] {a p : L} {C δ : ℝ}
    (hp : p * p = p) (hC : ‖p‖ ≤ C) (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hd : ‖a - p‖ < δ) :
    ‖a‖ ≤ C + 1 ∧ ‖a - a * a‖ ≤ δ * (2 * C + 2) := by
  constructor
  · calc
      _ = ‖(a - p) + p‖ := congrArg (fun x : L => ‖x‖) (sub_add_cancel a p).symm
      _ ≤ ‖a - p‖ + ‖p‖ := norm_add_le _ _
      _ ≤ _ := by linarith
  · have hsec : 1 + 2 * ‖p‖ + ‖a - p‖ ≤ 2 * C + 2 := by linarith
    exact (Bost.norm_defect_le_of_idempotent (q := a) hp).trans
      (mul_le_mul hd.le hsec (by positivity) hδ.le)

private theorem norm_idemFix_sub_le_of_close {L : Type*} [NormedRing L] {a p : L} {C δ : ℝ}
    (hp : p * p = p) (hC : ‖p‖ ≤ C) (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hd : ‖a - p‖ < δ)
    (hsmall : δ * (2 * C + 2) ≤ 1 / 8) :
    ‖Bost.idemFix a - p‖ ≤ 2 * (2 * C + 3) * (δ * (2 * C + 2)) + δ := by
  obtain ⟨hnorm, hdef⟩ := norm_near_idempotent_bounds hp hC hδ hδ₁ hd
  have h8 : 8 * ‖a - a * a‖ ≤ 1 := by linarith
  have hnorm' : 2 * ‖a‖ + 1 ≤ 2 * C + 3 := by linarith
  have hnonneg : 0 ≤ 2 * C + 3 := by linarith [norm_nonneg p]
  have hdist : ‖Bost.idemFix a - a‖ ≤ 2 * (2 * C + 3) * (δ * (2 * C + 2)) :=
    (Bost.norm_idemFix_sub_le' h8).trans (calc
      _ ≤ (2 * C + 3) * (2 * (δ * (2 * C + 2))) := mul_le_mul hnorm'
        (mul_le_mul_of_nonneg_left hdef (by norm_num)) (by positivity) hnonneg
      _ = _ := by ring)
  exact (norm_sub_le_norm_sub_add_norm_sub (Bost.idemFix a) a p).trans (add_le_add hdist hd.le)

private theorem map_idemFix_of_summable_of_idempotent {L Q : Type*}
    [NormedRing L] [NormedRing Q] [CompleteSpace L] (f : L →ₙ+* Q) (hf : Continuous f)
    {a : L} {b : Q} (hab : f a = b) (hb : b * b = b)
    (ha : Summable fun n => ‖Bost.tc n • (a - a * a) ^ n‖) : f (Bost.idemFix a) = b :=
  (Bost.map_idemFix_of_summable f hf ha).trans ((congrArg Bost.idemFix hab).trans (Bost.idemFix_of_idem hb))

private theorem map_idemFix_sub_le_of_close {L Q : Type*}
    [NormedRing L] [NormedRing Q] [CompleteSpace L] (f : L →ₙ+* Q) (hf : Continuous f)
    {a : L} {p : Q} {C δ : ℝ} (hp : p * p = p) (hC : ‖p‖ ≤ C) (hδ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hd : ‖f a - p‖ < δ) (hδK : δ * (2 * C + 2) ≤ 1 / 8)
    (ha : Summable fun n => ‖Bost.tc n • (a - a * a) ^ n‖) :
    ‖f (Bost.idemFix a) - p‖ ≤ 2 * (2 * C + 3) * (δ * (2 * C + 2)) + δ :=
  (congrArg (fun b : Q => ‖b - p‖) (Bost.map_idemFix_of_summable f hf ha)).trans_le
    (norm_idemFix_sub_le_of_close hp hC hδ hδ₁ hd hδK)

omit [T2Space G] [StarRing A] [CStarRing A] [μ.WeaklyRegular] in
private theorem norm_regularMatrix_defect (a : U) (f : F)
    (hf : a - a * a = compactHaarMatrixUnitClass α μ f) :
    ‖(compactHaarMatrixClass α μ f).map λr‖ = ‖M a - M a * M a‖ := calc
  _ = ‖M (compactHaarMatrixUnitClass α μ f)‖ := (norm_regularMatrix_include α μ ρ hρ f).symm
  _ = ‖M (a - a * a)‖ := congrArg (fun x : U => ‖M x‖) hf.symm
  _ = _ := congrArg (fun x : D => ‖x‖) ((_root_.map_sub M a (a * a)).trans
    (congrArg (fun x : D => M a - x) (_root_.map_mul M a a)))

omit [μ.WeaklyRegular] in
include hstar hiso in
private theorem compactHaarCorrection_of_coefficients {Z : Type*} [TopologicalSpace Z] [CompactSpace Z]
    (s : Z → S) (f : Z → F) (hs : Continuous s) (hf : Continuous f)
    (hIdem : ∀ z, s z * s z = s z)
    (hDefect : ∀ z, 4 * ‖(compactHaarMatrixClass α μ (compactHaarMatrixDefect α μ (s z) (f z))).map λr‖ ≤ 1 / 2) :
    let a (z : Z) := compactUnitizedHaarMatrix α μ (s z) (f z)
    Continuous (fun z => Bost.idemFix (a z)) ∧
      (∀ z, Bost.idemFix (a z) * Bost.idemFix (a z) = Bost.idemFix (a z)) ∧
      ∀ z, Summable fun n => ‖Bost.tc n • (a z - a z * a z) ^ n‖ := by
  let a (z : Z) := compactUnitizedHaarMatrix α μ (s z) (f z)
  let g (z : Z) := compactHaarMatrixDefect α μ (s z) (f z)
  have ha : Continuous a := continuous_compactUnitizedHaarMatrix α μ hs hf
  have hg (z : Z) : a z - a z * a z = compactHaarMatrixUnitClass α μ (g z) :=
    compactUnitizedHaarMatrix_defect α μ (s z) (f z) (hIdem z)
  obtain ⟨Cs, hCs, hsC⟩ := exists_nonneg_uniform_norm_bound (E := S) hs
  obtain ⟨Cf, hCf, hfC⟩ := exists_nonneg_uniform_norm_bound (E := F) hf
  let Cg : ℝ := Cf + Fintype.card ι * (Cs * Cf + Cs * Cf + Cf * Cf)
  have hCg (z : Z) (i j : ι) : ‖g z i j‖ ≤ Cg := norm_compactHaarMatrixDefect_le α μ (s z) (f z)
    Cs Cf hCs hCf (fun i j => (norm_matrix_entry_le_operator (s z) i j).trans (hsC z))
      (fun i j => (norm_matrix_entry_le_operator (f z) i j).trans (hfC z)) i j
  have hC : 0 ≤ Cg := by dsimp [Cg]; positivity
  obtain ⟨hc, hi⟩ := continuous_compactHaarMatrixIdemFix α μ ρ hρ hstar hiso a ha g hg Cg (1 / 2)
    hC (by norm_num) (by norm_num) hCg hDefect
  refine ⟨hc, hi, fun z => ?_⟩
  exact summable_compactHaarMatrixIdemFix α μ ρ hρ hstar hiso (a z) (g z) (hg z)
    Cg hC (hCg z) ((hDefect z).trans_lt (by norm_num))

omit [μ.WeaklyRegular] in
include hstar hiso in
set_option backward.isDefEq.respectTransparency true in
private theorem compactHaarProjectionCorrection {Z : Type*} [TopologicalSpace Z] [CompactSpace Z]
    (p : Z → D) (hp : Continuous p) (hidem : ∀ z, p z * p z = p z)
    (f : Z → F) (hf : Continuous f) (C δ : ℝ) (hpC : ∀ z, ‖p z‖ ≤ C)
    (hδ : 0 < δ) (hδ_one : δ ≤ 1) (hδK : δ * (2 * C + 2) ≤ 1 / 8)
    (hfclose : ∀ z, ‖T (f z) - regularIdealCoordinate α μ ρ hρ (p z)‖ < δ) :
    let q (z : Z) := Bost.idemFix (compactUnitizedHaarMatrix α μ (scalarR (p z)) (f z))
    Continuous q ∧ (∀ z, q z * q z = q z) ∧ (∀ z, scalarB (q z) = scalarR (p z)) ∧
      (∀ z, ‖M (q z) - p z‖ ≤ 2 * (2 * C + 3) * (δ * (2 * C + 2)) + δ) := by
  let K := 2 * C + 2
  let s (z : Z) : S := scalarR (p z)
  have hS : Continuous s := continuous_matrix fun i j => (scalarQuotient 𝕜 (I := R)).continuous.comp (hp.matrix_elem i j)
  have hs (z : Z) : s z * s z = s z := by
    change scalarR (p z) * scalarR (p z) = scalarR (p z)
    rw [← _root_.map_mul, hidem z]
  have hM : Continuous (M : U → D) := continuous_compactRegularUnitizedMatrixComparison α μ ρ hρ
  let a (z : Z) := compactUnitizedHaarMatrix α μ (s z) (f z)
  let g (z : Z) := compactHaarMatrixDefect α μ (s z) (f z)
  have hg (z : Z) : a z - a z * a z = compactHaarMatrixUnitClass α μ (g z) :=
    compactUnitizedHaarMatrix_defect α μ (s z) (f z) (hs z)
  have hd (z : Z) : ‖M (a z) - p z‖ < δ := (norm_compactRegularMatrix_sub α μ ρ hρ (p z) (f z)).trans_lt (hfclose z)
  have hdef (z : Z) : ‖M (a z) - M (a z) * M (a z)‖ ≤ δ * K :=
    (norm_near_idempotent_bounds (hidem z) (hpC z) hδ hδ_one (hd z)).2
  have hsred (z : Z) : 4 * ‖(compactHaarMatrixClass α μ (g z)).map λr‖ ≤ 1 / 2 := by
    rw [norm_regularMatrix_defect α μ ρ hρ (a z) (g z) (hg z)]
    linarith [hdef z, hδK]
  obtain ⟨hc, hi, hsum⟩ := compactHaarCorrection_of_coefficients α μ ρ hρ hstar hiso s f hS hf hs hsred
  let : CompleteSpace U := inferInstanceAs (CompleteSpace (ι → ι → V))
  refine ⟨hc, hi, ?_, ?_⟩
  · intro z
    have hscont : Continuous (scalarB : U → S) := continuous_matrix fun i j =>
      (scalarQuotient 𝕜 (I := B)).continuous.comp (continuous_apply_apply i j)
    exact map_idemFix_of_summable_of_idempotent (RingHom.toNonUnitalRingHom scalarB) hscont
      (a := a z) rfl (hs z) (hsum z)
  · intro z
    exact map_idemFix_sub_le_of_close (RingHom.toNonUnitalRingHom M) hM
      (hidem z) (hpC z) hδ hδ_one (hd z) hδK (hsum z)

private theorem exists_compactProjection_liftTolerance {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ δ * (2 * C + 2) ≤ 1 / 8 ∧
      2 * (2 * C + 3) * (δ * (2 * C + 2)) + δ < ε := by
  let η := min ε 1
  let K := 2 * C + 2
  let N := 2 * C + 3
  let δ := η / (32 * N * K)
  have hη : 0 < η := lt_min hε zero_lt_one
  have hη₁ : η ≤ 1 := min_le_right _ _
  have hδ : 0 < δ := div_pos hη (by dsimp [N, K]; positivity)
  have hδ_small : δ ≤ η / 32 := by
    dsimp only [δ]
    exact div_le_div_of_nonneg_left hη.le (by norm_num) (by dsimp [N, K]; nlinarith)
  have hδNK : δ * N * K = η / 32 := by dsimp [δ, N, K]; field_simp
  have hδK : δ * K ≤ η / 32 := calc
    _ ≤ δ * N * K := mul_le_mul_of_nonneg_right
      (by simpa using mul_le_mul_of_nonneg_left (show 1 ≤ N by dsimp [N]; linarith) hδ.le)
      (by dsimp [K]; positivity)
    _ = _ := hδNK
  have hbound : 2 * N * (δ * K) = η / 16 := by linear_combination 2 * hδNK
  refine ⟨δ, hδ, by linarith, by change δ * K ≤ _; linarith, ?_⟩
  change 2 * N * (δ * K) + δ < ε
  rw [hbound]
  linarith [min_le_left ε 1]

private theorem assembleRelativeProjectionFamily {Source Target Kernel Coeff Scalar Z : Type*}
    [TopologicalSpace Z] [TopologicalSpace Source] [TopologicalSpace Kernel] [Mul Source]
    [NormedAddCommGroup Target] [NormedAddCommGroup Coeff]
    (p : Z → Target) (coordinates : Target → Coeff) (mapKernel : Kernel → Coeff)
    (sourceScalar : Source → Scalar) (targetScalar : Target → Scalar) (compare : Source → Target)
    (corrected : Z → Kernel → Source) {X : Set Z} {δe δ η ε : ℝ}
    (approximate : ∀ f₀ : Z → Kernel, Continuous f₀ →
      (∀ z ∈ X, ‖mapKernel (f₀ z) - coordinates (p z)‖ < δe / 2) →
      ∃ f : Z → Kernel, Continuous f ∧ (∀ z ∈ X, f z = f₀ z) ∧
        ∀ z, ‖mapKernel (f z) - coordinates (p z)‖ < δ)
    (correct : ∀ f : Z → Kernel, Continuous f →
      (∀ z, ‖mapKernel (f z) - coordinates (p z)‖ < δ) →
      let q (z : Z) := corrected z (f z)
      Continuous q ∧ (∀ z, q z * q z = q z) ∧ (∀ z, sourceScalar (q z) = targetScalar (p z)) ∧
        ∀ z, ‖compare (q z) - p z‖ ≤ η)
    (hε : η < ε) (f₀ : Z → Kernel) (hf₀ : Continuous f₀)
    (hf₀close : ∀ z ∈ X, ‖mapKernel (f₀ z) - coordinates (p z)‖ < δe / 2) :
    ∃ q : Z → Source, Continuous q ∧ (∀ z, q z * q z = q z) ∧
      (∀ z, sourceScalar (q z) = targetScalar (p z)) ∧
      (∀ z ∈ X, q z = corrected z (f₀ z)) ∧ ∀ z, ‖compare (q z) - p z‖ < ε := by
  obtain ⟨f, hf, hfX, hfδ⟩ := approximate f₀ hf₀ hf₀close
  obtain ⟨hc, hi, hs, hclose⟩ := correct f hf hfδ
  exact ⟨fun z => corrected z (f z), hc, hi, hs,
    fun z hz => congrArg (corrected z) (hfX z hz), fun z => (hclose z).trans_lt hε⟩

include hstar hiso in
set_option backward.isDefEq.respectTransparency true in
theorem exists_compactHaarProjectionLift_along {Z : Type*} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
    (p : Z → D) (hp : Continuous p) (hidem : ∀ z, p z * p z = p z)
    {E : Set Z} (hE : IsClosed E) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (f₀ : Z → F), Continuous f₀ →
      (∀ z ∈ E, ‖T (f₀ z) - regularIdealCoordinate α μ ρ hρ (p z)‖ < δ / 2) →
      ∃ q : Z → U, Continuous q ∧ (∀ z, q z * q z = q z) ∧
        (∀ z, scalarB (q z) = scalarR (p z)) ∧
        (∀ z ∈ E, q z = Bost.idemFix (compactUnitizedHaarMatrix α μ (scalarR (p z)) (f₀ z))) ∧
        (∀ z, ‖M (q z) - p z‖ < ε) := by
  obtain ⟨C, hC, hpC⟩ := exists_nonneg_uniform_norm_bound (E := D) hp
  obtain ⟨δ, hδ, hδ_one, hδK, hbudget⟩ := exists_compactProjection_liftTolerance hC hε
  let δe := δ / ((Fintype.card ι : ℝ) + 1)
  have hδe : 0 < δe := div_pos hδ (by positivity)
  have hcard : (Fintype.card ι : ℝ) * δe < δ := by
    have he : ((Fintype.card ι : ℝ) + 1) * δe = δ := by dsimp [δe]; field_simp
    linarith [he]
  refine ⟨δe, hδe, fun f₀ hf₀ hf₀close => ?_⟩
  let coordinates : D → Matrix ι ι R := regularIdealCoordinate α μ ρ hρ
  let corrected (z : Z) (k : F) : U := Bost.idemFix (compactUnitizedHaarMatrix α μ (scalarR (p z)) k)
  refine assembleRelativeProjectionFamily (δ := δ) p coordinates T scalarB scalarR M corrected
    ?_ ?_ hbudget f₀ hf₀ hf₀close
  · intro k hk hkclose
    obtain ⟨f, hf, hfE, hfδ⟩ := exists_relativeHaarSections α μ ρ hρ p hp hE k hk hδe hkclose
    exact ⟨f, hf, hfE, fun z => (hfδ z).trans_lt hcard⟩
  · intro f hf hfclose
    exact compactHaarProjectionCorrection α μ ρ hρ hstar hiso p hp hidem f hf C δ
      hpC hδ hδ_one hδK hfclose

include hstar hiso in
set_option backward.isDefEq.respectTransparency true in
theorem exists_compactHaarProjectionLift {Z : Type*} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
    (p : Z → D) (hp : Continuous p) (hidem : ∀ z, p z * p z = p z)
    {E : Set Z} (hE : IsClosed E) (hscalar : ∀ z ∈ E, regularIdealCoordinate α μ ρ hρ (p z) = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ q : Z → U, Continuous q ∧ (∀ z, q z * q z = q z) ∧
      (∀ z, scalarB (q z) = scalarR (p z)) ∧
      (∀ z ∈ E, q z = compactUnitizedHaarMatrix α μ (scalarR (p z)) 0 ∧ M (q z) = p z) ∧
      (∀ z, ‖M (q z) - p z‖ < ε) := by
  obtain ⟨δ, hδ, hlift⟩ := exists_compactHaarProjectionLift_along α μ ρ hρ hstar hiso p hp hidem hE hε
  have hnorm0 (z : Z) (hz : z ∈ E) : ‖T (0 : F) - regularIdealCoordinate α μ ρ hρ (p z)‖ = 0 :=
    (congrArg (fun x : Matrix ι ι R => ‖x‖)
      ((congrArg₂ (fun x y : Matrix ι ι R => x - y) (_root_.map_zero T) (hscalar z hz)).trans (sub_zero _))).trans norm_zero
  obtain ⟨q, hq, hqi, hs, hqE, hclose⟩ := hlift (fun _ => 0) continuous_const
    (fun z hz => (hnorm0 z hz).trans_lt (half_pos hδ))
  refine ⟨q, hq, hqi, hs, fun z hz => ?_, hclose⟩
  let a := compactUnitizedHaarMatrix α μ (scalarR (p z)) (0 : F)
  have hsi : scalarR (p z) * scalarR (p z) = scalarR (p z) :=
    (_root_.map_mul scalarR (p z) (p z)).symm.trans (congrArg scalarR (hidem z))
  have hai : a * a = a := compactUnitizedHaarMatrix_zero_kernel_idempotent α μ hsi
  have he : M a = p z := sub_eq_zero.mp (norm_eq_zero.mp
    ((norm_compactRegularMatrix_sub α μ ρ hρ (p z) (0 : F)).trans (hnorm0 z hz)))
  have hqa : q z = a := (hqE z hz).trans (Bost.idemFix_of_idem hai)
  exact ⟨hqa, (congrArg M hqa).trans he⟩

private theorem exists_compactProjection_homotopyTolerance {C : ℝ} (hC : 0 ≤ C) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ 4 * (ε * (2 * C + 2)) < 1 := by
  let ε : ℝ := (16 * (2 * C + 2))⁻¹
  refine ⟨ε, inv_pos.mpr (by positivity), inv_le_one_of_one_le₀ (by linarith), ?_⟩
  have h : 4 * (ε * (2 * C + 2)) = 1 / 4 := by
    dsimp [ε]
    field_simp; ring
  rw [h]
  norm_num

private theorem norm_closeProjection_homotopyBound {L : Type*} [NormedRing L] {x y : L} {C ε : ℝ}
    (hx : ‖x‖ ≤ C) (hd : ‖y - x‖ < ε) (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hbound : 4 * (ε * (2 * C + 2)) < 1) :
    4 * (‖y - x‖ * (1 + 2 * ‖x‖ + ‖y - x‖)) < 1 := by
  have he : 1 + 2 * ‖x‖ + ‖y - x‖ ≤ 2 * C + 2 := by linarith
  exact (mul_le_mul_of_nonneg_left (mul_le_mul hd.le he (by positivity) hε.le) (by norm_num)).trans_lt hbound

open scoped unitInterval in
include hstar hiso in
set_option backward.isDefEq.respectTransparency true in
theorem exists_compactHaarProjectionHomotopy {Z : Type*} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
    (p : Z → D) (hp : Continuous p) (hidem : ∀ z, p z * p z = p z)
    {E : Set Z} (hE : IsClosed E) (hscalar : ∀ z ∈ E, regularIdealCoordinate α μ ρ hρ (p z) = 0) :
    ∃ (q : Z → U) (K : I × Z → D), Continuous q ∧ (∀ z, q z * q z = q z) ∧
      (∀ z, scalarB (q z) = scalarR (p z)) ∧
      (∀ z ∈ E, q z = compactUnitizedHaarMatrix α μ (scalarR (p z)) 0) ∧
      Continuous K ∧ (∀ z, K z * K z = K z) ∧ (∀ z, K (0, z) = p z) ∧
      (∀ z, K (1, z) = M (q z)) ∧ (∀ z ∈ E, ∀ t, K (t, z) = p z) := by
  obtain ⟨C, hC, hpC⟩ := exists_nonneg_uniform_norm_bound (E := D) hp
  obtain ⟨ε, hε, hε₁, hbound⟩ := exists_compactProjection_homotopyTolerance hC
  obtain ⟨q, hq, hqidem, hqscalar, hqE, hclose⟩ :=
    exists_compactHaarProjectionLift α μ ρ hρ hstar hiso p hp hidem hE hscalar hε
  have hM : Continuous (M : U → D) := continuous_compactRegularUnitizedMatrixComparison α μ ρ hρ
  have hMidem (z : Z) : M (q z) * M (q z) = M (q z) :=
    (_root_.map_mul M (q z) (q z)).symm.trans (congrArg M (hqidem z))
  have hsmall (z : Z) : 4 * (‖M (q z) - p z‖ * (1 + 2 * ‖p z‖ + ‖M (q z) - p z‖)) < 1 :=
    norm_closeProjection_homotopyBound (hpC z) (hclose z) hε hε₁ hbound
  let : CompleteSpace D := inferInstanceAs (CompleteSpace (ι → ι → W))
  have hMq : Continuous (fun z : Z => M (q z)) := hM.comp hq
  obtain ⟨K, hK, hKi, hK0, hK1, hKE⟩ := exists_nearbyIdempotentHomotopy (𝕜 := 𝕜) (A := D) (Z := Z)
    (p := p) (q := fun z => M (q z)) hp hMq hidem hMidem hsmall
  exact ⟨q, K, hq, hqidem, hqscalar, fun z hz => (hqE z hz).1, hK, hKi, hK0, hK1,
    fun z hz t => hKE z t (hqE z hz).2.symm⟩

end Bost.LocallyCompact
