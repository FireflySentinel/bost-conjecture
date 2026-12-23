module

public import Bost.LocallyCompact.HaarSuspension
public import Bost.LocallyCompact.HaarPathIdempotentGluing

@[expose] public section

noncomputable section
open scoped unitInterval Matrix.Norms.Operator NNReal
open scoped Bost.LocallyCompact.HaarCrossedProduct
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
local notation "HaarSusp" => HaarCrossedProduct (suspensionAction α) μ
local notation "SuspHaar" => suspensionSectionType (𝕜 := 𝕜) (A := Fiber)

local instance haarRealNormedSpace : NormedSpace ℝ Fiber := inferInstanceAs (NormedSpace ℝ (Lp A 1 μ))
local instance haarRealScalar : IsScalarTower ℝ 𝕜 Fiber := inferInstanceAs (IsScalarTower ℝ 𝕜 (Lp A 1 μ))
local instance haarRealTower : IsScalarTower ℝ Fiber Fiber where
  smul_assoc r x y := by
    change (r • x) * y = r • (x * y)
    rw [RCLike.real_smul_eq_coe_smul (K := 𝕜) r x, RCLike.real_smul_eq_coe_smul (K := 𝕜) r (x * y),
      smul_mul_assoc]
local instance haarRealComm : SMulCommClass ℝ Fiber Fiber where
  smul_comm r x y := by
    change r • (x * y) = x * (r • y)
    rw [RCLike.real_smul_eq_coe_smul (K := 𝕜) r y, RCLike.real_smul_eq_coe_smul (K := 𝕜) r (x * y),
      mul_smul_comm]

def evaluateSuspendedHaar (t : I) : SuspHaar →ₙₐ[𝕜] Fiber :=
  (evaluateSection (𝕜 := 𝕜) t).comp suspensionInclusion

omit [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] in
omit [IsScalarTower ℝ 𝕜 A] in
theorem norm_evaluateSuspendedHaar_le (t : I) (x : SuspHaar) :
    ‖evaluateSuspendedHaar α μ t x‖ ≤ ‖x‖ :=
  x.val.norm_coe_le_norm t

variable {ι : Type} [Fintype ι] [DecidableEq ι]

local notation "S" => Matrix ι ι (BanachUnitization 𝕜 HaarSusp)
local notation "T" => Matrix ι ι (BanachUnitization 𝕜 SuspHaar)
local notation "P" => Matrix ι ι (BanachUnitization 𝕜 Path)
local notation "F" => Matrix ι ι (BanachUnitization 𝕜 Fiber)
local notation "E" => evaluateUnitizedPathMatrix (ι := ι) α μ
local notation "J" => matrixAlgebraMap (ι := ι) (unitizedComparison (haarSuspensionInclusion α μ))
local notation "M" => matrixAlgebraMap (ι := ι) (unitizedComparison (haarSuspensionComparison α μ))
local notation "Q" => matrixAlgebraMap (ι := ι) (ContinuousAlgHom.toAlgHom (scalarQuotient 𝕜 («I» := HaarSusp)))
local notation "Sec" => matrixAlgebraMap (ι := ι) (ContinuousAlgHom.toAlgHom (scalarSection 𝕜 («I» := Fiber)))

def evaluateUnitizedSuspendedHaar (t : I) : T →ₐ[𝕜] F :=
  matrixAlgebraMap (unitizedComparison (evaluateSuspendedHaar α μ t))

theorem continuous_evaluateUnitizedSuspendedHaar (t : I) :
    Continuous (evaluateUnitizedSuspendedHaar (ι := ι) α μ t) :=
  continuous_matrixAlgebraMap _ (continuous_unitizedComparison (evaluateSuspendedHaar α μ t)
    ((continuous_evaluateSection (𝕜 := 𝕜) (A := Fiber) t).comp continuous_subtype_val))

theorem norm_evaluateUnitizedSuspendedHaar_le (t : I) (x : T) :
    ‖evaluateUnitizedSuspendedHaar α μ t x‖ ≤ ‖x‖ := by
  have hEntry (i j : ι) : ‖evaluateUnitizedSuspendedHaar α μ t x i j‖₊ ≤ ‖x i j‖₊ :=
    norm_unitizedComparison_le _ (norm_evaluateSuspendedHaar_le α μ t) (x i j)
  have h : ‖evaluateUnitizedSuspendedHaar α μ t x‖₊ ≤ ‖x‖₊ := by
    rw [Matrix.linfty_opNNNorm_def, Matrix.linfty_opNNNorm_def]
    exact Finset.sup_mono_fun fun i _ => Finset.sum_le_sum fun j _ => hEntry i j
  exact h

theorem evaluateUnitizedSuspendedHaar_jointlyInjective {x y : T}
    (h : ∀ t, evaluateUnitizedSuspendedHaar α μ t x=evaluateUnitizedSuspendedHaar α μ t y) :
    x=y := by
  apply Matrix.ext
  intro i j
  apply ofLp_injective 1
  have he (t : I) :=
    congrArg (fun z : F => ofLp (z i j)) (h t)
  simp only [evaluateUnitizedSuspendedHaar,matrixAlgebraMap_apply,unitizedComparison_apply] at he
  apply Unitization.ext
  · have h₀ := congrArg (fun w : Unitization 𝕜 Fiber => w.fst) (he 0)
    exact h₀
  · apply Subtype.ext
    refine ContinuousMap.ext (fun t => ?_)
    have h₁ := congrArg (fun w : Unitization 𝕜 Fiber => w.snd) (he t)
    exact h₁

theorem evaluateUnitizedSuspendedHaar_compare (t : I) (x : S) :
    evaluateUnitizedSuspendedHaar α μ t ((M) x)=(E) t ((J) x) := by
  apply Matrix.ext
  intro i j
  apply ofLp_injective 1
  simp only [evaluateUnitizedSuspendedHaar,matrixAlgebraMap_apply,evaluateUnitizedPathMatrix,
    unitizedComparison_apply]
  rfl

theorem haarSuspensionMatrixIncl_isometry : Isometry (J) := by
  apply AddMonoidHomClass.isometry_of_norm
  intro a
  have hEntry (i j : ι) : ‖(J) a i j‖₊=‖a i j‖₊ := by
    apply NNReal.eq
    rw [coe_nnnorm, coe_nnnorm, matrixAlgebraMap_apply,unitization_norm_def,unitization_norm_def,unitizedComparison_apply]
    change ‖(ofLp (a i j)).fst‖+‖haarSuspensionInclusion α μ (ofLp (a i j)).snd‖ =
      ‖(ofLp (a i j)).fst‖+‖(ofLp (a i j)).snd‖
    exact congrArg (‖(ofLp (a i j)).fst‖+·)
      ((haarSuspensionInclusion_isometry α μ).norm_map_of_map_zero (map_zero _) (ofLp (a i j)).snd)
  have he : ‖(J) a‖₊=‖a‖₊ := by simp only [Matrix.linfty_opNNNorm_def,hEntry]
  exact congrArg (fun r : ℝ≥0 => (r : ℝ)) he

theorem evaluateHaarSuspensionMatrix_zero (x : S) :
    (E) 0 ((J) x)=(Sec) ((Q) x) := by
  apply Matrix.ext
  intro i j
  apply ofLp_injective 1
  simp only [evaluateUnitizedPathMatrix,matrixAlgebraMap_apply,unitizedComparison_apply]
  exact Unitization.ext rfl (evaluate_haarSuspensionInclusion_zero α μ (ofLp (x i j)).snd)

theorem evaluateHaarSuspensionMatrix_one (x : S) :
    (E) 1 ((J) x)=(Sec) ((Q) x) := by
  apply Matrix.ext
  intro i j
  apply ofLp_injective 1
  simp only [evaluateUnitizedPathMatrix,matrixAlgebraMap_apply,unitizedComparison_apply]
  exact Unitization.ext rfl (evaluate_haarSuspensionInclusion_one α μ (ofLp (x i j)).snd)

theorem exists_suspendedMatrix_preimage (x : P) (r : Matrix ι ι 𝕜)
    (h₀ : (E) 0 x=(Sec) r) (h₁ : (E) 1 x=(Sec) r) :
    ∃ p : S, (J) p=x ∧ (Q) p=r := by
  have hs (i j : ι) (t : I) (h : (E) t x=(Sec) r) :
      (⟨(ofLp (x i j)).fst,evaluatePathAt α μ t (ofLp (x i j)).snd⟩ : Unitization 𝕜 Fiber)=
        ⟨r i j,0⟩ := by
    have h' := congrArg (fun w : F => ofLp (w i j)) h
    simp only [evaluateUnitizedPathMatrix,matrixAlgebraMap_apply,unitizedComparison_apply] at h'
    exact h'
  have hEntry (i j : ι) : ∃ a : HaarSusp, haarSuspensionInclusion α μ a=(ofLp (x i j)).snd :=
    exists_haarSuspensionInclusion_preimage α μ (ofLp (x i j)).snd
      (by have e := congrArg (fun w : Unitization 𝕜 Fiber => w.snd) (hs i j 0 h₀); exact e)
      (by have e := congrArg (fun w : Unitization 𝕜 Fiber => w.snd) (hs i j 1 h₁); exact e)
  choose a ha using hEntry
  let p : S := Matrix.of fun i j => toLp 1 ⟨r i j,a i j⟩
  refine ⟨p,Matrix.ext fun i j => ?_,rfl⟩
  apply ofLp_injective 1
  simp only [matrixAlgebraMap_apply,unitizedComparison_apply,p,Matrix.of_apply]
  have e := congrArg (fun w : Unitization 𝕜 Fiber => w.fst) (hs i j 0 h₀)
  exact Unitization.ext e.symm (ha i j)

private theorem idemFix_map_of_idempotent {Source Target : Type*} [Ring Source] [NormedRing Target]
    (f : Source →+* Target) {x : Source} (hx : x * x = x) : Bost.idemFix (f x) = f x :=
  Bost.idemFix_of_idem ((map_mul f x x).symm.trans (congrArg f hx))

private theorem haarSuspensionCorrection_endpoint (a : S) (t : I)
    (ha : smallHaarPathDefect α μ ((J) a)) (ht : (E) t ((J) a) = (Sec) ((Q) a))
    (hs : (Q) a * (Q) a = (Q) a) :
    (E) t (haarPathIdempotentCorrection α μ ⟨(J) a, ha⟩) = (Sec) ((Q) a) := by
  calc
    _ = Bost.idemFix ((E) t ((J) a)) := evaluate_haarPathIdempotentCorrection α μ ⟨(J) a, ha⟩ t
    _ = Bost.idemFix ((Sec) ((Q) a)) := congrArg Bost.idemFix ht
    _ = _ := idemFix_map_of_idempotent (Sec).toRingHom hs

private theorem haarSuspensionCorrection_compare {a p : S}
    (ha : smallHaarPathDefect α μ ((J) a)) (hp : (J) p = haarPathIdempotentCorrection α μ ⟨(J) a, ha⟩)
    (hDefect : 4 * ‖(M) a - (M) a * (M) a‖ < 1) : (M) p = Bost.idemFix ((M) a) := by
  apply evaluateUnitizedSuspendedHaar_jointlyInjective α μ
  intro t
  let e : T →ₐ[𝕜] F := evaluateUnitizedSuspendedHaar (ι := ι) α μ t
  calc
    e ((M) p) = (E) t ((J) p) := evaluateUnitizedSuspendedHaar_compare α μ t p
    _ = (E) t (haarPathIdempotentCorrection α μ ⟨(J) a, ha⟩) := congrArg ((E) t) hp
    _ = Bost.idemFix ((E) t ((J) a)) := evaluate_haarPathIdempotentCorrection α μ ⟨(J) a, ha⟩ t
    _ = Bost.idemFix (e ((M) a)) := congrArg Bost.idemFix (evaluateUnitizedSuspendedHaar_compare α μ t a).symm
    _ = e (Bost.idemFix ((M) a)) :=
      (Bost.map_idemFix e.toRingHom.toNonUnitalRingHom (continuous_evaluateUnitizedSuspendedHaar α μ t) hDefect).symm

private theorem haarSuspensionCorrection_fixed {a p : S}
    (ha : smallHaarPathDefect α μ ((J) a)) (hp : (J) p = haarPathIdempotentCorrection α μ ⟨(J) a, ha⟩)
    (hIdem : a * a = a) : p = a := by
  apply (haarSuspensionMatrixIncl_isometry (ι := ι) α μ).injective
  apply evaluateUnitizedPathMatrix_jointlyInjective α μ
  intro t
  calc
    (E) t ((J) p) = (E) t (haarPathIdempotentCorrection α μ ⟨(J) a, ha⟩) := congrArg ((E) t) hp
    _ = Bost.idemFix ((E) t ((J) a)) := evaluate_haarPathIdempotentCorrection α μ ⟨(J) a, ha⟩ t
    _ = _ := idemFix_map_of_idempotent (((E) t).toRingHom.comp (J).toRingHom) hIdem

variable {Z : Type*} [TopologicalSpace Z]

theorem exists_haarSuspensionMatrixCorrection (a : Z → S) (ha : Continuous a)
    (hScalar : ∀ z, (Q) (a z)*(Q) (a z)=(Q) (a z))
    (hDefect : ∀ z, 4*‖(M) (a z)-(M) (a z)*(M) (a z)‖ < 1) :
    ∃ p : Z → S, Continuous p ∧ (∀ z, p z*p z=p z) ∧
      (∀ z, (Q) (p z)=(Q) (a z)) ∧ (∀ z, (M) (p z)=Bost.idemFix ((M) (a z))) ∧
      ∀ z, a z*a z=a z → p z=a z := by
  have hSmall (z : Z) : smallHaarPathDefect α μ ((J) (a z)) := by
    intro t
    rw [← evaluateUnitizedSuspendedHaar_compare α μ t (a z),← map_mul,← map_sub]
    exact (mul_le_mul_of_nonneg_left (norm_evaluateUnitizedSuspendedHaar_le α μ t _) (by norm_num)).trans_lt
      (hDefect z)
  let X (z : Z) : {x : P // smallHaarPathDefect α μ x} := ⟨(J) (a z),hSmall z⟩
  let B (z : Z) : P := haarPathIdempotentCorrection α μ (X z)
  have hB : Continuous B := (continuous_haarPathIdempotentCorrection α μ).comp
    (((haarSuspensionMatrixIncl_isometry (ι := ι) α μ).continuous.comp ha).subtype_mk _)
  have hIdem (z : Z) : B z * B z=B z := haarPathIdempotentCorrection_mul_self α μ (X z)
  have hEval₀ (z : Z) : (E) 0 (B z)=(Sec) ((Q) (a z)) :=
    haarSuspensionCorrection_endpoint α μ (a z) 0 (hSmall z) (evaluateHaarSuspensionMatrix_zero α μ (a z)) (hScalar z)
  have hEval₁ (z : Z) : (E) 1 (B z)=(Sec) ((Q) (a z)) :=
    haarSuspensionCorrection_endpoint α μ (a z) 1 (hSmall z) (evaluateHaarSuspensionMatrix_one α μ (a z)) (hScalar z)
  choose p hp hpScalar using fun z => exists_suspendedMatrix_preimage α μ (B z) ((Q) (a z))
    (hEval₀ z) (hEval₁ z)
  have hJ := haarSuspensionMatrixIncl_isometry (ι := ι) α μ
  refine ⟨p,hJ.isEmbedding.continuous_iff.mpr ?_,?_,hpScalar,?_,?_⟩
  · change Continuous (fun z => (J) (p z))
    simpa only [hp] using hB
  · intro z
    apply hJ.injective
    rw [map_mul,hp,hIdem]
  · intro z
    exact haarSuspensionCorrection_compare α μ (hSmall z) (hp z) (hDefect z)
  · intro z hz
    exact haarSuspensionCorrection_fixed α μ (hSmall z) (hp z) hz

end Bost.LocallyCompact.HaarCrossedProduct
