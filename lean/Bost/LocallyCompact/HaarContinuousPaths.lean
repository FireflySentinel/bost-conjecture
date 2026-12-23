module

public import Bost.LocallyCompact.HaarWeightedPath
public import Bost.LocallyCompact.HaarCoefficientComposition
public import Bost.LocallyCompact.HaarHomotopyFamily
public import Bost.Analytic.SectionDensity

@[expose] public section

noncomputable section
open scoped unitInterval
open Filter MeasureTheory MeasureTheory.Measure Topology TopologicalSpace
open Bost.Analytic

namespace Bost.LocallyCompact.HaarCrossedProduct

variable {𝕜 : Type} {G A : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [NormedSpace ℝ A] [IsScalarTower ℝ 𝕜 A]
    [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
    [CompleteSpace A]
    (α : IsometricAction 𝕜 G A) [α.StronglyContinuous]
    (μ : Measure G) [IsMulLeftInvariant μ] [SFinite μ]

local notation "SectionAction" => sectionAction (J := I) α
local notation "Path" => HaarCrossedProduct (SectionAction) μ
local notation "Fiber" => HaarCrossedProduct α μ


def evaluateSection (t : I) : C(I, A) →ₙₐ[𝕜] A where
  toFun a := a t
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_smul' _ _ := rfl

omit [NormedSpace ℝ A] [IsScalarTower ℝ 𝕜 A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [CompleteSpace A] in
theorem continuous_evaluateSection (t : I) : Continuous (evaluateSection (𝕜 := 𝕜) (A := A) t) :=
  continuous_eval_const t

def evaluatePathAt (t : I) : Path →ₙₐ[𝕜] Fiber :=
  familyAt (α := (SectionAction)) (β := α) (μ := μ) evaluateSection
    (continuous_eval.comp (continuous_snd.prodMk continuous_fst)) (fun _ _ _ => rfl) t

omit [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] in
omit [IsScalarTower ℝ 𝕜 A] in
theorem continuous_evaluatePathAt :
    Continuous fun p : I × Path => evaluatePathAt α μ p.1 p.2 :=
  continuous_familyAt (α := (SectionAction)) (β := α) (μ := μ) evaluateSection
    (continuous_eval.comp (continuous_snd.prodMk continuous_fst))
    (fun t a => a.norm_coe_le_norm t) (fun _ _ _ => rfl)

omit [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] in
omit [IsScalarTower ℝ 𝕜 A] in
theorem continuous_evaluatePathAt_member (t : I) : Continuous (evaluatePathAt α μ t) :=
  continuous_mapCoefficients (α := SectionAction) (β := α) (μ := μ) (evaluateSection (𝕜 := 𝕜) t)
    (continuous_evaluateSection t) (fun _ _ => rfl)

def evaluatePath : Path →ₙₐ[𝕜] C(I, Fiber) :=
  WeightedHaarCrossedProduct.continuousPathAlgHom (evaluatePathAt α μ)
    (continuous_evaluatePathAt α μ)

omit [IsScalarTower ℝ 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] in
@[simp] theorem evaluatePath_apply (a : Path) (t : I) :
    evaluatePath α μ a t=evaluatePathAt α μ t a := rfl

omit [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] in
omit [IsScalarTower ℝ 𝕜 A] in
theorem evaluatePathAt_ae (a : Path) (t : I) :
    (evaluatePathAt α μ t a : G → A)=ᵐ[μ] fun g => a g t :=
  coe_mapCoefficients (α := SectionAction) (β := α) (μ := μ) (evaluateSection (𝕜 := 𝕜) t)
    (continuous_evaluateSection t) (fun _ _ => rfl) a

omit [IsScalarTower ℝ 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] in
theorem norm_evaluatePath_le (a : Path) : ‖evaluatePath α μ a‖ ≤ ‖a‖ := by
  apply (ContinuousMap.norm_le _ (norm_nonneg a)).mpr
  intro t
  exact norm_mapCoefficients_le (α := SectionAction) (β := α) (μ := μ)
    (evaluateSection (𝕜 := 𝕜) t) (continuous_evaluateSection t)
    (fun _ _ => rfl) (fun b => b.norm_coe_le_norm t) a

omit [IsScalarTower ℝ 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] in
theorem continuous_evaluatePath : Continuous (evaluatePath α μ) :=
  AddMonoidHomClass.continuous_of_bound (evaluatePath α μ) 1
    (fun x => by rw [one_mul]; exact norm_evaluatePath_le α μ x)

omit [IsScalarTower ℝ 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] in
theorem evaluatePath_injective : Function.Injective (evaluatePath α μ) := by
  intro a b h
  obtain ⟨s, hs, hd⟩ := exists_countable_dense I
  have hpoint (t : I) : ∀ᵐ g ∂μ, a g t=b g t := by
    have he : evaluatePathAt α μ t a=evaluatePathAt α μ t b :=
      congrArg (fun u : C(I, Fiber) => u t) h
    filter_upwards [evaluatePathAt_ae α μ a t, evaluatePathAt_ae α μ b t] with g ha hb
    exact ha.symm.trans ((congrArg (fun u : Fiber => u g) he).trans hb)
  have hall : ∀ᵐ g ∂μ, ∀ t ∈ s, a g t=b g t :=
    (ae_ball_iff hs).mpr (fun t _ => hpoint t)
  apply HaarCrossedProduct.ext
  filter_upwards [hall] with g hg
  apply ContinuousMap.ext
  intro t
  have hClosed : IsClosed {u : I | a g u=b g u} := isClosed_eq (a g).continuous (b g).continuous
  have hClosure : closure s ⊆ {u : I | a g u=b g u} := hClosed.closure_subset_iff.mpr hg
  exact hClosure (hd t)

def separatedCoefficient (φ : C(I, 𝕜)) : A →L[𝕜] C(I, A) :=
  let l : A →ₗ[𝕜] C(I, A) :=
    { toFun := fun a => ⟨fun t => φ t • a, φ.continuous.smul continuous_const⟩
      map_add' := fun a b => ContinuousMap.ext fun t => smul_add (φ t) a b
      map_smul' := fun r a => ContinuousMap.ext fun t => smul_comm (φ t) r a }
  l.mkContinuous ‖φ‖ (fun a =>
    (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg φ) (norm_nonneg a))).mpr (fun t => by
      change ‖φ t • a‖ ≤ ‖φ‖*‖a‖
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (φ.norm_coe_le_norm t) (norm_nonneg a)))

def separatedHaarPath (φ : C(I, 𝕜)) : Fiber →L[𝕜] Path :=
  (separatedCoefficient φ).compLpL 1 μ

omit [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] in
omit [IsScalarTower ℝ 𝕜 A] in
theorem separatedHaarPath_ae (φ : C(I, 𝕜)) (a : Fiber) :
    (separatedHaarPath α μ φ a : G → C(I, A))=ᵐ[μ] fun g => separatedCoefficient φ (a g) :=
  (separatedCoefficient (A := A) φ).coeFn_compLpL (p := 1) (μ := μ) (show Lp A 1 μ from a)

omit [IsScalarTower ℝ 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] in
@[simp] theorem evaluatePath_separated (φ : C(I, 𝕜)) (a : Fiber) (t : I) :
    evaluatePath α μ (separatedHaarPath α μ φ a) t=φ t • a := by
  apply HaarCrossedProduct.ext
  filter_upwards [evaluatePathAt_ae α μ (separatedHaarPath α μ φ a) t,
    separatedHaarPath_ae α μ φ a, coe_smul (φ t) a] with g hEval hSep hSmul
  change evaluatePathAt α μ t (separatedHaarPath α μ φ a) g=(φ t • a : Fiber) g
  rw [hEval, hSep, hSmul]
  rfl

omit [IsScalarTower ℝ 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] in
theorem denseRange_evaluatePath : DenseRange (evaluatePath α μ) := by
  let _ := NormedSpace.restrictScalars ℝ 𝕜 Fiber
  apply denseRange_of_elementarySections (evaluatePath α μ).toAddMonoidHom
    (id : Fiber → Fiber) denseRange_id
  intro φ a
  let ψ : C(I, 𝕜) :=
    ⟨fun t => (φ t : 𝕜), RCLike.continuous_ofReal.comp φ.continuous⟩
  refine ⟨separatedHaarPath α μ ψ a,fun t => ?_⟩
  exact evaluatePath_separated α μ ψ a t

def constantHaarPath : Fiber →ₙₐ[𝕜] Path where
  __ := (separatedHaarPath α μ 1).toLinearMap
  map_zero' := map_zero (separatedHaarPath α μ 1)
  map_mul' a b := by
    apply evaluatePath_injective α μ
    apply ContinuousMap.ext
    intro t
    rw [map_mul]
    change evaluatePath α μ (separatedHaarPath α μ 1 (a*b)) t=
      evaluatePath α μ (separatedHaarPath α μ 1 a) t *
        evaluatePath α μ (separatedHaarPath α μ 1 b) t
    simp only [evaluatePath_separated,ContinuousMap.one_apply,one_smul]

omit [IsScalarTower ℝ 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] in
@[simp] theorem evaluatePath_constant (a : Fiber) (t : I) :
    evaluatePath α μ (constantHaarPath α μ a) t=a := by
  change evaluatePath α μ (separatedHaarPath α μ 1 a) t=a
  rw [evaluatePath_separated,ContinuousMap.one_apply,one_smul]

omit [IsScalarTower ℝ 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] in
theorem constantHaarPath_isometry : Isometry (constantHaarPath α μ) := by
  apply AddMonoidHomClass.isometry_of_norm
  intro a
  rw [norm_eq,norm_eq a]
  apply integral_congr_ae
  filter_upwards [separatedHaarPath_ae α μ 1 a] with g hg
  change ‖separatedHaarPath α μ 1 a g‖=‖a g‖
  rw [hg]
  have hConst : separatedCoefficient (1 : C(I, 𝕜)) (a g)=ContinuousMap.const I (a g) :=
    ContinuousMap.ext (fun _ => one_smul 𝕜 (a g))
  rw [hConst]
  apply le_antisymm
  · exact (ContinuousMap.norm_le _ (norm_nonneg _)).mpr (fun _ => le_rfl)
  · exact (ContinuousMap.const I (a g)).norm_coe_le_norm 0

end Bost.LocallyCompact.HaarCrossedProduct
