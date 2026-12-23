module

public import Bost.Analytic.KasparovPathAction
public import Bost.LocallyCompact.HaarWeightedFunctoriality

@[expose] public section

noncomputable section
open scoped unitInterval
open Filter MeasureTheory MeasureTheory.Measure Topology

namespace Bost.Analytic

variable {𝕜 G B : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G]
  [NonUnitalNormedRing B] [NormedSpace 𝕜 B] (β : IsometricAction 𝕜 G B) [β.StronglyContinuous]

instance sectionActionUnitInterval_stronglyContinuous : (sectionAction (J := I) β).StronglyContinuous where
  continuous_orbit b := by
    let f : C(G × I, B) := ⟨fun z => β z.1 (b z.2),
      β.continuous_uncurry.comp (continuous_fst.prodMk (b.continuous.comp continuous_snd))⟩
    exact f.curry.continuous

end Bost.Analytic

namespace Bost.LocallyCompact.WeightedHaarCrossedProduct

open Bost.Analytic


variable {𝕜 G B : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [NonUnitalNormedRing B] [NormedSpace 𝕜 B] [NormedSpace ℝ B] [IsScalarTower ℝ 𝕜 B]
  [IsScalarTower ℝ B B] [SMulCommClass ℝ B B] [CompleteSpace B]
  [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B]
  {β : IsometricAction 𝕜 G B} [β.StronglyContinuous] {μ : Measure G} [IsMulLeftInvariant μ] [SFinite μ]
  {L : ContinuousLength G}

def pathEvalAlgHom (t : I) : C(I, B) →ₙₐ[𝕜] B where
  toFun f := f t
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_smul' _ _ := rfl

omit [NormedSpace ℝ B] [IsScalarTower ℝ 𝕜 B] [IsScalarTower ℝ B B] [SMulCommClass ℝ B B] [CompleteSpace B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] in
theorem continuous_pathEvalFamily : Continuous (fun p : I × C(I, B) => pathEvalAlgHom (𝕜 := 𝕜) p.1 p.2) :=
  continuous_eval.comp (continuous_snd.prodMk continuous_fst)

omit [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [NormedSpace ℝ B] [IsScalarTower ℝ 𝕜 B] [IsScalarTower ℝ B B] [SMulCommClass ℝ B B] [CompleteSpace B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [β.StronglyContinuous] in
theorem pathEval_equivariant (t : I) (g : G) (b : C(I, B)) :
    pathEvalAlgHom (𝕜 := 𝕜) t ((sectionAction (J := I) β) g b) = β g (pathEvalAlgHom (𝕜 := 𝕜) t b) := rfl

def pathEvaluationAt (t : I) : WeightedHaarCrossedProduct (sectionAction (J := I) β) μ L →ₙₐ[𝕜]
    WeightedHaarCrossedProduct β μ L :=
  familyAt (β := β) (μ := μ) (L := L) (pathEvalAlgHom (𝕜 := 𝕜))
    continuous_pathEvalFamily pathEval_equivariant t

omit [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] in
theorem continuous_pathEvaluationAt :
    Continuous (fun p : I × WeightedHaarCrossedProduct (sectionAction (J := I) β) μ L => pathEvaluationAt p.1 p.2) :=
  continuous_familyAt (β := β) (μ := μ) (L := L) (pathEvalAlgHom (𝕜 := 𝕜))
    continuous_pathEvalFamily pathEval_equivariant (fun t f => f.norm_coe_le_norm t)

def continuousPathAlgHom {E F : Type*}
    [NonUnitalNormedRing E] [NormedSpace 𝕜 E]
    [NonUnitalNormedRing F] [NormedSpace 𝕜 F]
    (q : I → E →ₙₐ[𝕜] F) (hq : Continuous fun p : I × E => q p.1 p.2) :
    E →ₙₐ[𝕜] C(I, F) where
  toFun a := ⟨fun t => q t a, hq.comp (continuous_id.prodMk continuous_const)⟩
  map_zero' := ContinuousMap.ext fun t => map_zero (q t)
  map_add' a b := ContinuousMap.ext fun t => map_add (q t) a b
  map_mul' a b := ContinuousMap.ext fun t => map_mul (q t) a b
  map_smul' r a := ContinuousMap.ext fun t => map_smul (q t) r a

def pathEvaluation : WeightedHaarCrossedProduct (sectionAction (J := I) β) μ L →ₙₐ[𝕜]
    C(I, WeightedHaarCrossedProduct β μ L) :=
  continuousPathAlgHom (pathEvaluationAt (β := β) (μ := μ) (L := L))
    (continuous_pathEvaluationAt (β := β) (μ := μ) (L := L))

omit [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] in
@[simp] theorem pathEvaluation_apply (a : WeightedHaarCrossedProduct (sectionAction (J := I) β) μ L) (t : I) :
    pathEvaluation a t = pathEvaluationAt t a := rfl

omit [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] in
theorem pathEvaluation_ae (a : WeightedHaarCrossedProduct (sectionAction (J := I) β) μ L) (t : I) :
    (pathEvaluation a t : G → B) =ᵐ[μ] fun g => a g t := by
  rw [pathEvaluation_apply]
  exact coe_mapCoefficients (α := sectionAction (J := I) β) (β := β) (μ := μ) (L := L)
    (pathEvalAlgHom (𝕜 := 𝕜) t)
    (continuous_pathEvalFamily.comp (continuous_const.prodMk continuous_id)) (pathEval_equivariant t) a

omit [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] in
theorem norm_pathEvaluation_le (a : WeightedHaarCrossedProduct (sectionAction (J := I) β) μ L) :
    ‖pathEvaluation a‖ ≤ ‖a‖ := by
  apply (ContinuousMap.norm_le _ (norm_nonneg a)).mpr
  intro t
  rw [pathEvaluation_apply]
  exact norm_mapCoefficients_le (α := sectionAction (J := I) β) (β := β) (μ := μ) (L := L)
    (pathEvalAlgHom (𝕜 := 𝕜) t)
    (continuous_pathEvalFamily.comp (continuous_const.prodMk continuous_id)) (pathEval_equivariant t)
    (fun f => f.norm_coe_le_norm t) a

end Bost.LocallyCompact.WeightedHaarCrossedProduct
