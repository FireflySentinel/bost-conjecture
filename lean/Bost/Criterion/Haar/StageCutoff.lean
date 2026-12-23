module

public import Bost.Criterion.Haar.StageMap
public import Bost.Criterion.Haar.Assembly

@[expose] public noncomputable section
attribute [local irreducible] HomotopyGroup.commGroup Bost.Analytic.nonUnitalKComparisonMap

namespace Bost.Criterion.Haar.Top

open CategoryTheory KK Statement Analytic LocallyCompact

universe u v

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    {A B : Obj.{u} 𝕜 G}
    {S : Type u} [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
    [SecondCountableTopology S] [MulAction G S] [ContinuousSMul G S]

attribute [local instance] group

open Set
open scoped Pointwise ZeroAtInfty

variable {T : Type u} [TopologicalSpace T] [T2Space T] [LocallyCompactSpace T]
    [SecondCountableTopology T] [MulAction G T] [ContinuousSMul G T]
    {R : Type u} [TopologicalSpace R] [T2Space R] [LocallyCompactSpace R]
    [SecondCountableTopology R] [MulAction G R] [ContinuousSMul G R]
    {Y : CocompactSubspace G S} {Z : CocompactSubspace G T}
    {W : CocompactSubspace G R}

variable [ProperSMul G S] [ProperSMul G T]

open TopSide MeasureTheory MeasureTheory.Measure TopK LocallyCompact.HaarCrossedProduct
open scoped Classical

variable [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [IsHaarMeasure μ]

namespace StageMap

def pullCutoff (f : StageMap Y Z) (c : Cutoff μ Z) : Cutoff μ Y where
  function := c.function.comp f.map
  compactSupport := by
    have hp : IsProperMap f.map :=
      isProperMap_iff_tendsto_cocompact.mpr ⟨f.map.continuous,f.properMap.cocompact_tendsto'⟩
    have h := hp.isCompact_preimage c.compactSupport
    refine h.of_isClosed_subset isClosed_closure
      (closure_minimal ?_ (isClosed_closure.preimage f.map.continuous))
    intro y hy
    exact subset_closure hy
  nonneg y := c.nonneg (f.map y)
  normalize y := by
    change (∫ g : G, c.function (f.map (g⁻¹ • y)) ∂μ) = 1
    simp only [f.equivariant,c.normalize]

omit [T2Space G] [SecondCountableTopology G] [BorelSpace G] [μ.IsHaarMeasure] in
theorem pullCoefficient (f : StageMap Y Z) (c : Cutoff μ Z) (s : ℝ) (g : G) :
    (f.pull (𝕜 := 𝕜)).toHom (c.coefficient 𝕜 s g) = (f.pullCutoff c).coefficient 𝕜 s g := by
  apply ZeroAtInftyContinuousMap.ext
  intro y
  change c.coefficient 𝕜 s g (f.map y) = (f.pullCutoff c).coefficient 𝕜 s g y
  rw [Cutoff.coefficient_apply,Cutoff.coefficient_apply]
  simp only [cutoffCoefficient,pullCutoff,ContinuousMap.comp_apply,f.equivariant]

theorem pullProjection (f : StageMap Y Z) (c : Cutoff μ Z) (s : ℝ) :
    crossed μ f.pull (c.projection 𝕜 s) = (f.pullCutoff c).projection 𝕜 s := by
  let φ := f.pull (𝕜 := 𝕜)
  apply HaarCrossedProduct.ext
  have hl := coe_mapCoefficients φ.toHom.toNonUnitalAlgHom
    (Haar.continuous φ) φ.equivariant (c.projection 𝕜 s)
  have ha : (c.projection 𝕜 s : G → C₀(Z,𝕜)) =ᵐ[μ] c.coefficient 𝕜 s :=
    coe_ofIntegrable _ _
  have hb : ((f.pullCutoff c).projection 𝕜 s : G → C₀(Y,𝕜)) =ᵐ[μ]
      (f.pullCutoff c).coefficient 𝕜 s := coe_ofIntegrable _ _
  refine hl.trans ((ha.fun_comp φ.toHom.toNonUnitalAlgHom).trans ?_)
  exact Filter.EventuallyEq.trans (ae_of_all _ (fun g => pullCoefficient (𝕜 := 𝕜) f c s g)) hb.symm

variable [BottData 𝕜] [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)]

theorem pullCutoffClass (f : StageMap Y Z) :
    nonUnitalKComparisonMap (𝕜 := 𝕜) (E := CutoffAlgebra 𝕜 Z μ) (R := CutoffAlgebra 𝕜 Y μ)
      (crossed μ f.pull) (continuous_crossed μ f.pull) 0 (Z.cutoffClass μ 𝕜) =
      Y.cutoffClass μ 𝕜 := by
  let c := Classical.choice (Z.exists_cutoff μ)
  rw [Z.cutoffClass_eq 𝕜 c 0, Y.cutoffClass_eq 𝕜 (f.pullCutoff c) 0]
  exact map_idealIdempotentKZero_eq (𝕜 := 𝕜) (A := CutoffAlgebra 𝕜 Z μ)
    (D := CutoffAlgebra 𝕜 Y μ) (crossed μ f.pull) (continuous_crossed μ f.pull)
    (c.projection 𝕜 0) (c.projection_idempotent 𝕜 0)
    ((f.pullCutoff c).projection 𝕜 0) ((f.pullCutoff c).projection_idempotent 𝕜 0)
    (pullProjection f c 0)

theorem pullPoint (f : StageMap Y Z) :
    (lift μ 0).map (ofHom f.pull) (point μ 𝕜 Z) = point μ 𝕜 Y :=
  (lift_map_liftPoint μ (functionAlgebra 𝕜 Z) (functionAlgebra 𝕜 Y)
    (spaceObj.{u,v} 𝕜 Z).admissible (spaceObj.{u,v} 𝕜 Y).admissible f.pull
    (LocallyCompact.HaarCrossedProduct.mapCoefficients (μ := μ)
      (f.pull (𝕜 := 𝕜)).toHom.toNonUnitalAlgHom (Haar.continuous (f.pull (𝕜 := 𝕜)))
      (f.pull (𝕜 := 𝕜)).equivariant)
    (continuous_crossed μ (f.pull (𝕜 := 𝕜))) (fun _ => rfl) (cutoff μ 𝕜 Z)).trans
  (congrArg (liftPoint μ (functionAlgebra 𝕜 Y) (spaceObj.{u,v} 𝕜 Y).admissible
      (Obj.mk (functionAlgebra 𝕜 Y) (spaceObj.{u,v} 𝕜 Y).admissible) (lift_obj_eq μ 0 _))
    (pullCutoffClass (μ := μ) (𝕜 := 𝕜) f))

end StageMap

end Bost.Criterion.Haar.Top
