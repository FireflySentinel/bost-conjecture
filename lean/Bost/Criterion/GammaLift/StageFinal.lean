module

public import Bost.Criterion.GammaLift.Stage
public import Bost.Criterion.GammaLift.StageDescent
public import Bost.Criterion.GammaLift.StageProper
public import Bost.Criterion.GammaLift.StageOp
public import Bost.Criterion.GammaLift.DualDiracFlip
public import Bost.Criterion.Gamma.ProperDescentFactor
public import Bost.Criterion.GammaLift.DescentHom

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace MeasureTheory MeasureTheory.Measure CategoryTheory
open scoped ZeroAtInfty Pointwise

namespace Bost.Criterion.GammaLift

open KK KK.External Analytic Statement LocallyCompact Haar TopSide Criterion.Haar
  Criterion.Haar.Top Criterion.Gamma Bost.Amenable.HigsonKasparov

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ]
  {S : Type (max u v)} [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
  [SecondCountableTopology S] [MulAction G S] [ContinuousSMul G S] [ProperSMul G S]

attribute [local irreducible] OAI.WeakPureInfiniteness.spatialAmbientCStar

set_option allowUnsafeReducibility true in
attribute [local irreducible] Bost.Criterion.Haar.lift Bost.Criterion.Haar.reducedLift
  Bost.Criterion.Haar.point Bost.Analytic.NonUnitalK Bost.Analytic.BanachAlgebraObject.kFunctor
  Bost.Criterion.Gamma.properDescentMap in
theorem properDescentMap_dualDirac (hS : IsEGModel G S)
    (P : ProperSupportedObject.{max u v,v} G)
    (η : (Obj.unit : Obj.{max u v} ℂ G) ⟶ P.obj) (φ : C(P.space, S))
    (hφ : ∀ (g : G) (x : P.space), φ (g • x) = g • φ x) (Z : CocompactSubspace G S) :
    properDescentMap.{u,v} (tensorCentralAction P (spaceObj ℂ Z)) φ hφ μ (descentHom μ)
        (descentHom_natural μ) (descentHom_restrict μ)
        ((reducedFamily.{u,v} μ S).assemble ((spaceObj ℂ Z).tensor P.obj)
          (Top.stage Z ((spaceObj ℂ Z).tensor P.obj) (dualDirac η (spaceObj ℂ Z)))) =
      Top.stage Z ((spaceObj ℂ Z).tensor P.obj) (dualDirac η (spaceObj ℂ Z)) := by
  obtain ⟨W, c, κ, hess, hsa, hn, hW, h⟩ := exists_stage_factor Z μ hS P η
  obtain ⟨C, hC⟩ := exists_compacts_region P W
  obtain ⟨L, f, hM, hf⟩ := exists_stageMap_along Z P W φ hφ (pieceTarget (G := G) φ C)
  have hL : ∀ t ∈ (C : Set P.space), φ t ∈ L := fun t ht => hM (pieceTarget_mem φ C t ht)
  let x : spaceObj ℂ L ⟶ supportedObj P W :=
    ofHom f.pull ≫ cls (idealCycle μ P c κ hess hsa hn W hW)
  let j : EquivHom (supportedObj P W) ((spaceObj (G := G) ℂ Z).tensor P.obj) :=
    (supportedInclusion P W).comp (sectionInverse Z P.obj)
  have h1 : Top.stage Z ((spaceObj ℂ Z).tensor P.obj) (dualDirac η (spaceObj ℂ Z)) =
      Top.stage L ((spaceObj ℂ Z).tensor P.obj) (x ≫ ofHom j) := by
    rw [dualDirac_eq_flip, h L f]
    refine congrArg (Top.stage L ((spaceObj ℂ Z).tensor P.obj)) ?_
    change _ = (ofHom f.pull ≫ cls (idealCycle μ P c κ hess hsa hn W hW)) ≫
      ofHom ((supportedInclusion P W).comp (sectionInverse Z P.obj))
    rw [ofHom_comp, Category.assoc]
  have h2 : (reducedFamily.{u,v} μ S).assemble ((spaceObj ℂ Z).tensor P.obj)
        (Top.stage Z ((spaceObj ℂ Z).tensor P.obj) (dualDirac η (spaceObj ℂ Z))) =
      (reducedLift.{max u v,v} μ 0).map (ofHom j)
        ((reducedLift.{max u v,v} μ 0).map x (pointK μ (L := L))) := by
    rw [h1]
    refine Eq.trans ((reducedFamily.{u,v} μ S).assemble_stage _) ?_
    change (reducedLift.{max u v,v} μ 0).map (x ≫ ofHom j) (pointK μ (L := L)) = _
    rw [Functor.map_comp]
    rfl
  have hmem (e : (supportedObj (Y := Z) P W).alg.carrier) :
      j.toHom e ∈ ((tensorCentralAction P (spaceObj ℂ Z)).supportStage
        (pieceOpen (G := G) C)).algebra :=
    sectionInverse_mem_piece P W C hC e
  have hint (a : C₀(L, ℂ)) (e : (supportedObj (Y := Z) P W).alg.carrier) :
      ∃ g : C₀(P.space, ℂ),
        (∀ t ∈ (univ : Set G) • (C : Set P.space), ∀ ht : φ t ∈ L, g t = a ⟨φ t, ht⟩) ∧
          j.toHom (((supportedCentral P W f).hom a).fst e) =
            ((tensorCentralAction P (spaceObj ℂ Z)).hom g).fst (j.toHom e) := by
    have hg (w : W) : pieceLift φ hφ C L hL a (w : Z × P.space).2 = a (f.map w) := by
      have hw : (w : Z × P.space).2 ∈ (univ : Set G) • (C : Set P.space) :=
        pieceOpen_subset (G := G) C (hC w w.2)
      rw [pieceLift_apply φ hφ C L hL a _ hw]
      exact congrArg a (Subtype.ext (hf w).symm)
    exact ⟨pieceLift φ hφ C L hL a, fun t ht _ => pieceLift_apply φ hφ C L hL a t ht,
      sectionInverse_supportedOp P W f a _ hg e⟩
  rw [h2]
  refine (properDescentMap_factor.{u,v} (tensorCentralAction P (spaceObj ℂ Z)) φ hφ μ
    (descentHom μ) (descentHom_natural μ) (descentHom_restrict μ) C L hL
    (supportedCentral P W f) j hmem hint
    ((reducedLift.{max u v,v} μ 0).map x (pointK μ (L := L)))).trans ?_
  change Top.stage L ((spaceObj ℂ Z).tensor P.obj)
    (descentInverse.{u,v} μ (supportedObj P W) L (supportedCentral P W f)
      ((reducedLift.{max u v,v} μ 0).map x (pointK μ (L := L))) ≫ ofHom j) = _
  rw [descentInverse_stage μ P c κ hess hsa hn W hW f, ← h1]

end Bost.Criterion.GammaLift
