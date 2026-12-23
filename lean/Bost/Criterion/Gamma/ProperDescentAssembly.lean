module

public import Bost.Criterion.GammaLift.StageFinal
public import Bost.Criterion.Gamma.ProperDescentCentral
public import Bost.Criterion.Gamma.ProperDescentNaturalHom
public import Bost.Criterion.Gamma.ProperDescentFields
public import Bost.Criterion.Gamma.DescentSection
public import Bost.MeyerNest.GammaElement
public import Definitions.BottInst

@[expose] public noncomputable section

open CategoryTheory MeasureTheory MeasureTheory.Measure TopologicalSpace
open scoped ZeroAtInfty MultiplierAlgebra

namespace Bost.Criterion.Gamma

open Analytic Statement LocallyCompact KK KK.External Haar Bost.Criterion.Haar
  Bost.Criterion.Haar.Top Bost.Criterion.GammaLift Bost.MeyerNest Bost.Amenable.HigsonKasparov
  OAI.WeakPureInfiniteness

universe u v

attribute [local instance] Top.group

set_option allowUnsafeReducibility true
attribute [local irreducible] HomotopyGroup.commGroup Bost.Criterion.Haar.reducedLift
  Bost.Criterion.Gamma.reducedFamily OAI.WeakPureInfiniteness.spatialAmbientCStar

section

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ]
  {S : Type (max u v)} [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
  [SecondCountableTopology S] [MulAction G S] [ContinuousSMul G S] [ProperSMul G S]

def properDescentOfSection (hS : IsEGModel.{max u v,v} G S) (γ : GammaElement.{u,v} G)
    (φ : C(γ.proper.space, S)) (hφ : ∀ (g : G) (x : γ.proper.space), φ (g • x) = g • φ x)
    (hsec : ∀ (E : Obj.{max u v} ℂ G) (L : CocompactSubspace G S) (σ : CentralAction E L)
      (z : (reducedLift.{max u v,v} μ 0).obj E),
      (reducedFamily.{u,v} μ S).assemble E (Top.stage L E (descentHom.{u,v} μ E L σ z)) = z) :
    ProperDescent.{u,v} μ S γ.eta where
  map B := properDescentSectionMap.{u,v} μ γ.proper φ hφ B
  naturality_hom {B C} f z :=
    properDescentMap_natural_hom.{u,v} μ (tensorCentralAction γ.proper B)
      (tensorCentralAction γ.proper C) φ hφ (descentHom.{u,v} μ) (descentHom_natural.{u,v} μ)
      (descentHom_restrict.{u,v} μ) (Obj.tensorRightHom γ.proper.obj f)
      (tensorCentralAction_tensorRightHom.{max u v,v} γ.proper f)
      ((tensorRight γ.proper.obj).map (ofHom f)) (KK.Orbit.tensorRight_map_hom _ _) z
  assemble_map B z := assemble_properDescentSectionMap.{u,v} μ γ.proper φ hφ hsec B z
  map_assemble_dualDirac Z :=
    properDescentSectionMap_assemble_dualDirac.{u,v} μ hS γ.proper γ.eta φ hφ Z

end

theorem nonempty_properDescent (U : Type v) [Group U] [TopologicalSpace U] [IsTopologicalGroup U]
    [LocallyCompactSpace U] [T2Space U] [SecondCountableTopology U] [MeasurableSpace U]
    [BorelSpace U] (μ : Measure U) [IsHaarMeasure μ] [InnerRegular μ] (T : Type (max u v))
    [TopologicalSpace T] [T2Space T] [LocallyCompactSpace T] [SecondCountableTopology T]
    [MulAction U T] [ContinuousSMul U T] [ProperSMul U T] :
    IsEGModel.{max u v,v} U T → ∀ γ : GammaElement.{u,v} U,
      Nonempty (ProperDescent.{u,v} μ T γ.eta) := fun hS γ => by
  obtain ⟨φ, hφ⟩ := (hS γ.proper.space).1
  exact ⟨properDescentOfSection.{u,v} μ hS γ φ hφ fun E L σ z =>
    assemble_stage_descentInverse.{u,v} μ E L σ z⟩

end Bost.Criterion.Gamma
