module

public import Bost.Criterion.GammaLift.StageSharp
public import Bost.Criterion.GammaLift.Region
public import Bost.KK.Coproduct.Surjection
public import Bost.Criterion.Haar.StageEquivalence

@[expose] public noncomputable section

open Set Filter Topology MeasureTheory MeasureTheory.Measure CategoryTheory
open scoped ZeroAtInfty

namespace Bost.Criterion.GammaLift

open KK KK.External Analytic Statement LocallyCompact Criterion.Haar Criterion.Haar.Top
  Criterion.Gamma Bost.Amenable.HigsonKasparov

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  {S : Type u} [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S] [SecondCountableTopology S]
  [MulAction G S] [ContinuousSMul G S] [ProperSMul G S] (Z : CocompactSubspace G S)

local notation "Dz" => spaceObj (G := G) ℂ Z

attribute [local irreducible] OAI.WeakPureInfiniteness.spatialAmbientCStar

omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [LocallyCompactSpace S]
  [SecondCountableTopology S] [ContinuousSMul G S] [IsTopologicalGroup G] in
theorem exists_stageMap_along (P : ProperSupportedObject.{u,v} G)
    (W : CocompactSubspace G (Z × P.space)) (φ : C(P.space, S))
    (hφ : ∀ (g : G) (t : P.space), φ (g • t) = g • φ t) (M : CocompactSubspace G S) :
    ∃ (L : CocompactSubspace G S) (f : StageMap W L),
      M ≤ L ∧ ∀ w : W, (f.map w : S) = φ (w : Z × P.space).2 := by
  have : ProperSMul G (Z × P.space) := Bost.Simplicial.properSMul_prod
  let H : C(unitInterval × W, S) :=
    ⟨fun p => φ (p.2 : Z × P.space).2, φ.continuous.comp
      (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))⟩
  obtain ⟨L, hL⟩ := StageMap.exists_target H fun _ g w => hφ g (w : Z × P.space).2
  have h (w : W) : φ (w : Z × P.space).2 ∈ L ⊔ M :=
    (le_sup_left : L ≤ L ⊔ M) (hL (0, w))
  exact ⟨L ⊔ M, { map := ⟨fun w => ⟨φ (w : Z × P.space).2, h w⟩,
        (φ.continuous.comp (continuous_snd.comp continuous_subtype_val)).subtype_mk _⟩
                  equivariant := fun g w => Subtype.ext (hφ g (w : Z × P.space).2) },
    le_sup_right, fun _ => rfl⟩

theorem exists_stage_factor [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ]
    (hS : IsEGModel G S) (P : ProperSupportedObject.{u,v} G)
    (η : (Obj.unit : Obj.{u} ℂ G) ⟶ P.obj) :
    ∃ (W : CocompactSubspace G (Z × P.space))
      (c : (Obj.unit : Obj.{u} ℂ G).Cycle P.obj) (κ : Weight (Y := Z) μ) (hess : Essential c)
      (hsa : star c.operator = c.operator) (hn : ‖c.operator‖ ≤ 1)
      (hW : ∀ (y : Z) (h : C₀(P.space, ℂ)), FiberVanishes P W y h →
        (sharp μ c κ hess hsa y * sharp μ c κ hess hsa y - 1) * central P c.E.hilbert h = 0),
      ∀ (L : CocompactSubspace G S) (f : StageMap W L),
        Top.stage Z ((Dz).tensor P.obj)
            (ofHom (Obj.unitTensorIn (Dz)) ≫ tensorClassMap (Dz) η ≫
              ofHom (tensorFlipHom P.obj (Dz))) =
          Top.stage L ((Dz).tensor P.obj)
            (ofHom f.pull ≫ cls (idealCycle μ P c κ hess hsa hn W hW) ≫
              ofHom (supportedInclusion P W) ≫ ofHom (sectionInverse Z P.obj)) := by
  obtain ⟨c, hc, hsa, hn, hess⟩ := Coproduct.essential_rep η
  obtain ⟨κ⟩ := exists_weight (Y := Z) μ
  obtain ⟨W, hW⟩ := exists_region μ P c κ hess hsa
  have hW' : ∀ (y : Z) (h : C₀(P.space, ℂ)), FiberVanishes P W y h →
      (sharp μ c κ hess hsa y * sharp μ c κ hess hsa y - 1) * central P c.E.hilbert h = 0 :=
    fun y h hh => hW y h hh
  refine ⟨W, c, κ, hess, hsa, hn, hW', fun L f => ?_⟩
  rw [flip_cls_liftClass μ P c κ hess hsa η hc,
    cls_liftClass_factor μ P c κ hess hsa hn W hW', Category.assoc, Category.assoc]
  have : ProperSMul G (Z × P.space) := Bost.Simplicial.properSMul_prod
  exact StageMap.classifying hS (firstProjection P W) f
    (cls (idealCycle μ P c κ hess hsa hn W hW') ≫ ofHom (supportedInclusion P W) ≫
      ofHom (sectionInverse Z P.obj))

end Bost.Criterion.GammaLift
