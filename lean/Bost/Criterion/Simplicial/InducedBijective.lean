module

public import Bost.Criterion.Simplicial.InducedBijectiveLevel
public import Bost.Criterion.Simplicial.InducedBijectiveInjective

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Set Topology Filter
  MeasureTheory MeasureTheory.Measure
open scoped Classical ZeroAtInfty BoundedContinuousFunction

namespace Bost.Simplicial

open KK Analytic Statement LocallyCompact MeyerNest MeyerNest.ClosedInduction Criterion.Haar

universe u v

attribute [local instance] Top.group

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  (H : Subgroup G) [hH : IsClosed (H : Set G)]

attribute [local instance] inducedBijectiveLocallyCompact inducedBijectiveSecondCountable
  inducedBijectiveVertices inducedBijectiveSpace inducedBijectiveModel inducedBijectiveSuspension inducedBijectiveSuspensionSubgroup

variable {V : Type} [MulAction G V] (E : Ambient G V) [TopologicalSpace V] [DiscreteTopology V]
  [Countable V] [ContinuousSMul G V]
  {S : Type (max u v)} [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
  [SecondCountableTopology S] [MulAction G S] [ContinuousSMul G S] [ProperSMul G S]
  [hc : CompactSpace H]

variable [MeasurableSpace H] [BorelSpace H] (μ : Measure H) [IsHaarMeasure μ]
  (B : Obj.{max u v} ℂ H)

theorem inducedTop_prod_bijective
    (hcell : ∀ K : Complex G V, ∀ s ∈ K.faces, ∀ j : ℤ,
      Function.Bijective (cellInduction.{u,v} H E (S := S) μ B (faceOrbit G s) j)) :
    Function.Bijective (inducedTop.{u,v} H μ B (S := S × E.Space)) := by
  have htotal (K : Complex G V) :
      Function.Bijective (levelMap.{u,v} H E μ (S := S) (Φ := (faceType K).restrict H) (Ψ := faceType K)
        (fun _ => Iff.rfl) (coefficient B 0)) :=
    (Function.Bijective.of_comp_iff'
      ((system E (S := S) (faceType K)).postIso (indCoefficient.{u,v} H μ B 0)).bijective _).mp
      (SkeletalTransformation.total_bijective_of_orbits (subgroupInduction.{u,v} H E (S := S) μ B
        KK.Excision.pairExcision.{max u v,v} KK.Excision.pairExcision.{max u v,v}) hcell K 0)
  refine ⟨inducedTop_prod_injective.{u,v} H E μ B fun K => (htotal K).1,fun y => ?_⟩
  obtain ⟨K,z,hz⟩ := toTop_surjective.{max u v,v} E (B.ind.{u,v} H) y
  obtain ⟨w,hw⟩ := (htotal K).2 z
  exact ⟨_,(toTop_levelMap.{u,v} H E μ B K w).symm.trans ((congrArg _ hw).trans hz)⟩

theorem inducedTop_bijective (hS : IsEGModel G S) (hE : IsEGModel.{max u v} G (ULift.{max u v} E.Space))
    (hcell : ∀ K : Complex G V, ∀ s ∈ K.faces, ∀ j : ℤ,
      Function.Bijective (cellInduction.{u,v} H E (S := S) μ B (faceOrbit G s) j)) :
    Function.Bijective (inducedTop.{u,v} H μ B (S := S)) := by
  have hT : IsEGModel G (S × E.Space) := isEGModel_prod hS hE
  have hHc : IsCompact (H : Set G) := isCompact_iff_compactSpace.mpr hc
  have hHS : IsEGModel H S := isEGModel_of_compact_subgroup.{u,v} H hHc hS
  have hHT : IsEGModel H (S × E.Space) := isEGModel_of_compact_subgroup.{u,v} H hHc hT
  let eH := Top.modelEquiv (𝕜 := ℂ) (G := H) hHT hHS B
  let eG := Top.modelEquiv (𝕜 := ℂ) hT hS (B.ind.{u,v} H)
  have n : ∀ x, inducedTop.{u,v} H μ B (S := S) (eH x) =
      eG (inducedTop.{u,v} H μ B (S := S × E.Space) x) := by
    intro x
    refine Top.induction (P := fun z => inducedTop.{u,v} H μ B (S := S) (eH z) =
      eG (inducedTop.{u,v} H μ B (S := S × E.Space) z)) ?_ x
    intro X x₀
    obtain ⟨X'',hX''⟩ := Top.StageMap.exists_target (G := H) (Y := X) (T := S)
      (⟨fun p => (p.2 : S × E.Space).1,
        continuous_fst.comp (continuous_subtype_val.comp continuous_snd)⟩ : C(unitInterval × X,S))
      (fun _ _ _ => rfl)
    let f : Top.StageMap X X'' :=
      ⟨⟨fun y => ⟨(y : S × E.Space).1,hX'' (0,y)⟩,
        (continuous_fst.comp continuous_subtype_val).subtype_mk _⟩,fun _ _ => rfl⟩
    obtain ⟨Z,h⟩ := exists_orbitStage (G := G) H X
    obtain ⟨Z₁,hZ₁⟩ := Top.StageMap.exists_target (G := G) (Y := Z) (T := S)
      (⟨fun p => (p.2 : S × E.Space).1,
        continuous_fst.comp (continuous_subtype_val.comp continuous_snd)⟩ : C(unitInterval × Z,S))
      (fun _ _ _ => rfl)
    obtain ⟨Z₂,h₂⟩ := exists_orbitStage (G := G) H X''
    let g : Top.StageMap Z (Z₁ ⊔ Z₂) :=
      ⟨⟨fun y => ⟨(y : S × E.Space).1,(show Z₁ ≤ Z₁ ⊔ Z₂ from le_sup_left) (hZ₁ (0,y))⟩,
        (continuous_fst.comp continuous_subtype_val).subtype_mk _⟩,fun _ _ => rfl⟩
    have h'' (a : G) (p : X'') : a • (p : S) ∈ Z₁ ⊔ Z₂ :=
      (show Z₂ ≤ Z₁ ⊔ Z₂ from le_sup_right) (h₂ a p)
    have sq : (inducedPull H X'' (Z₁ ⊔ Z₂) h'').comp (ClosedInduction.indHom H f.pull) =
        g.pull.comp (inducedPull H X Z h) :=
      EquivHom.ext fun _ => Subtype.ext (BoundedContinuousFunction.ext fun _ =>
        ZeroAtInftyContinuousMap.ext fun _ => rfl)
    have l : eH (Top.stage X B x₀) = Top.stage X'' B (ofHom f.pull ≫ x₀) :=
      Top.changeModel_map hHS f x₀
    have r : eG (Top.stage Z (B.ind.{u,v} H)
          (ofHom (inducedPull H X Z h) ≫ (ClosedInduction.indFunctor H μ).map x₀)) =
        Top.stage (Z₁ ⊔ Z₂) (B.ind.{u,v} H) (ofHom g.pull ≫
          (ofHom (inducedPull H X Z h) ≫ (ClosedInduction.indFunctor H μ).map x₀)) :=
      Top.changeModel_map hS g _
    refine (congrArg _ l).trans ((inducedTop_stage.{u,v} H μ B X'' (Z₁ ⊔ Z₂) h'' _).trans
      (Eq.trans ?_ ((congrArg eG (inducedTop_stage.{u,v} H μ B X Z h x₀)).trans r).symm))
    refine congrArg (Top.stage (Z₁ ⊔ Z₂) (B.ind.{u,v} H)) ?_
    have d : (ClosedInduction.indFunctor H μ).map (ofHom f.pull ≫ x₀) =
        ofHom (ClosedInduction.indHom H f.pull) ≫ (ClosedInduction.indFunctor H μ).map x₀ :=
      ((ClosedInduction.indFunctor H μ).map_comp _ _).trans
        (congrArg (· ≫ (ClosedInduction.indFunctor H μ).map x₀)
          (ClosedInduction.indFunctor_ofHom H μ f.pull))
    refine (congrArg (_ ≫ ·) d).trans ((Category.assoc _ _ _).symm.trans ?_)
    refine (congrArg (· ≫ (ClosedInduction.indFunctor H μ).map x₀)
      ((ofHom_comp _ _).symm.trans ((congrArg ofHom sq).trans (ofHom_comp _ _)))).trans ?_
    exact Category.assoc _ _ _
  have e : (inducedTop.{u,v} H μ B (S := S)) ∘ eH = eG ∘ (inducedTop.{u,v} H μ B (S := S × E.Space)) :=
    funext n
  refine (Function.Bijective.of_comp_iff _ eH.bijective).mp ?_
  rw [e]
  exact eG.bijective.comp (inducedTop_prod_bijective.{u,v} H E μ B hcell)

end Bost.Simplicial
