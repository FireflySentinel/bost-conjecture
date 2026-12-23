module

public import Bost.Criterion.Gamma.InducedAssemblyStage
public import Bost.Criterion.Gamma.CompactAssembly
public import Bost.MeyerNest.GammaTensor

@[expose] public noncomputable section

open CategoryTheory MeasureTheory MeasureTheory.Measure

namespace Bost.Simplicial

open KK KK.Orbit External Analytic Statement LocallyCompact MeyerNest Criterion.Haar
  Criterion.Haar.Green Criterion.Gamma Amenable.HigsonKasparov

universe u v

attribute [-instance] CompactSpace.sigmaCompact

attribute [local instance] Top.group

local instance inducedIsomorphismLocallyCompact {G : Type v} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] (H : Subgroup G) [hH : IsClosed (H : Set G)] :
    LocallyCompactSpace H := hH.locallyCompactSpace

local instance inducedIsomorphismSecondCountable {G : Type v} [Group G] [TopologicalSpace G]
    [SecondCountableTopology G] (H : Subgroup G) : SecondCountableTopology H :=
  TopologicalSpace.Subtype.secondCountableTopology (H : Set G)

local instance inducedIsomorphismSpace {G : Type v} [Group G] [TopologicalSpace G]
    (H : Subgroup G) {S : Type (max u v)} [TopologicalSpace S] [MulAction G S]
    [ContinuousSMul G S] : ContinuousSMul H S :=
  ⟨(continuous_subtype_val.comp continuous_fst).smul continuous_snd⟩

theorem gammaClass_ind {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    (H : Subgroup G) [hH : IsClosed (H : Set G)] [CompactSpace H]
    {A : Obj.{max u v} ℂ G} (η : Obj.unit.{max u v} ⟶ A)
    (D : A ⟶ Obj.unit.{max u v})
    (hres : (KK.res (𝕜 := ℂ) H).map (η ≫ D) = 𝟙 _) (B : Obj.{max u v} ℂ H) :
    gammaClass.{max u v, v} η D (B.ind.{u,v} H) = 𝟙 _ := by
  have h := tensorClassMap_ind_eq_id.{u,v} H B (η ≫ D) hres
  unfold Criterion.Gamma.gammaClass KK.Orbit.tensorDirac
  refine (congrArg (fun t => (Criterion.Gamma.rightUnit.{max u v} (B.ind.{u,v} H)).inv ≫
    (tensorFlipIso.{max u v} (B.ind.{u,v} H) Obj.unit.{max u v}).hom ≫ t ≫
      (tensorRightUnitIso.{max u v} (B.ind.{u,v} H)).hom) h).trans ?_
  refine (congrArg (fun t => (Criterion.Gamma.rightUnit.{max u v} (B.ind.{u,v} H)).inv ≫
    (tensorFlipIso.{max u v} (B.ind.{u,v} H) Obj.unit.{max u v}).hom ≫ t)
      (Category.id_comp _)).trans ?_
  exact (Criterion.Gamma.rightUnit.{max u v} (B.ind.{u,v} H)).inv_hom_id

theorem indFunctor_map_measure {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    (H : Subgroup G) [hH : IsClosed (H : Set G)]
    [MeasurableSpace H] [BorelSpace H] (ν ν' : Measure H)
    [IsHaarMeasure ν] [IsHaarMeasure ν'] {X Y : Obj.{max u v} ℂ H} (x : X ⟶ Y) :
    (ClosedInduction.indFunctor.{u,v} H ν).map x = (ClosedInduction.indFunctor.{u,v} H ν').map x := by
  have k := Criterion.naturality (U := ClosedInduction.indFunctor.{u,v} H ν)
    (V := ClosedInduction.indFunctor.{u,v} H ν') (fun A => 𝟙 (A.ind.{u,v} H)) (fun f => by
      rw [ClosedInduction.indFunctor_ofHom, ClosedInduction.indFunctor_ofHom]
      exact (Category.comp_id _).trans (Category.id_comp _).symm) x
  exact (Category.comp_id _).symm.trans (k.trans (Category.id_comp _))

theorem inducedTop_measure {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    (H : Subgroup G) [hH : IsClosed (H : Set G)] [hc : CompactSpace H]
    {S : Type (max u v)} [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
    [SecondCountableTopology S] [MulAction G S] [ContinuousSMul G S] [ProperSMul G S]
    [MeasurableSpace H] [BorelSpace H] (ν ν' : Measure H)
    [IsHaarMeasure ν] [IsHaarMeasure ν'] (B : Obj.{max u v} ℂ H) :
    inducedTop.{u,v} H ν B (S := S) = inducedTop.{u,v} H ν' B := by
  refine AddMonoidHom.ext fun a => ?_
  refine Top.induction (P := fun z => inducedTop.{u,v} H ν B z = inducedTop.{u,v} H ν' B z) ?_ a
  intro X x
  obtain ⟨Z, h⟩ := exists_orbitStage (G := G) H X
  rw [inducedTop_stage.{u,v} H ν B X Z h, inducedTop_stage.{u,v} H ν' B X Z h,
    indFunctor_map_measure.{u,v} H ν ν' x]

set_option allowUnsafeReducibility true
attribute [local irreducible] Bost.Criterion.Haar.lift Bost.Criterion.Haar.reducedLift
  Bost.Criterion.Haar.point Bost.Analytic.NonUnitalK Bost.Analytic.BanachAlgebraObject.kFunctor

theorem inducedTop_bijective_of_gamma {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    (H : Subgroup G) [hH : IsClosed (H : Set G)] [hc : CompactSpace H]
    {S : Type (max u v)} [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
    [SecondCountableTopology S] [MulAction G S] [ContinuousSMul G S] [ProperSMul G S]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ]
    [MeasurableSpace H] [BorelSpace H] (ν : Measure H) [IsHaarMeasure ν] [IsProbabilityMeasure ν]
    [InnerRegular ν] [BottData ℂ] [NeZero (BottData.d ℂ)] [NeZero (BottData.c ℂ)]
    (γ : GammaElement.{u,v} G)
    (hres : (KK.res (𝕜 := ℂ) H).map (γ.eta ≫ γ.dirac) = 𝟙 _)
    (α : ProperDescent μ S γ.eta) (αH : ProperDescent ν S (pointGamma.{u,v} H).eta)
    (B : Obj.{max u v} ℂ H) :
    Function.Bijective (inducedTop.{u,v} H ν B (S := S)) := by
  have hγ : ∀ Y : CocompactSubspace G S,
      gammaClass γ.eta γ.dirac (spaceObj.{max u v, v} ℂ Y) = 𝟙 (spaceObj.{max u v, v} ℂ Y) :=
    fun Y => γ.gammaClass_eq_id S Y
  have hG : Function.Bijective ((reducedFamily.{u,v} μ S).assemble (B.ind.{u,v} H)) := by
    refine α.assemble_bijective_of_gamma γ.dirac hγ (B.ind.{u,v} H) fun z => ⟨z, ?_⟩
    rw [gammaClass_ind.{u,v} H γ.eta γ.dirac hres B, CategoryTheory.Functor.map_id]
    rfl
  have hfamily : Function.Bijective ((family.{max u v, v} ν S).assemble B) :=
    compactFamily_bijective_of_descent.{u,v} ν S αH B
  have square : (reducedFamily.{u,v} μ S).assemble (B.ind.{u,v} H) ∘ inducedTop.{u,v} H ν B (S := S) =
      greenEquiv.{u,v} μ H ν B ∘ (family.{max u v, v} ν S).assemble B :=
    funext fun a => (greenEquiv_assemble.{u,v} H μ ν B a).symm
  refine (Function.Bijective.of_comp_iff' hG _).mp ?_
  rw [square]
  exact (greenEquiv.{u,v} μ H ν B).bijective.comp hfamily

end Bost.Simplicial
