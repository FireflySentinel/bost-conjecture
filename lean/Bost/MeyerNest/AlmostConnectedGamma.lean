module

public import Bost.MeyerNest.GammaElement
public import Bost.MeyerNest.GammaTensor
public import Bost.MeyerNest.DoubledDiracSplit
public import Bost.MeyerNest.AlmostConnectedCenter

@[expose] public noncomputable section

open Set Topology CategoryTheory MeasureTheory MeasureTheory.Measure TopologicalSpace
open scoped ZeroAtInfty BoundedContinuousFunction

namespace Bost.MeyerNest

open Bost.KK Bost.KK.External Bost.Analytic Bost.Statement Bost.LocallyCompact Bost.Lafforgue
open Bost.Lafforgue.Dirac Bost.LieQuotient Bost.Amenable.HigsonKasparov Bost.Criterion.Haar

universe u v

theorem comp_conj_of_split {C D E : Type*} [Category C] [Category D] [Category E]
    (F : C ⥤ E) (I : D ⥤ E) {a b c : C} (x : a ⟶ b) (y : b ⟶ c) {B T : D}
    (w : F.obj b ≅ I.obj B) (β : B ⟶ T) (δ : T ⟶ B) (h : β ≫ δ = 𝟙 B)
    {s t : E} (u : s ⟶ F.obj a) (u' : F.obj c ⟶ t) :
    (u ≫ F.map x ≫ w.hom ≫ I.map β) ≫ I.map δ ≫ w.inv ≫ F.map y ≫ u' =
      u ≫ F.map (x ≫ y) ≫ u' := by
  have h' : I.map β ≫ I.map δ = 𝟙 (I.obj B) := by
    rw [← I.map_comp, h, I.map_id]
  simp only [Category.assoc]
  rw [reassoc_of% h', w.hom_inv_id_assoc, F.map_comp, Category.assoc]

theorem tensorUnit_comp_of_split {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    (B : Obj ℂ G) {P : Obj ℂ G} (b : Obj.unit ⟶ P) (d : P ⟶ Obj.unit) (h : b ≫ d = 𝟙 _) :
    ((tensorUnitIso B).inv ≫ tensorClassMap B b) ≫
      tensorClassMap B d ≫ (tensorUnitIso B).hom = 𝟙 B := by
  rw [Category.assoc, ← Category.assoc (tensorClassMap B b), ← tensorClassMap_comp, h,
    tensorClassMap_id, Category.id_comp, Iso.inv_hom_id]

theorem gammaClass_eq_id_of_tensorClassMap {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    (B : Obj ℂ G) {A : Obj ℂ G} (η : Obj.unit ⟶ A) (D : A ⟶ Obj.unit)
    (h : tensorClassMap B (η ≫ D) = 𝟙 (Obj.unit.tensor B)) :
    Bost.Criterion.Gamma.gammaClass η D B = 𝟙 B := by
  change (Bost.Criterion.Gamma.rightUnit B).inv ≫ (tensorFlipIso B Obj.unit).hom ≫
    tensorClassMap B (η ≫ D) ≫ (tensorUnitIso B).hom = 𝟙 B
  rw [h, Category.id_comp]
  exact (Bost.Criterion.Gamma.rightUnit B).inv_hom_id

section Assembly

variable {U : Type v} [Group U] [TopologicalSpace U] [IsTopologicalGroup U]
  [LocallyCompactSpace U] [T2Space U] [SecondCountableTopology U]

theorem res_reindexUnit_conj_eq_id
    {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [LocallyCompactSpace H] [T2Space H] [SecondCountableTopology H]
    (q : U →* H) (hq : Continuous q) (N : Subgroup U) [LocallyCompactSpace N]
    (L : Subgroup H) [LocallyCompactSpace L] (hm : ∀ n ∈ N, q n ∈ L)
    (f : (Obj.unit : Obj.{0} ℂ H) ⟶ Obj.unit)
    (hf : (KK.res (𝕜 := ℂ) L).map f = 𝟙 ((KK.res (𝕜 := ℂ) L).obj Obj.unit)) :
    (KK.res (𝕜 := ℂ) N).map ((reindexUnitIso.{u,v} q hq).inv ≫
      (reindex.{0,max u v,v,0} q hq).map f ≫ (reindexUnitIso.{u,v} q hq).hom) =
      𝟙 ((KK.res (𝕜 := ℂ) N).obj Obj.unit) := by
  let p : N →* L := (q.comp N.subtype).codRestrict L fun n => hm n.1 n.2
  have hp : Continuous p := Continuous.subtype_mk (hq.comp continuous_subtype_val) _
  let F' := reindex.{0,max u v,v,0} p hp
  have hr (g : (Obj.unit : Obj.{0} ℂ H) ⟶ Obj.unit) :
      (KK.res (𝕜 := ℂ) N).map ((reindex.{0,max u v,v,0} q hq).map g) =
        F'.map ((KK.res (𝕜 := ℂ) L).map g) := by
    obtain ⟨z, rfl⟩ := cls_surjective g
    rfl
  rw [Functor.map_comp, Functor.map_comp, hr, hf, F'.map_id]
  change (KK.res (𝕜 := ℂ) N).map (reindexUnitIso.{u,v} q hq).inv ≫ 𝟙 _ ≫
    (KK.res (𝕜 := ℂ) N).map (reindexUnitIso.{u,v} q hq).hom = _
  rw [Category.id_comp, ← Functor.map_comp, (reindexUnitIso.{u,v} q hq).inv_hom_id]
  exact (KK.res (𝕜 := ℂ) N).map_id _

theorem exists_stabilizer_factorization (M : SymmetricModel U)
    [SecondCountableTopology M.chartGroup]
    (hamenable : ∀ (H : Type v) [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
      [LocallyCompactSpace H] [T2Space H] [SecondCountableTopology H], InvariantRUCMean H →
      ∃ P : ProperSupportedObject.{max u v,v} H,
        ∃ b : (Obj.unit : Obj.{max u v} ℂ H) ⟶ P.obj.susp,
          ∃ d : P.obj.susp ⟶ Obj.unit, b ≫ d = 𝟙 _)
    (x : (Obj.unit : Obj.{0} ℂ M.chartGroup) ⟶
      M.rangeModel.rangeSymGroup.doubledCliffordObject M.rangeModel.toChartGroup
        M.rangeModel.continuous_toChartGroup)
    (y : M.rangeModel.rangeSymGroup.doubledCliffordObject M.rangeModel.toChartGroup
        M.rangeModel.continuous_toChartGroup ⟶ Obj.unit) :
    ∃ (P : ProperSupportedObject.{max u v,v} U)
      (η : (Obj.unit : Obj.{max u v} ℂ U) ⟶ P.obj) (D : P.obj ⟶ Obj.unit),
      η ≫ D = (reindexUnitIso.{u,v} M.toChartGroup M.continuous_toChartGroup).inv ≫
        (reindex.{0,max u v,v,0} M.toChartGroup M.continuous_toChartGroup).map (x ≫ y) ≫
        (reindexUnitIso.{u,v} M.toChartGroup M.continuous_toChartGroup).hom := by
  let q₀ := M.toChartGroup
  have hq₀ : Continuous q₀ := M.continuous_toChartGroup
  have ho₀ : IsOpenMap q₀ := M.isOpenMap_toChartGroup
  have hs₀ : Function.Surjective q₀ := M.surjective_toChartGroup
  let L : Subgroup M.chartGroup := M.rangeModel.Ktilde
  have : IsClosed (L : Set M.chartGroup) := M.rangeModel.isClosed_Ktilde
  have : LocallyCompactSpace L := M.rangeModel.isClosed_Ktilde.locallyCompactSpace
  let K : Subgroup U := stabilizerPreimage M
  have hKc : IsClosed (K : Set U) := M.rangeModel.isClosed_Ktilde.preimage hq₀
  have : IsClosed (K : Set U) := hKc
  have : LocallyCompactSpace K := hKc.locallyCompactSpace
  let : MeasurableSpace K := borel K
  have : BorelSpace K := ⟨rfl⟩
  let μ : Measure K := haarMeasure (Classical.choice (PositiveCompacts.nonempty' (α := K)))
  let j := M.rangeModel.doubledCliffordInductionIso
  let BQ := M.rangeModel.doubledStabilizerObject
  let F := reindex.{0,max u v,v,0} q₀ hq₀
  let B : Obj.{max u v} ℂ K := stabilizerCoefficient.{u,v} M
  obtain ⟨jr⟩ := nonempty_reindexInd_iso.{u,v} q₀ hq₀ ho₀ hs₀ L BQ
  obtain ⟨P, b, d, hbd⟩ := hamenable K
    (show InvariantRUCMean K from M.nonempty_invariantMean_Ktilde.some)
  let E : ProperSupportedObject.{max u v,v} K := stabilizerTensorProper.{u,v} M P
  let β : B ⟶ P.obj.susp.tensor B := (tensorUnitIso B).inv ≫ tensorClassMap B b
  let δ : P.obj.susp.tensor B ⟶ B := tensorClassMap B d ≫ (tensorUnitIso B).hom
  have hβδ : β ≫ δ = 𝟙 B := tensorUnit_comp_of_split B b d hbd
  let I := ClosedInduction.indFunctor.{u,v} K μ
  let u₀ := reindexUnitIso.{u,v} q₀ hq₀
  let w : F.obj (M.rangeModel.rangeSymGroup.doubledCliffordObject M.rangeModel.toChartGroup
      M.rangeModel.continuous_toChartGroup) ≅ I.obj B := F.mapIso j ≪≫ jr
  exact ⟨inducedProper.{u,v} K E, u₀.inv ≫ F.map x ≫ w.hom ≫ I.map β,
    I.map δ ≫ w.inv ≫ F.map y ≫ u₀.hom,
    comp_conj_of_split F I x y w β δ hβδ u₀.inv u₀.hom⟩

theorem exists_equivariant_stabilizerCoset (M : SymmetricModel U)
    [SecondCountableTopology M.chartGroup]
    (X : Type (max u v)) [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    [SecondCountableTopology X] [MulAction U X] [ContinuousSMul U X] [ProperSMul U X]
    (Z : CocompactSubspace U X) :
    ∃ φ : C(Z, U ⧸ stabilizerPreimage M), ∀ (g : U) (z : Z), φ (g • z) = g • φ z := by
  let q₀ := M.toChartGroup
  have hq₀ : Continuous q₀ := M.continuous_toChartGroup
  have ho₀ : IsOpenMap q₀ := M.isOpenMap_toChartGroup
  have hs₀ : Function.Surjective q₀ := M.surjective_toChartGroup
  let M' := M.rangeModel
  let S := M'.rangeSymGroup
  let L : Subgroup M.chartGroup := M'.Ktilde
  have : IsClosed (L : Set M.chartGroup) := M'.isClosed_Ktilde
  obtain ⟨C₀', hC₀, hZ⟩ := Z.exists_isCompact
  let C : Set Z := Subtype.val ⁻¹' C₀'
  have hC : IsCompact C := Z.isClosed.isClosedEmbedding_subtypeVal.isCompact_preimage hC₀
  have hcover (z : Z) : ∃ g : U, ∃ c ∈ C, g • c = z := by
    obtain ⟨g, -, c, hc, he⟩ := hZ z.2
    have hcZ : c ∈ Z := by
      have h := Z.smul_mem g⁻¹ z.2
      rwa [← he, inv_smul_smul] at h
    exact ⟨g, ⟨c, hcZ⟩, hc, Subtype.ext he⟩
  have : LocallyCompactSpace Z := Z.isClosed.isClosedEmbedding_subtypeVal.locallyCompactSpace
  let q : U →* S.G := M'.toChartGroup.comp q₀
  have hq : Continuous q := M'.continuous_toChartGroup.comp hq₀
  have ho : IsOpenMap q := M'.isOpenMap_toChartGroup.comp ho₀
  have hs : Function.Surjective q := M'.surjective_toChartGroup.comp hs₀
  obtain ⟨f, hf⟩ := S.exists_equivariant_of_proper q hq ho hs (Z := Z) C hC hcover
  let e : (U ⧸ L.comap q₀) ≃ₜ S.V :=
    (comapCosetHomeomorph q₀ L hq₀ ho₀ hs₀).trans M'.homogeneousChart
  have he (g : U) (a : U ⧸ L.comap q₀) : e (g • a) = q g • e a := by
    obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective a
    change M'.homogeneousChart (QuotientGroup.mk (q₀ (g * h))) =
      M'.toChartGroup (q₀ g) • M'.homogeneousChart (QuotientGroup.mk (q₀ h))
    rw [map_mul, ← M'.homogeneousChart_smul]
    rfl
  let φ : C(Z, U ⧸ L.comap q₀) := ⟨fun z => e.symm (f z), e.symm.continuous.comp f.continuous⟩
  have hφ (g : U) (z : Z) : φ (g • z) = g • φ z := by
    apply e.injective
    change e (e.symm (f (g • z))) = e (g • e.symm (f z))
    rw [e.apply_symm_apply, he, e.apply_symm_apply, hf]
  exact ⟨φ, hφ⟩

attribute [local irreducible] Obj.tensor Obj.ind spaceObj tensorClassMap in
theorem gammaClass_eq_id_of_res_stabilizer (M : SymmetricModel U)
    [SecondCountableTopology M.chartGroup] [LocallyCompactSpace (stabilizerPreimage M)]
    {P : Obj.{max u v} ℂ U} (η : Obj.unit ⟶ P) (D : P ⟶ Obj.unit)
    (hK : (KK.res (𝕜 := ℂ) (stabilizerPreimage M)).map (η ≫ D) =
      𝟙 ((KK.res (𝕜 := ℂ) (stabilizerPreimage M)).obj Obj.unit))
    (X : Type (max u v)) [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    [SecondCountableTopology X] [MulAction U X] [ContinuousSMul U X] [ProperSMul U X]
    (Z : CocompactSubspace U X) :
    Bost.Criterion.Gamma.gammaClass η D (spaceObj ℂ Z) = 𝟙 (spaceObj ℂ Z) := by
  have : IsClosed (stabilizerPreimage M : Set U) :=
    M.rangeModel.isClosed_Ktilde.preimage M.continuous_toChartGroup
  have : LocallyCompactSpace Z := Z.isClosed.isClosedEmbedding_subtypeVal.locallyCompactSpace
  obtain ⟨φ, hφ⟩ := exists_equivariant_stabilizerCoset.{u,v} M X Z
  exact gammaClass_eq_id_of_tensorClassMap (spaceObj ℂ Z) η D
    (tensorClassMap_spaceObj_eq_id.{u,v} (stabilizerPreimage M) hφ (η ≫ D) hK)

theorem nonempty_gammaElement_of_almostConnected
    (hU : CompactSpace (U ⧸ Subgroup.connectedComponentOfOne U))
    (hamenable : ∀ (H : Type v) [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
      [LocallyCompactSpace H] [T2Space H] [SecondCountableTopology H], InvariantRUCMean H →
      ∃ P : ProperSupportedObject.{max u v,v} H,
        ∃ b : (Obj.unit : Obj.{max u v} ℂ H) ⟶ P.obj.susp,
          ∃ d : P.obj.susp ⟶ Obj.unit, b ≫ d = 𝟙 _) :
    Nonempty (GammaElement.{u,v} U) := by
  obtain ⟨M⟩ := nonempty_symmetricModel U hU
  have : SecondCountableTopology M.chartGroup := M.secondCountableTopology_chartGroup
  obtain ⟨x, y, hxy⟩ := M.rangeModel.rangeSymGroup.exists_doubledDiracScalarFactorization
    M.rangeModel.toChartGroup M.rangeModel.continuous_toChartGroup
  obtain ⟨P, η, D, hγ⟩ := exists_stabilizer_factorization.{u,v} M hamenable x y
  have hres (N : Subgroup U) [LocallyCompactSpace N] (L : Subgroup M.chartGroup)
      [LocallyCompactSpace L] (hL : IsCompact (L : Set M.chartGroup))
      (hm : ∀ n ∈ N, M.toChartGroup n ∈ L) :
      (KK.res (𝕜 := ℂ) N).map (η ≫ D) = 𝟙 ((KK.res (𝕜 := ℂ) N).obj Obj.unit) := by
    have h1 : (KK.res (𝕜 := ℂ) L).map (x ≫ y) = 𝟙 ((KK.res (𝕜 := ℂ) L).obj Obj.unit) := by
      rw [Functor.map_comp]
      exact hxy ⟨L, hL⟩
    rw [hγ]
    exact res_reindexUnit_conj_eq_id.{u,v} M.toChartGroup M.continuous_toChartGroup N L hm
      (x ≫ y) h1
  refine ⟨{
    proper := P
    eta := η
    dirac := D
    gammaClass_eq_id := ?_
    res_eq_id := fun N _ hN => ?_ }⟩
  · intro X _ _ _ _ _ _ _ Z
    have : LocallyCompactSpace (stabilizerPreimage M) :=
      (M.rangeModel.isClosed_Ktilde.preimage M.continuous_toChartGroup).locallyCompactSpace
    have : LocallyCompactSpace M.rangeModel.Ktilde :=
      M.rangeModel.isClosed_Ktilde.locallyCompactSpace
    exact gammaClass_eq_id_of_res_stabilizer.{u,v} M η D
      (hres (stabilizerPreimage M) M.rangeModel.Ktilde M.isCompact_rangeModel_Ktilde
        fun _ hn => hn) X Z
  · have : LocallyCompactSpace (N.map M.toChartGroup) :=
      (hN.image M.continuous_toChartGroup).isClosed.locallyCompactSpace
    exact hres N (N.map M.toChartGroup) (hN.image M.continuous_toChartGroup)
      fun n hn => ⟨n, hn, rfl⟩

end Assembly

end Bost.MeyerNest
