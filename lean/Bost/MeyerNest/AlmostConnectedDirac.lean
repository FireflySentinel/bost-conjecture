module

public import Bost.MeyerNest.DoubledInducedCoefficient
public import Bost.MeyerNest.DoubledDiracSplit
public import Bost.MeyerNest.ClosedInductionCompactLocalizing
public import Bost.MeyerNest.DiracFromScalar
public import Bost.MeyerNest.ComplexDiracResolution
public import Bost.MeyerNest.UniverseInduced
public import Bost.Almost.UniverseGroup

@[expose] public noncomputable section

open Set CategoryTheory Limits Pretriangulated MeasureTheory MeasureTheory.Measure TopologicalSpace

namespace Bost.MeyerNest

open Bost.KK Bost.Analytic Bost.KK.Orbit Bost.Criterion.Haar Bost.LieQuotient

local instance (H : Type) [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [T2Space H] [LocallyCompactSpace H] [SecondCountableTopology H] :
    Pretriangulated (Stable.Stab (KK.suspension : Obj.{0} ℂ H ⥤ Obj.{0} ℂ H)) :=
  (KKCone.coneClass (𝕜:=ℂ) (G:=H)).pretriangulated

abbrev compactInducedLocalizingAtZero {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [T2Space H] [LocallyCompactSpace H] [SecondCountableTopology H] (P : Obj.{0} ℂ H) :=
  localizingClosure compactInducedComplex.{0,0} (Stable.mk KK.suspension P 0)

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

theorem exists_almostConnected_complexDiracMap
    (hAmenable : ∀ (H : Type) [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
      [LocallyCompactSpace H] [T2Space H] [SecondCountableTopology H],
      InvariantRUCMean H → ∀ P : Obj.{0} ℂ H, compactInducedLocalizingAtZero P)
    (hG : CompactSpace (G ⧸ Subgroup.connectedComponentOfOne G)) (A : Obj.{0} ℂ G) :
    ∃ (P : Obj.{0} ℂ G) (d : P ⟶ A), compactInducedLocalizingAtZero P ∧ WeakMap d := by
  obtain ⟨M⟩ := nonempty_symmetricModel G hG
  let : IsClosed (M.Ktilde : Set G) := M.isClosed_Ktilde
  let : LocallyCompactSpace M.Ktilde := M.isClosed_Ktilde.locallyCompactSpace
  let : MeasurableSpace M.Ktilde := borel _
  let : BorelSpace M.Ktilde := ⟨rfl⟩
  let μ := haarMeasure (Classical.choice (PositiveCompacts.nonempty' (α:=M.Ktilde)))
  have hB : compactInducedLocalizingAtZero M.doubledStabilizerObject :=
    hAmenable M.Ktilde M.nonempty_invariantMean_Ktilde.some _
  have hInd : compactInducedLocalizingAtZero (M.doubledStabilizerObject.ind M.Ktilde) :=
    ClosedInduction.ind_compactInducedLocalizing M.Ktilde μ _ hB
  have hP := (isLocalizing_localizingClosure compactInducedComplex.{0,0}).prop_of_iso
    ((Stable.incl KK.suspension 0).mapIso M.doubledCliffordInductionIso.symm) hInd
  obtain ⟨d,hd⟩ := M.rangeSymGroup.exists_doubledDiracScalarSplit M.toChartGroup M.continuous_toChartGroup
  exact exists_complexDiracMap_of_scalarSplitting d hP hd A

theorem exists_complexDiracMap_of_amenable_localizing
    (hAmenable : ∀ (H : Type) [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
      [LocallyCompactSpace H] [T2Space H] [SecondCountableTopology H],
      InvariantRUCMean H → ∀ P : Obj.{0} ℂ H, compactInducedLocalizingAtZero P)
    (A : Obj.{0} ℂ G) :
    ∃ (P : Obj.{0} ℂ G) (d : P ⟶ A), compactInducedLocalizingAtZero P ∧ WeakMap d := by
  apply exists_complexDiracMap_of_stages _ A
  intro U X
  let hU : CompactSpace (ComponentQuotient (liftOpenSubgroup G U.val)) :=
    compactSpace_componentQuotient_of_compactOpenStage U
  exact exists_almostConnected_complexDiracMap hAmenable hU X

universe u v

section Universe

variable {J : Type v} [Group J] [TopologicalSpace J] [IsTopologicalGroup J]
  [LocallyCompactSpace J] [T2Space J] [SecondCountableTopology J]

set_option hygiene false in
local notation "S" => (KK.suspension : Obj.{max u v} ℂ J ⥤ Obj.{max u v} ℂ J)

local instance : Pretriangulated (Stable.Stab S) :=
  (KKCone.coneClass (𝕜:=ℂ) (G:=J)).pretriangulated

theorem exists_complexDiracMap_of_amenable
    (hAmenable : ∀ (H : Type) [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
      [LocallyCompactSpace H] [T2Space H] [SecondCountableTopology H],
      InvariantRUCMean H → ∀ P : Obj.{0} ℂ H, compactInducedLocalizingAtZero P)
    (A : Obj.{max u v} ℂ J) :
    ∃ (P : Obj.{max u v} ℂ J) (d : P ⟶ A),
      localizingClosure compactInducedComplex.{u,v} (Stable.mk S P 0) ∧ WeakMap d := by
  let H := Bost.Almost.smallGroup J
  let : Small.{0} J := Criterion.Universal.small_secondCountable J
  let e : J ≃* H := (Shrink.mulEquiv (α := J)).symm
  have he : Continuous e := Bost.Almost.continuous_smallGroupFrom J
  have hei : Continuous e.symm := Bost.Almost.continuous_smallGroupTo J
  let A₀ := (KK.CoefficientUniverse.obj.{max u v,0,v} A).pullback e.symm.toMonoidHom hei
  obtain ⟨P,d,hP,hd⟩ := exists_complexDiracMap_of_amenable_localizing hAmenable A₀
  let F := reindex.{0,max u v,v,0} e.toMonoidHom he
  let j := reindexRoundTrip.{u,v} e he hei A
  exact ⟨F.obj P,F.map d ≫ j.hom,reindex_compactInducedLocalizing e he hei hP,
    (reindex_weakMap e he hd).comp (WeakMap.of_iso j.hom)⟩

theorem exists_complexDiracTriangle_of_amenable
    (hAmenable : ∀ (H : Type) [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
      [LocallyCompactSpace H] [T2Space H] [SecondCountableTopology H],
      InvariantRUCMean H → ∀ P : Obj.{0} ℂ H, compactInducedLocalizingAtZero P)
    (A : Obj.{max u v} ℂ J) :
    ∃ (P N : Obj.{max u v} ℂ J) (d : P ⟶ A)
      (a : Stable.mk S N.susp 0 ⟶ Stable.mk S P 0)
      (b : Stable.mk S A 0 ⟶ (Stable.mk S N.susp 0)⟦(1 : ℤ)⟧),
      Triangle.mk a ((Stable.incl S 0).map d) b ∈ distTriang (Stable.Stab S) ∧
        localizingClosure compactInducedComplex.{u,v} (Stable.mk S P 0) ∧ WeaklyContractible N := by
  obtain ⟨P,d,hP,hd⟩ := exists_complexDiracMap_of_amenable hAmenable A
  obtain ⟨N,a,b,hT,hN⟩ := weakMap_distinguished_dirac d hd
  exact ⟨P,N,d,a,b,hT,hP,hN⟩

end Universe

end Bost.MeyerNest
