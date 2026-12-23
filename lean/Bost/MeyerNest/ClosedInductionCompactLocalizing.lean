module

public import Bost.MeyerNest.ClosedInductionLocalizing
public import Bost.MeyerNest.ClosedInductionStages
public import Bost.Criterion.Haar.CompactInducedObjects

@[expose] public noncomputable section

open CategoryTheory Limits Pretriangulated MeasureTheory MeasureTheory.Measure

namespace Bost.MeyerNest.ClosedInduction

open KK Criterion.Haar

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  (H : Subgroup G) [hH : IsClosed (H : Set G)]
  [MeasurableSpace H] [BorelSpace H] (μ : Measure H) [IsHaarMeasure μ]

local instance : LocallyCompactSpace H := hH.locallyCompactSpace

set_option hygiene false in
local notation "SG" => (KK.suspension : Obj.{max u v} ℂ G ⥤ Obj.{max u v} ℂ G)
set_option hygiene false in
local notation "SH" => (KK.suspension : Obj.{max u v} ℂ H ⥤ Obj.{max u v} ℂ H)
local notation "KG" => Stable.Stab SG
local notation "KH" => Stable.Stab SH

local instance : Pretriangulated KG := (KKCone.coneClass (𝕜 := ℂ) (G := G)).pretriangulated
local instance : Pretriangulated KH := (KKCone.coneClass (𝕜 := ℂ) (G := H)).pretriangulated

include μ in
theorem ind_compactInducedLocalizing (X : Obj.{max u v} ℂ H)
    (hX : localizingClosure compactInducedComplex.{u,v} (Stable.mk SH X 0)) :
    localizingClosure compactInducedComplex.{u,v} (Stable.mk SG (X.ind H) 0) := by
  let Q : ObjectProperty KG := localizingClosure compactInducedComplex.{u,v}
  have hQ : IsLocalizing Q := isLocalizing_localizingClosure _
  let : (inductionLocus H Q).IsClosedUnderIsomorphisms :=
    ⟨fun e h => inductionLocus_iso H μ Q hQ e h⟩
  have hGen : (compactInducedComplex.{u,v} (G := H) : ObjectProperty KH) ≤
      Stable.liftProperty SH (inductionLocus H Q) := by
    rintro T ⟨K,hK,B,⟨e⟩⟩
    let : IsClosed (K : Set H) := hK.isClosed
    have hL := outerSubgroup_compact H K hK
    let : IsClosed (outerSubgroup H K : Set G) := hL.isClosed
    refine ⟨B.ind K,0,⟨e⟩,?_⟩
    apply le_localizingClosure compactInducedComplex.{u,v}
    exact ⟨outerSubgroup H K,hL,outerObj H K B,
      ⟨(Stable.incl SG 0).mapIso (indStagesIso H K hK B)⟩⟩
  exact (Stable.liftProperty_mk SH (inductionLocus H Q)
    (inductionLocus_susp H μ Q hQ) X 0).mp
    (localizingClosure_le (inductionLocus_isLocalizing H μ Q hQ) hGen _ hX)

end Bost.MeyerNest.ClosedInduction
