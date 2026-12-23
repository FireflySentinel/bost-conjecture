module

public import Bost.KK.Orbit.OpenSubgroupLocalizing
public import Bost.KK.Orbit.CompactSubgroupTransitivity
public import Bost.Criterion.Haar.CompactInducedObjects

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Set ZeroObject

namespace Bost.KK.Orbit

open MeyerNest Criterion.Haar

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] (U : OpenSubgroup G)


set_option hygiene false in
local notation "SG" => KK.suspension.{max u v,v} (𝕜 := ℂ) (G := G)
set_option hygiene false in
local notation "SU" => KK.suspension.{max u v,v} (𝕜 := ℂ) (G := U)
local notation "KG" => Stable.Stab SG
local notation "KU" => Stable.Stab SU

local instance compactGroupPretriangulated : Pretriangulated KG :=
  (KKCone.coneClass (𝕜 := ℂ) (G := G)).pretriangulated
local instance compactSubgroupPretriangulated : Pretriangulated KU :=
  (KKCone.coneClass (𝕜 := ℂ) (G := U)).pretriangulated

theorem indObj_compactInducedLocalizing (X : Obj.{max u v} ℂ U) (n : ℤ)
    (hX : localizingClosure (compactInducedComplex.{u,v} (G := U)) (Stable.mk SU X n)) :
    localizingClosure (compactInducedComplex.{u,v} (G := G)) (Stable.mk SG (indObj U X) n) := by
  let Q : ObjectProperty KG := localizingClosure (compactInducedComplex.{u,v} (G := G))
  have hQ : IsLocalizing Q := isLocalizing_localizingClosure (compactInducedComplex.{u,v} (G := G))
  let := inductionLocus_closedUnderIso U Q hQ
  have hGen : (compactInducedComplex.{u,v} (G := U) : ObjectProperty KU) ≤
      Stable.liftProperty SU (inductionLocus U Q) := by
    rintro T ⟨K,hK,B,⟨e⟩⟩
    let : IsClosed (K : Set U) := hK.isClosed
    let : IsClosed (outerSubgroup U K : Set G) := (outerSubgroup_compact U K hK).isClosed
    have hC : compactInducedComplex.{u,v} (G := G) (Stable.mk SG (indObj U (B.ind K)) 0) :=
      ⟨outerSubgroup U K,outerSubgroup_compact U K hK,outerObj U K B,
        ⟨(Stable.incl SG 0).mapIso (compactSubgroupInductionIso U K B hK).symm⟩⟩
    exact ⟨B.ind K,0,⟨e⟩,le_localizingClosure (compactInducedComplex.{u,v} (G := G)) _ hC⟩
  have hh := localizingClosure_le (inductionLocus_isLocalizing U Q hQ) hGen _ hX
  have hx : inductionLocus U Q X :=
    (Stable.liftProperty_mk SU (inductionLocus U Q) (inductionLocus_susp U Q hQ) X n).mp hh
  have hs := hQ.prop_shift hx (-n)
  change Q (Stable.mk SG (indObj U X) (0-(-n))) at hs
  rwa [zero_sub,neg_neg] at hs

end Bost.KK.Orbit
