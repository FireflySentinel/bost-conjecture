module

public import Bost.MeyerNest.CompactStageResolution
public import Bost.MeyerNest.CompactComponents
public import Bost.MeyerNest.DiracTriangle
public import Bost.MeyerNest.OpenInductionIso
public import Bost.KK.Complexify.Localizing

@[expose] public noncomputable section

open CategoryTheory Set Topology

namespace Bost.MeyerNest

open KK Analytic Orbit

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

set_option hygiene false in
local notation "S" => (KK.suspension : Obj.{max u v} ℝ G ⥤ Obj.{max u v} ℝ G)

local instance : Pretriangulated (Stable.Stab S) :=
  (KKCone.coneClass (𝕜 := ℝ) (G := G)).pretriangulated

theorem exists_realDiracMap_of_compactComponent
    (hG : IsCompact (identityComponent G : Set G)) (A : Obj.{max u v} ℝ G) :
    ∃ P : Obj.{max u v} ℝ G, ∃ d : P ⟶ A,
      Complexify.compactInducedRealLocalizing.{u,v} (Stable.mk S P 0) ∧ WeakMap d := by
  apply exists_weakMap_of_openStageReplacements _
    (isLocalizing_localizingClosure Complexify.compactInducedReal.{u,v}) _ A
  intro U X
  let L := liftOpenSubgroup G U.1
  let P := X.res (acting U)
  have hL : IsCompact (L.toSubgroup : Set G) := compact_liftOpenSubgroup hG U
  letI : IsClosed (L.toSubgroup : Set G) := hL.isClosed
  obtain ⟨e⟩ := realInductionOpenIso L P
  refine ⟨P,𝟙 P,?_,WeakMap.of_iso (𝟙 P)⟩
  exact le_localizingClosure Complexify.compactInducedReal.{u,v} _
    ⟨L.toSubgroup,hL,P,⟨(Stable.incl S 0).mapIso e⟩⟩

theorem exists_realDiracTriangle_of_compactComponent
    (hG : IsCompact (identityComponent G : Set G)) (A : Obj.{max u v} ℝ G) :
    ∃ (P N : Obj.{max u v} ℝ G) (d : P ⟶ A)
      (b : Stable.mk S A 0 ⟶ Stable.mk S N 0)
      (w : Stable.mk S N 0 ⟶ (Stable.mk S P 0)⟦(1 : ℤ)⟧),
      Triangle.mk ((Stable.incl S 0).map d) b w ∈ distTriang (Stable.Stab S) ∧
      Complexify.compactInducedRealLocalizing.{u,v} (Stable.mk S P 0) ∧ WeaklyContractible N := by
  obtain ⟨P,d,hP,hd⟩ := exists_realDiracMap_of_compactComponent hG A
  obtain ⟨N,b,w,hT,hN⟩ := weakMap_distinguished_cocone d hd
  exact ⟨P,N,d,b,w,hT,hP,hN⟩

end Bost.MeyerNest
