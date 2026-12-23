module

public import Bost.MeyerNest.CompactStageResolution
public import Bost.MeyerNest.CompactInducedTop
public import Bost.KK.Orbit.OpenSubgroupCompactLocalizing
public import Bost.MeyerNest.DiracTriangle
public import Bost.MeyerNest.CompactComponents

@[expose] public noncomputable section

open CategoryTheory Set Topology Limits Pretriangulated

namespace Bost.MeyerNest

open KK Analytic Orbit Criterion.Haar

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

set_option hygiene false in
local notation "S" => (KK.suspension : Obj.{max u v} ℂ G ⥤ Obj.{max u v} ℂ G)

attribute [local instance] instPretriangulatedStabObjSuspension

theorem exists_complexDiracMap_of_stages
    (h : ∀ (U : CompactOpenStage G) (A : Obj.{max u v} ℂ (acting U)),
      ∃ P : Obj.{max u v} ℂ (acting U), ∃ f : P ⟶ A,
        (let SU := (KK.suspension : Obj.{max u v} ℂ (acting U) ⥤ _)
         letI := (KKCone.coneClass (𝕜 := ℂ) (G := acting U)).pretriangulated
         localizingClosure compactInducedComplex.{u,v} (Stable.mk SU P 0)) ∧ WeakMap f)
    (A : Obj.{max u v} ℂ G) :
    ∃ P : Obj.{max u v} ℂ G, ∃ d : P ⟶ A,
      localizingClosure compactInducedComplex.{u,v} (Stable.mk S P 0) ∧ WeakMap d := by
  apply exists_weakMap_of_openStageReplacements _
    (isLocalizing_localizingClosure compactInducedComplex.{u,v}) _ A
  intro U X
  obtain ⟨P,f,hP,hf⟩ := h U (X.res (acting U))
  exact ⟨P,f,indObj_compactInducedLocalizing (liftOpenSubgroup G U.1) P 0 hP,hf⟩

theorem exists_complexDiracMap_of_compactComponent
    (hG : IsCompact (identityComponent G : Set G))
    (A : Obj.{max u v} ℂ G) :
    ∃ P : Obj.{max u v} ℂ G, ∃ d : P ⟶ A,
      localizingClosure compactInducedComplex.{u,v} (Stable.mk S P 0) ∧ WeakMap d := by
  apply exists_complexDiracMap_of_stages _ A
  intro U X
  let : CompactSpace (acting U) := isCompact_iff_compactSpace.mp (compact_liftOpenSubgroup hG U)
  refine ⟨X,𝟙 X,?_,WeakMap.of_iso (𝟙 X)⟩
  exact le_localizingClosure compactInducedComplex.{u,v} _ (compactInduced_of_compact X)

theorem exists_complexDiracTriangle_of_compactComponent
    (hG : IsCompact (identityComponent G : Set G)) (A : Obj.{max u v} ℂ G) :
    ∃ (P N : Obj.{max u v} ℂ G) (d : P ⟶ A)
      (b : Stable.mk S A 0 ⟶ Stable.mk S N 0)
      (w : Stable.mk S N 0 ⟶ (Stable.mk S P 0)⟦(1 : ℤ)⟧),
      Triangle.mk ((Stable.incl S 0).map d) b w ∈ distTriang (Stable.Stab S) ∧
      localizingClosure compactInducedComplex.{u,v} (Stable.mk S P 0) ∧ WeaklyContractible N := by
  obtain ⟨P,d,hP,hd⟩ := exists_complexDiracMap_of_compactComponent hG A
  obtain ⟨N,b,w,hT,hN⟩ := weakMap_distinguished_cocone d hd
  exact ⟨P,N,d,b,w,hT,hP,hN⟩

theorem exists_complexDiracTriangle_totallyDisconnected [TotallyDisconnectedSpace G]
    (A : Obj.{max u v} ℂ G) :
    ∃ (P N : Obj.{max u v} ℂ G) (d : P ⟶ A)
      (b : Stable.mk S A 0 ⟶ Stable.mk S N 0)
      (w : Stable.mk S N 0 ⟶ (Stable.mk S P 0)⟦(1 : ℤ)⟧),
      Triangle.mk ((Stable.incl S 0).map d) b w ∈ distTriang (Stable.Stab S) ∧
      localizingClosure compactInducedComplex.{u,v} (Stable.mk S P 0) ∧ WeaklyContractible N := by
  apply exists_complexDiracTriangle_of_compactComponent _ A
  change IsCompact (connectedComponent (1:G))
  rw [connectedComponent_eq_singleton]
  exact isCompact_singleton

end Bost.MeyerNest
