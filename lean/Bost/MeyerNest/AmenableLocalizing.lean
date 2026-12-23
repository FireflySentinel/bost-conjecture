module

public import Bost.MeyerNest.ProperSupportLocalizing
public import Bost.LocallyCompact.InvariantMean

@[expose] public noncomputable section

open CategoryTheory

namespace Bost.MeyerNest

open Bost.KK Bost.Analytic Bost.Amenable.HigsonKasparov Bost.Criterion.Haar

universe u v

section Retract

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

local instance amenableStabPretriangulated : Pretriangulated
    (Stable.Stab (KK.suspension : Obj.{max u v} ℂ G ⥤ Obj.{max u v} ℂ G)) :=
  (KKCone.coneClass (𝕜 := ℂ) (G := G)).pretriangulated

theorem all_mem_of_suspended_unit_retract (P : ProperSupportedObject.{max u v,v} G)
    (b : (Obj.unit : Obj.{max u v} ℂ G) ⟶ P.obj.susp) (d : P.obj.susp ⟶ Obj.unit)
    (h : b ≫ d = 𝟙 Obj.unit) (N : Obj.{max u v} ℂ G) :
    localizingClosure compactInducedComplex.{u,v} (Stable.mk KK.suspension N 0) := by
  have hL : IsLocalizing (localizingClosure (compactInducedComplex.{u,v} (G := G))) :=
    isLocalizing_localizingClosure _
  let j := Stable.incl (KK.suspension : Obj.{max u v} ℂ G ⥤ Obj.{max u v} ℂ G) 0
  have hP : localizingClosure compactInducedComplex.{u,v} (j.obj P.obj.susp) :=
    (atZero_susp _ hL P.obj).mpr P.compactInducedLocalizing
  have hUnit : localizingClosure compactInducedComplex.{u,v} (j.obj Obj.unit) :=
    hL.prop_retract (j.map b) (j.map d) (by rw [← j.map_comp,h,j.map_id]) hP
  have hTensor := compactInducedLocalizing_tensor N (Obj.unit : Obj.{max u v} ℂ G) hUnit
  exact hL.prop_of_iso (j.mapIso (tensorRightUnitIso N)) hTensor

end Retract

theorem amenable_compactInducedLocalizing
    (hHK : ∀ (H : Type) [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
      [LocallyCompactSpace H] [T2Space H] [SecondCountableTopology H], InvariantRUCMean H →
      ∃ P : ProperSupportedObject.{0,0} H,
        ∃ b : (Obj.unit : Obj.{0} ℂ H) ⟶ P.obj.susp,
          ∃ d : P.obj.susp ⟶ Obj.unit, b ≫ d = 𝟙 _)
    (H : Type) [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [LocallyCompactSpace H] [T2Space H] [SecondCountableTopology H]
    (m : InvariantRUCMean H) (N : Obj.{0} ℂ H) :
    letI : Pretriangulated (Stable.Stab (KK.suspension : Obj.{0} ℂ H ⥤ Obj.{0} ℂ H)) :=
      (KKCone.coneClass (𝕜 := ℂ) (G := H)).pretriangulated
    localizingClosure compactInducedComplex.{0,0} (Stable.mk KK.suspension N 0) := by
  obtain ⟨P,b,d,h⟩ := hHK H m
  exact all_mem_of_suspended_unit_retract.{0,0} P b d h N

end Bost.MeyerNest
