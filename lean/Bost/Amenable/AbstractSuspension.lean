module

public import Bost.Amenable.ProperTensorVanishing
public import Bost.KK.External.CategoryComposition

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Bost
open Bost.KK Bost.KK.Proper Bost.MeyerNest

namespace Bost.Amenable

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  (P : HigsonKasparov.ProperSupportedObject.{max u v,v} G)
  (N : Obj.{max u v} ℂ G)

theorem weaklyContractible_isZero_of_suspendedProperFactor
    (b : (Obj.unit : Obj.{max u v} ℂ G) ⟶ P.obj.susp)
    (d : P.obj.susp ⟶ (Obj.unit : Obj.{max u v} ℂ G))
    (hbd : b ≫ d=𝟙 _) (hN : WeaklyContractible N) : IsZero N := by
  have hZ : IsZero (P.obj.susp.tensor N) := by
    have h := (suspension (𝕜:=ℂ) (G:=G)).map_isZero (P.properTensor_isZero N hN)
    exact h.of_iso (tensorSuspIso (EquivHom.id P.obj) N)
  have hid : 𝟙 ((Obj.unit : Obj.{max u v} ℂ G).tensor N)=0 := by
    rw [← tensorClassMap_id,← hbd,tensorClassMap_comp,hZ.eq_of_src (tensorClassMap N d) 0,
      comp_zero]
  exact ((IsZero.iff_id_eq_zero _).mpr hid).of_iso (tensorUnitIso N).symm

end Bost.Amenable
