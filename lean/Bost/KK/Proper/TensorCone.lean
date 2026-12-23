module

public import Bost.KK.Proper.TensorConeAlgebra
public import Bost.MeyerNest.KKCone.PullbackExact

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace Bost.KK.Proper

open Bost.MeyerNest.KKCone

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  {X Y : Obj.{u} ℂ G} (f : EquivHom X Y) (D : Obj.{u} ℂ G)

local notation "F" => Obj.tensorRightHom D f

theorem cone_isZero_of_vertices (hX : IsZero X) (hY : IsZero Y) : IsZero (obj f) := by
  rw [IsZero.iff_id_eq_zero]
  have h : ofHom (incl f) ≫ 𝟙 (obj f) = 0 :=
    ((suspension (𝕜:=ℂ) (G:=G)).map_isZero hY).eq_of_src _ _
  obtain ⟨g,hg⟩ := factor_incl_unsusp f (𝟙 (obj f)) h
  rw [hg,hX.eq_of_src g 0,comp_zero]

theorem tensorCone_isZero (hX : IsZero (X.tensor D)) (hY : IsZero (Y.tensor D)) :
    IsZero ((obj f).tensor D) :=
  (cone_isZero_of_vertices F hX hY).of_iso (tensorConeIso f D)

include f in
theorem isZero_of_tensorSusp (h : IsZero (Y.susp.tensor D)) : IsZero (Y.tensor D) := by
  have h' := h.of_iso (tensorSuspIso f D).symm
  rw [IsZero.iff_id_eq_zero] at h' ⊢
  apply (suspension (𝕜:=ℂ) (G:=G)).map_injective
  rw [CategoryTheory.Functor.map_id,CategoryTheory.Functor.map_zero]
  exact h'

end Bost.KK.Proper
