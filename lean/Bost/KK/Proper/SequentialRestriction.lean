module

public import Bost.KK.Proper.Sequential

@[expose] public noncomputable section

namespace Bost.KK.Proper

open Analytic Orbit MeyerNest CategoryTheory CategoryTheory.Limits

universe u v


variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    {𝕜 : Type} [RCLike 𝕜] {A B W N : Obj.{u} 𝕜 G}


open KKCone

variable (K : Subgroup G) [LocallyCompactSpace K]

theorem res_susp_zero_hom (f : EquivHom A B) (h : (res K).map (ofHom f) = 0) :
    (res K).map (suspension.map (ofHom f)) = 0 := by
  erw [suspension_map_ofHom, res_ofHom]
  rw [res_ofHom] at h
  have he := (congrArg suspension.map h).trans (suspension.map_zero _ _)
  erw [suspension_map_ofHom] at he
  exact he

theorem res_of_susp_zero_hom
    (f : EquivHom A B) (h : (res K).map (suspension.map (ofHom f)) = 0) :
    (res K).map (ofHom f) = 0 := by
  erw [suspension_map_ofHom, res_ofHom] at h
  rw [res_ofHom]
  apply suspension.map_injective
  erw [suspension_map_ofHom, suspension.map_zero]
  exact h

theorem res_susp_zero (f : A ⟶ B) (h : (res K).map f = 0) :
    (res K).map (suspension.map f) = 0 := by
  obtain ⟨q⟩ := nonempty_skandalisFactorization f
  have : IsIso (ofHom q.θ) := ⟨⟨q.inv,q.hom_inv,q.inv_hom⟩⟩
  apply (cancel_epi ((res K).map (suspension.map (ofHom q.θ)))).mp
  rw [← Functor.map_comp, ← Functor.map_comp,q.fac,comp_zero]
  apply res_susp_zero_hom
  rw [← q.fac,Functor.map_comp,h,comp_zero]

theorem res_of_susp_zero
    (f : A ⟶ B) (h : (res K).map (suspension.map f) = 0) : (res K).map f = 0 := by
  obtain ⟨q⟩ := nonempty_skandalisFactorization f
  have : IsIso (ofHom q.θ) := ⟨⟨q.inv,q.hom_inv,q.inv_hom⟩⟩
  apply (cancel_epi ((res K).map (ofHom q.θ))).mp
  rw [← Functor.map_comp,q.fac,comp_zero]
  apply res_of_susp_zero_hom
  rw [← q.fac,Functor.map_comp,Functor.map_comp,h,comp_zero]

end Bost.KK.Proper
