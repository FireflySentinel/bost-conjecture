module

public import Bost.KK.Excision.ConePositive
public import Bost.KK.Excision.Inverse
public import Bost.KK.SuspensionFullyFaithful
public import Bost.MeyerNest.KKCone.Cofiber

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace Bost.KK.Excision.SemiSplit

open Analytic Statement MeyerNest.KKCone

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] {J A Q : Obj.{u} ℂ G}
  {i : EquivHom J A} {p : EquivHom A Q} (E : SemiSplit i p)

theorem isZero_coneIdentity (X : Obj.{u} ℂ G) : IsZero (obj (EquivHom.id X)) := by
  have : IsIso (ofHom (EquivHom.id X)) := by
    rw [ofHom_id]
    infer_instance
  exact (IsZero.iff_id_eq_zero _).mpr (cone_id_zero (EquivHom.id X))

include E in
theorem isZero_coneKernel : IsZero (obj E.coneInclusion) := by
  have hB := isZero_coneIdentity (obj p)
  have hC := isZero_coneIdentity Q
  have : IsIso (ofHom (coneQuotient p)) :=
    ⟨⟨0, hB.eq_of_src _ _, hC.eq_of_src _ _⟩⟩
  obtain ⟨u, hu⟩ := E.coneSplit.exists_leftInverse
  refine (IsZero.iff_id_eq_zero _).mpr ?_
  rw [← hu, ← Category.id_comp u, cone_id_zero (coneQuotient p), zero_comp, comp_zero]

instance isIso_coneInclusion : IsIso (ofHom E.coneInclusion) := by
  obtain ⟨u, hu⟩ := E.exists_leftInverse
  refine ⟨u, hu, ?_⟩
  have h : ofHom E.coneInclusion ≫ (u ≫ ofHom E.coneInclusion - 𝟙 _) = 0 := by
    rw [Preadditive.comp_sub, ← Category.assoc, hu, Category.id_comp, Category.comp_id, sub_self]
  obtain ⟨b, hb⟩ := factor_incl E.coneInclusion _ h
  have hb0 : b = 0 := E.isZero_coneKernel.eq_of_src _ _
  rw [hb0, comp_zero] at hb
  have h0 : suspension.map (u ≫ ofHom E.coneInclusion - 𝟙 (obj p)) = 0 := hb.symm
  exact sub_eq_zero.mp (suspension.map_injective (h0.trans (Functor.map_zero suspension _ _).symm))

end Bost.KK.Excision.SemiSplit
