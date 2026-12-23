module

public import Bost.Analytic.FiberTelescope
public import Bost.KK.Orbit.FiniteStage

@[expose] public noncomputable section

namespace Bost.KK.Orbit

open Analytic Analytic.Approximation MeyerNest CategoryTheory CategoryTheory.Limits

universe u v


variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    {𝕜 : Type} [RCLike 𝕜] {A B W N : Obj.{u} 𝕜 G}

open KKCone

variable (T : Sequence A) (r : SkandalisFactorization (telescopeMap T.X T.r))
  (e : suspension.obj B ≅ KKCone.obj r.η)
  (hs : ∀ U : CompactOpenStage G, ∃ m, T.SplitAfter (restrictions U) m)

include hs in
theorem telescope_factor :
    ∃ (g : (∐ T.X) ⟶ B) (f : B ⟶ A), g ≫ f = T.evaluate ∧ StageEquivalence f ∧
      suspension.map g = ofHom (incl r.η) ≫ e.inv := by
  have : IsIso (ofHom r.θ) := ⟨⟨r.inv,r.hom_inv,r.inv_hom⟩⟩
  let g : (∐ T.X) ⟶ B := suspension.preimage (ofHom (incl r.η) ≫ e.inv)
  have hg : suspension.map g = ofHom (incl r.η) ≫ e.inv := suspension.map_preimage _
  have hz : telescopeMap T.X T.r ≫ g = 0 := by
    apply (cancel_epi (ofHom r.θ)).1
    rw [← Category.assoc,r.fac,comp_zero]
    apply suspension.map_injective
    erw [Functor.map_comp,suspension_map_ofHom,hg,← Category.assoc,
      susp_incl,zero_comp,suspension.map_zero]
  have hh : ofHom r.η ≫ T.evaluate = 0 := by
    rw [← r.fac,Category.assoc,T.shift_evaluate,comp_zero]
  obtain ⟨f,hf⟩ := cofiber_lift r.η e g hg T.evaluate hh
  refine ⟨g,f,hf.symm,?_,hg⟩
  intro U
  obtain ⟨m,hm⟩ := hs U
  have := Coproduct.restriction_preserves.{u} (ι := ℕ) (𝕜 := 𝕜) (acting U)
  apply T.split_iso (res (acting U)) hm g hz _ f hf.symm
  intro he
  apply cofiber_epi r.η e g hg (acting U)
  rw [← r.fac,Functor.map_comp]
  infer_instance

theorem telescope_factor_compact
    (hc : ∀ (K : Subgroup G) (hK : IsCompact (K : Set G)),
      letI : LocallyCompactSpace K := hK.isClosed.locallyCompactSpace
      ∃ m, T.SplitAfter (res K) m) :
    ∃ (g : (∐ T.X) ⟶ B) (f : B ⟶ A), g ≫ f = T.evaluate ∧ WeakMap f ∧
      suspension.map g = ofHom (incl r.η) ≫ e.inv := by
  have : IsIso (ofHom r.θ) := ⟨⟨r.inv,r.hom_inv,r.inv_hom⟩⟩
  let g : (∐ T.X) ⟶ B := suspension.preimage (ofHom (incl r.η) ≫ e.inv)
  have hg : suspension.map g = ofHom (incl r.η) ≫ e.inv := suspension.map_preimage _
  have hz : telescopeMap T.X T.r ≫ g = 0 := by
    apply (cancel_epi (ofHom r.θ)).1
    rw [← Category.assoc,r.fac,comp_zero]
    apply suspension.map_injective
    erw [Functor.map_comp,suspension_map_ofHom,hg,← Category.assoc,
      susp_incl,zero_comp,suspension.map_zero]
  have hh : ofHom r.η ≫ T.evaluate = 0 := by
    rw [← r.fac,Category.assoc,T.shift_evaluate,comp_zero]
  obtain ⟨f,hf⟩ := cofiber_lift r.η e g hg T.evaluate hh
  refine ⟨g,f,hf.symm,?_,hg⟩
  intro K hK
  letI : LocallyCompactSpace K := hK.isClosed.locallyCompactSpace
  obtain ⟨m,hm⟩ := hc K hK
  have := Coproduct.restriction_preserves.{u} (ι := ℕ) (𝕜 := 𝕜) K
  apply T.split_iso (res K) hm g hz _ f hf.symm
  intro he
  apply cofiber_epi r.η e g hg K
  rw [← r.fac,Functor.map_comp]
  infer_instance


end Bost.KK.Orbit
