module

public import Bost.Amenable.HigsonKasparovChangeSection
public import Bost.Amenable.HigsonKasparovAverage
public import Bost.Amenable.Asymptotic.EtaUniqueGeneric

@[expose] public section

noncomputable section
open Set Filter Topology
open scoped CStarAlgebra ZeroAtInfty

namespace Bost.Amenable.HigsonKasparov

open Bost.Analytic Bost.Asymptotic Bost.KK ProperExtension Bost.Statement OAI.Pureness

universe u v w

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] {A D : Bost.KK.Obj.{u} ℂ G} (E : HilbertObj D)
  {F : Type w} [NonUnitalCStarAlgebra F] (β : IsometricAction ℂ G F)
  (q : F →⋆ₙₐ[ℂ] A.alg.carrier)
  (hq : ∀ g f, q (β g f) = A.alg.action g (q f))
  (ρ : F →⋆ₙₐ[ℂ] E.module.NormContinuousEndomorphismAlgebra)
  (hρ : ∀ g f, ρ (β g f) = E.module.normContinuousEndomorphismAction g (ρ f))
  (hk : ∀ f, q f = 0 → ρ f ∈ compactPart E.module)

def sectionOperator (σ : A.alg.carrier → F) (a : A.alg.carrier) :
    E.module.hilbert.adjointable :=
  E.module.normContinuousEndomorphism (ρ (σ a))

include hk in
omit [IsTopologicalGroup G] [LocallyCompactSpace G] in
theorem extensionDefect_mem (f : F) (hf : q f = 0) :
    E.module.normContinuousEndomorphism (ρ f) ∈ range E.compactsInclusion :=
  (E.mem_range_compactsInclusion _).mpr ((mem_compactPart _ _).mp (hk f hf))

include hq hρ hk in
theorem classes_eq_of_sections (σ σ' : A.alg.carrier → F) (hσ : ∀ a, q (σ a) = a)
    (hσ' : ∀ a, q (σ' a) = a)
    (u : QuasicentralUnit E.compacts.alg.action E.compactsInclusion
      (range (sectionOperator E ρ σ)))
    (v : QuasicentralUnit E.compacts.alg.action E.compactsInclusion
      (range (sectionOperator E ρ σ')))
    (φ ψ : AsymptoticMorphism (suspensionAction A.alg.action 1) E.compacts.alg.action)
    (hφ : ∀ (f : C₀(openCube 1, ℂ)) (a : A.alg.carrier), Tendsto (fun t =>
      E.compactsInclusion (φ.map t (scalarCoefficientSection f a)) -
        cfc (extendZero cubeCoordinate f) (E.compactsInclusion (u.unit t)) *
          sectionOperator E ρ σ a) atTop (𝓝 0))
    (hψ : ∀ (f : C₀(openCube 1, ℂ)) (a : A.alg.carrier), Tendsto (fun t =>
      E.compactsInclusion (ψ.map t (scalarCoefficientSection f a)) -
        cfc (extendZero cubeCoordinate f) (E.compactsInclusion (v.unit t)) *
          sectionOperator E ρ σ' a) atTop (𝓝 0)) :
    Quotient.mk (moduleHomotopySetoid A.susp D) ⟨E, φ⟩ =
      Quotient.mk (moduleHomotopySetoid A.susp D) ⟨E, ψ⟩ := by
  have : E.compacts.alg.action.StronglyContinuous := E.compacts.continuous
  have hd (a : A.alg.carrier) : (sectionOperator E ρ σ a - sectionOperator E ρ σ' a).val ∈
      E.module.hilbert.compactOperators := by
    have h1 : q (σ a - σ' a) = 0 := by rw [map_sub, hσ, hσ', sub_self]
    have h2 := (mem_compactPart _ _).mp (hk _ h1)
    rw [map_sub ρ] at h2
    exact h2
  have hmem (f : F) (hf : q f = 0) := extensionDefect_mem E q ρ hk f hf
  refine E.classes_eq_of_eqvGen (A := A.susp) ?_
  refine eqvGen_homotopy_adjointable E.module.hilbert E.compacts.alg
    (multiplierAction E.module) E.compactsInclusion E.compactsInclusion_injective
    E.exists_compactsInclusion_mul E.compactsInclusion_equivariant (sectionOperator E ρ σ')
    (fun a => E.module.normContinuousEndomorphism_continuous (ρ (σ' a)))
    (fun a b => ?_) (fun a b => ?_) (fun c a => ?_) (fun a => ?_) A.alg.action (fun g a => ?_)
    (S := range (sectionOperator E ρ σ')) Subset.rfl
    (changeCentralUnit E _ _ u hd) v φ ψ
    (fun f a => tendsto_change_section E _ _ hd u f a _ (hφ f a)) hψ
  · have h := hmem (σ' (a * b) - σ' a * σ' b) (by
      rw [map_sub, map_mul, hσ', hσ', hσ', sub_self])
    rw [map_sub ρ, map_mul ρ] at h
    exact h
  · have h := hmem (σ' (a + b) - (σ' a + σ' b)) (by
      rw [map_sub, map_add, hσ', hσ', hσ', sub_self])
    rw [map_sub ρ, map_add ρ] at h
    exact h
  · have h := hmem (σ' (c • a) - c • σ' a) (by
      rw [map_sub, map_smul, hσ', hσ', sub_self])
    rw [map_sub ρ, map_smul ρ] at h
    exact h
  · have h := hmem (σ' (star a) - star (σ' a)) (by
      rw [map_sub, map_star, hσ', hσ', sub_self])
    rw [map_sub ρ, map_star ρ] at h
    exact h
  · have h := hmem (β g (σ' a) - σ' (A.alg.action g a)) (by
      rw [map_sub, hq, hσ', hσ', sub_self])
    rw [map_sub ρ, hρ] at h
    exact h

end Bost.Amenable.HigsonKasparov
