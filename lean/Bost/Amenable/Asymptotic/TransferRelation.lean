module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range

@[expose] public section

noncomputable section
open Filter Topology

namespace Bost.Asymptotic

theorem tendsto_transfer_relation {A D E : Type*} [NonUnitalCStarAlgebra A] [CStarAlgebra D]
    [CStarAlgebra E] (Φ : D →⋆ₐ[ℂ] E) (l : A →⋆ₙₐ[ℂ] D) (π : A →⋆ₙₐ[ℂ] E)
    (h : ∀ a, Φ (l a) = π a) (Q : D) (f : ℂ → ℂ) (hf : Continuous f) {T : Type*} {F : Filter T}
    (c u : T → A) (hu : ∀ t, IsSelfAdjoint (u t))
    (hc : Tendsto (fun t => l (c t) - cfc f (l (u t)) * Q) F (𝓝 0)) :
    Tendsto (fun t => π (c t) - cfc f (π (u t)) * Φ Q) F (𝓝 0) := by
  have hΦc : Continuous Φ := AddMonoidHomClass.continuous_of_bound Φ 1 fun x =>
    (NonUnitalStarAlgHom.norm_apply_le Φ.toNonUnitalStarAlgHom x).trans_eq (one_mul _).symm
  have h1 := (hΦc.tendsto 0).comp hc
  rw [map_zero] at h1
  refine h1.congr fun t => ?_
  have hs : IsSelfAdjoint (l (u t)) := (hu t).map l
  have : IsStarNormal (l (u t)) := hs.isStarNormal
  have : IsStarNormal (Φ (l (u t))) := (hs.map Φ).isStarNormal
  have e : Φ (cfc f (l (u t))) = cfc f (π (u t)) := by
    have e := StarAlgHom.map_cfc (S := ℂ) Φ f (l (u t)) hf.continuousOn hΦc inferInstance
      inferInstance
    rwa [h] at e
  rw [Function.comp_apply, map_sub, map_mul, h, e]

end Bost.Asymptotic
