module

public import Bost.Amenable.Asymptotic.Morphism
public import Mathlib.Analysis.CStarAlgebra.Hom
public import Mathlib.Analysis.CStarAlgebra.Classes

@[expose] public section

noncomputable section
open Set Filter Topology

namespace Bost.Asymptotic

variable {G A B C : Type*} [Group G] [TopologicalSpace G] [NonUnitalNormedRing A]
  [NormedSpace ℂ A] [StarRing A] [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra C]
  {α : IsometricAction ℂ G A} {β : IsometricAction ℂ G B} {γ : IsometricAction ℂ G C}

def AsymptoticMorphism.compHom (φ : AsymptoticMorphism α β) (ρ : B →⋆ₙₐ[ℂ] C)
    (hρ : ∀ g b, ρ (β g b) = γ g (ρ b)) : AsymptoticMorphism α γ :=
  have hn (b : B) : ‖ρ b‖ ≤ ‖b‖ := NonUnitalStarAlgHom.norm_apply_le ρ b
  have hc : Continuous ρ := AddMonoidHomClass.continuous_of_bound ρ 1 fun b =>
    (hn b).trans_eq (one_mul _).symm
  have h0 {ι : Type} {l : Filter ι} (e : ι → B) (he : Tendsto e l (𝓝 0)) :
      Tendsto (fun i => ρ (e i)) l (𝓝 0) := by
    have h := (hc.tendsto 0).comp he
    rwa [map_zero] at h
  { map := fun t a => ρ (φ.map t a)
    bounded := fun a => by
      obtain ⟨M, hM⟩ := φ.bounded a
      exact ⟨M, fun t => (hn _).trans (hM t)⟩
    continuous_time := fun a => hc.comp (φ.continuous_time a)
    equicontinuous_orbit := fun z => by
      refine Metric.equicontinuousAt_iff_right.mpr fun ε hε => ?_
      filter_upwards [Metric.equicontinuousAt_iff_right.mp (φ.equicontinuous_orbit z) ε hε]
        with w hw t
      rw [← hρ, ← hρ, dist_eq_norm, ← map_sub]
      refine (hn _).trans_lt ?_
      rw [← dist_eq_norm]
      exact hw t
    asymptotic_mul := fun a b => by
      refine Tendsto.congr (fun t => ?_) (h0 (ι := Set.Ici (1 : ℝ)) _ (φ.asymptotic_mul a b))
      rw [map_sub, map_mul]
    asymptotic_add := fun a b => by
      refine Tendsto.congr (fun t => ?_) (h0 (ι := Set.Ici (1 : ℝ)) _ (φ.asymptotic_add a b))
      rw [map_sub, map_sub]
    asymptotic_smul := fun c a => by
      refine Tendsto.congr (fun t => ?_) (h0 (ι := Set.Ici (1 : ℝ)) _ (φ.asymptotic_smul c a))
      rw [map_sub, map_smul]
    asymptotic_star := fun a => by
      refine Tendsto.congr (fun t => ?_) (h0 (ι := Set.Ici (1 : ℝ)) _ (φ.asymptotic_star a))
      rw [map_sub, map_star]
    asymptotic_equivariant := fun g a => by
      refine Tendsto.congr (fun t => ?_)
        (h0 (ι := Set.Ici (1 : ℝ)) _ (φ.asymptotic_equivariant g a))
      rw [map_sub, hρ] }

@[simp] theorem AsymptoticMorphism.compHom_map (φ : AsymptoticMorphism α β) (ρ : B →⋆ₙₐ[ℂ] C)
    (hρ : ∀ g b, ρ (β g b) = γ g (ρ b)) (t : Set.Ici (1 : ℝ)) (a : A) :
    (φ.compHom ρ hρ).map t a = ρ (φ.map t a) := rfl

end Bost.Asymptotic
