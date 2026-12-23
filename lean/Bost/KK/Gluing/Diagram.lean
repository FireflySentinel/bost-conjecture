module

public import Bost.KK.Gluing.Positive
public import Bost.KK.Gluing.Detection
public import Bost.KK.Category

@[expose] public noncomputable section
open Filter
open scoped Topology

namespace Bost.KK.Gluing

open Analytic Statement

universe u v w

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  {A B C D L : Obj.{u} 𝕜 G}

structure Diagram (D B C L : Obj.{u} 𝕜 G) where
  l : EquivHom D B
  r : EquivHom D C
  f : EquivHom B L
  g : EquivHom C L
  comm (d : D.alg.carrier) : f.toHom (l.toHom d) = g.toHom (r.toHom d)
  norm_eq (d : D.alg.carrier) : ‖d‖ = max ‖l.toHom d‖ ‖r.toHom d‖
  onto (b : B.alg.carrier) (c : C.alg.carrier) : f.toHom b = g.toHom c →
    ∃ d : D.alg.carrier, l.toHom d = b ∧ r.toHom d = c

namespace Diagram

variable (P : Diagram D B C L)

theorem ext {x y : D.alg.carrier} (h₁ : P.l.toHom x = P.l.toHom y)
    (h₂ : P.r.toHom x = P.r.toHom y) : x = y := by
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  rw [P.norm_eq, map_sub, map_sub, h₁, h₂, sub_self, sub_self, norm_zero, norm_zero, max_self]

def lift (b : B.alg.carrier) (c : C.alg.carrier) (h : P.f.toHom b = P.g.toHom c) : D.alg.carrier :=
  (P.onto b c h).choose

@[simp] theorem left_lift (b c h) : P.l.toHom (P.lift b c h) = b := (P.onto b c h).choose_spec.1

@[simp] theorem right_lift (b c h) : P.r.toHom (P.lift b c h) = c := (P.onto b c h).choose_spec.2

theorem positive (d : D.alg.carrier) (h₁ : RealCStar.IsPos (P.l.toHom d))
    (h₂ : RealCStar.IsPos (P.r.toHom d)) : RealCStar.IsPos d := by
  obtain ⟨s, hs, hs'⟩ := h₁.exists_root B.admissible.2.1
  obtain ⟨t, ht, ht'⟩ := h₂.exists_root C.admissible.2.1
  have he : P.f.toHom s = P.g.toHom t := by
    apply RealCStar.IsPos.eq_of_square L.admissible.2.1 (hs.image _) (ht.image _)
    rw [← map_mul, ← map_mul, hs', ht', P.comm]
  refine ⟨P.lift s t he, P.ext ?_ ?_⟩
  · rw [map_mul, map_star, left_lift, hs.star_eq, hs']
  · rw [map_mul, map_star, right_lift, ht.star_eq, ht']

end Diagram

end Bost.KK.Gluing
