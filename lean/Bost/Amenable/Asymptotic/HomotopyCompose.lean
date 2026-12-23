module

public import Bost.Amenable.Asymptotic.Morphism
public import Bost.Amenable.Asymptotic.CompHom
public import Bost.Amenable.Asymptotic.UniformAsymptotics

@[expose] public section

noncomputable section
open scoped unitInterval

namespace Bost.Asymptotic

variable {G A B C : Type*} [Group G] [TopologicalSpace G] [NonUnitalCStarAlgebra A]
  [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra C]
  {α : Bost.IsometricAction ℂ G A} {β : Bost.IsometricAction ℂ G B}
  {γ : Bost.IsometricAction ℂ G C}

theorem AsymptoticMorphism.eq_of_map_eq {φ ψ : AsymptoticMorphism α β}
    (h : ∀ t a, φ.map t a = ψ.map t a) : φ = ψ := by
  have e : φ.map = ψ.map := funext fun t => funext fun a => h t a
  cases φ
  cases ψ
  subst e
  rfl

def sectionsCompose (ρ : B →⋆ₙₐ[ℂ] C) : C(I, B) →⋆ₙₐ[ℂ] C(I, C) :=
  have hc : Continuous ρ := AddMonoidHomClass.continuous_of_bound ρ 1 fun b =>
    (NonUnitalStarAlgHom.norm_apply_le ρ b).trans_eq (one_mul _).symm
  { toFun := fun f => ⟨fun r => ρ (f r), hc.comp f.continuous⟩
    map_smul' := fun c f => ContinuousMap.ext fun r => map_smul ρ c (f r)
    map_zero' := ContinuousMap.ext fun _ => map_zero ρ
    map_add' := fun f g => ContinuousMap.ext fun r => map_add ρ (f r) (g r)
    map_mul' := fun f g => ContinuousMap.ext fun r => map_mul ρ (f r) (g r)
    map_star' := fun f => ContinuousMap.ext fun r => map_star ρ (f r) }

theorem eqvGen_compHom (ρ : B →⋆ₙₐ[ℂ] C) (hρ : ∀ g b, ρ (β g b) = γ g (ρ b))
    {φ ψ : AsymptoticMorphism α β}
    (h : Relation.EqvGen (fun x y => Nonempty (Homotopy x y)) φ ψ) :
    Relation.EqvGen (fun x y => Nonempty (Homotopy x y)) (φ.compHom ρ hρ) (ψ.compHom ρ hρ) := by
  induction h with
  | rel x y h =>
      obtain ⟨p⟩ := h
      exact .rel _ _ ⟨⟨p.path.compHom (sectionsCompose ρ)
          (fun g f => ContinuousMap.ext fun r => hρ g (f r)),
        fun t a => congrArg ρ (p.start t a), fun t a => congrArg ρ (p.finish t a)⟩⟩
  | refl x => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

end Bost.Asymptotic
