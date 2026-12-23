module

public import Bost.Amenable.Asymptotic.EtaAdjoint
public import Bost.Amenable.Asymptotic.EtaEvenClass

@[expose] public section

noncomputable section
open scoped unitInterval

namespace Bost.Asymptotic

open Analytic Statement KK Criterion.Universal

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G]

def classPrecomp {A A' B : Obj.{u} ℂ G} (f : A'.alg.carrier →⋆ₙₐ[ℂ] A.alg.carrier)
    (hf : Continuous f) (he : ∀ g a, f (A'.alg.action g a) = A.alg.action g (f a)) :
    Classes A B → Classes A' B :=
  Quotient.lift (fun c : ModuleCycle A B =>
    Quotient.mk (moduleHomotopySetoid A' B)
      ⟨c.target, c.morphism.precomp f A'.alg.action hf he⟩) fun c d h => by
    induction h with
    | rel x y h =>
      obtain ⟨H⟩ := h
      exact Quotient.sound (Relation.EqvGen.rel _ _ ⟨
        { path := ⟨H.path.target, H.path.morphism.precomp f A'.alg.action hf he⟩
          start := H.start
          finish := H.finish
          start_map := fun t a x => H.start_map t (f a) x
          finish_map := fun t a x => H.finish_map t (f a) x }⟩)
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

theorem classPrecomp_mk {A A' B : Obj.{u} ℂ G} (f : A'.alg.carrier →⋆ₙₐ[ℂ] A.alg.carrier)
    (hf : Continuous f) (he : ∀ g a, f (A'.alg.action g a) = A.alg.action g (f a))
    (E : HilbertObj B) (φ : AsymptoticMorphism A.alg.action E.compacts.alg.action) :
    classPrecomp f hf he (Quotient.mk (moduleHomotopySetoid A B) ⟨E, φ⟩) =
      Quotient.mk (moduleHomotopySetoid A' B) ⟨E, φ.precomp f A'.alg.action hf he⟩ := rfl

variable [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  {B : Obj.{u} ℂ G} (E : HilbertObj B)

local instance classPrecompCoefficient : Fact (IsCStar ℂ B.alg.carrier) := ⟨B.admissible.2.1⟩

theorem evenEta_scalarCycle_star (F : E.module.hilbert.adjointable) (hF : ScalarFredholm E F)
    (E₀ : HilbertObj B)
    (τ : AsymptoticMorphism (Obj.unit (G := G) : Obj.{u} ℂ G).susp.susp.alg.action
      E₀.compacts.alg.action)
    (h : evenEta (Obj.unit (G := G)) B
        (Quotient.mk (evenHomotopySetoid (Obj.unit (G := G)) B) (scalarCycle E F hF)) =
      Quotient.mk (moduleHomotopySetoid (Obj.unit (G := G) : Obj.{u} ℂ G).susp.susp B) ⟨E₀, τ⟩) :
    evenEta (Obj.unit (G := G)) B
        (Quotient.mk (evenHomotopySetoid (Obj.unit (G := G)) B)
          (scalarCycle E (star F) hF.adjoint)) =
      Quotient.mk (moduleHomotopySetoid (Obj.unit (G := G) : Obj.{u} ℂ G).susp.susp B)
        ⟨E₀, τ.precomp (reflectValues (Obj.unit (G := G) : Obj.{u} ℂ G).alg.carrier)
          (Obj.unit (G := G) : Obj.{u} ℂ G).susp.susp.alg.action (continuous_reflectValues _)
          fun _ _ => rfl⟩ := by
  obtain ⟨φ, hφ⟩ := (scalarCycle E F hF).exists_isEta
  have h1 : Quotient.mk (moduleHomotopySetoid (Obj.unit (G := G) : Obj.{u} ℂ G).susp.susp B)
      ⟨E, φ⟩ = Quotient.mk _ ⟨E₀, τ⟩ :=
    (evenEta_mk (scalarCycle E F hF) φ hφ).symm.trans h
  have h2 := congrArg (classPrecomp (A := (Obj.unit (G := G) : Obj.{u} ℂ G).susp.susp)
    (A' := (Obj.unit (G := G) : Obj.{u} ℂ G).susp.susp)
    (reflectValues (Obj.unit (G := G) : Obj.{u} ℂ G).alg.carrier) (continuous_reflectValues _)
    fun _ _ => rfl) h1
  exact (evenEta_mk (scalarCycle E (star F) hF.adjoint) _
    (isEta_scalarCycle_star E F hF φ hφ)).trans h2

end Bost.Asymptotic
