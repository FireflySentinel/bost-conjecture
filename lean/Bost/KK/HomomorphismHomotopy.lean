module

public import Bost.KK.Category

@[expose] public section

noncomputable section
open CategoryTheory TopologicalSpace
open scoped unitInterval

namespace Bost.KK

open Analytic Statement

universe u v

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]

namespace Obj

abbrev pathAlg (X : Obj.{u} 𝕜 G) : GAlgebra.{u} 𝕜 G where
  carrier := C(I, X.alg.carrier)
  action := sectionAction (J := I) X.alg.action

instance pathAction_stronglyContinuous (X : Obj.{u} 𝕜 G) :
    (sectionAction (J := I) X.alg.action).StronglyContinuous := by
  constructor
  intro b
  let f : C(G × I, X.alg.carrier) := ⟨fun z => X.alg.action z.1 (b z.2),
    X.alg.action.continuous_uncurry.comp (continuous_fst.prodMk (b.continuous.comp continuous_snd))⟩
  exact f.curry.continuous

theorem pathAlg_admissible (X : Obj.{u} 𝕜 G) : (pathAlg X).Admissible := by
  have : SecondCountableTopology X.alg.carrier :=
    UniformSpace.secondCountable_of_separable X.alg.carrier
  exact ⟨inferInstanceAs (sectionAction (J := I) X.alg.action).PreservesStar,
    RealCStar.isCStar_continuousMap I X.admissible.2.1,
    inferInstanceAs (SeparableSpace C(I, X.alg.carrier))⟩

abbrev path (X : Obj.{u} 𝕜 G) : Obj.{u} 𝕜 G where
  alg := pathAlg X
  admissible := pathAlg_admissible X
  continuous := pathAction_stronglyContinuous X

def ev (X : Obj.{u} 𝕜 G) (t : I) : EquivHom X.path X where
  toHom :=
    { toFun := fun f => f t
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      map_mul' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      map_star' := fun _ => rfl }
  equivariant _ _ := rfl

@[simp] theorem ev_apply (X : Obj.{u} 𝕜 G) (t : I) (f : X.path.alg.carrier) :
    (X.ev t).toHom f = f t := rfl

end Obj

def selfCycle {X Y : Obj.{u} 𝕜 G} (f : EquivHom X Y) : X.Cycle Y :=
  continuousSelfHomomorphismCycle Y.alg.action f.toHom f.norm_le f.equivariant
    (RealCStar.mem_closure_span_mul_star_rclike Y.admissible.2.1)

theorem selfCycle_isHomomorphismCycle {X Y : Obj.{u} 𝕜 G} (f : EquivHom X Y) :
    KasparovCycle.IsHomomorphismCycle f.toHom (selfCycle f).toKasparovCycle :=
  selfHomomorphismCycle_isHomomorphismCycle Y.alg.action f.toHom f.norm_le f.equivariant
    (RealCStar.mem_closure_span_mul_star_rclike Y.admissible.2.1)

def homotopyFiber {X Y : Obj.{u} 𝕜 G} (H : EquivHom X Y.path) (t : I) :
    KasparovFiberEvaluation (selfCycle H).toKasparovCycle t
      (selfCycle (H.comp (Y.ev t))).toKasparovCycle where
  map := ContinuousMap.evalCLM 𝕜 (M := (selfCycle (H.comp (Y.ev t))).E.hilbert.V) t
  dense := fun x => subset_closure ⟨ContinuousMap.const I x, rfl⟩
  right _ _ := rfl
  inner _ _ := rfl
  action _ _ := rfl
  grading _ := rfl
  representation _ _ := rfl
  operator _ := rfl

def homomorphismHomotopy {X Y : Obj.{u} 𝕜 G} (H : EquivHom X Y.path) :
    ContinuousKasparovHomotopy (selfCycle (H.comp (Y.ev 0))) (selfCycle (H.comp (Y.ev 1))) :=
  ⟨selfCycle H, homotopyFiber H 0, homotopyFiber H 1⟩

variable [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

theorem ofHom_eq_cls_selfCycle {X Y : Obj.{u} 𝕜 G} (f : EquivHom X Y) :
    ofHom f = cls (selfCycle f) :=
  ofHom_eq_of_isHomomorphismCycle f (selfCycle f) (selfCycle_isHomomorphismCycle f)

theorem ofHom_eq_of_homotopy {X Y : Obj.{u} 𝕜 G} (H : EquivHom X Y.path) :
    ofHom (H.comp (Y.ev 0)) = ofHom (H.comp (Y.ev 1)) := by
  rw [ofHom_eq_cls_selfCycle, ofHom_eq_cls_selfCycle]
  exact Quotient.sound (Relation.EqvGen.rel _ _ ⟨homomorphismHomotopy H⟩)

theorem ofHom_eq_of_homotopic {X Y : Obj.{u} 𝕜 G} {φ ψ : EquivHom X Y} (H : EquivHom X Y.path)
    (h₀ : ∀ a, H.toHom a 0 = φ.toHom a) (h₁ : ∀ a, H.toHom a 1 = ψ.toHom a) :
    ofHom φ = ofHom ψ := by
  have e₀ : H.comp (Y.ev 0) = φ := EquivHom.ext h₀
  have e₁ : H.comp (Y.ev 1) = ψ := EquivHom.ext h₁
  rw [← e₀, ← e₁]
  exact ofHom_eq_of_homotopy H

end Bost.KK
