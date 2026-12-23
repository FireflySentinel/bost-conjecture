module

public import Bost.KK.Coproduct.CreationCompact
public import Bost.KK.Coproduct.CreationRelations
public import Bost.KK.Coproduct.Homotopy
public import Bost.KK.Coproduct.Surjection
public import Mathlib.CategoryTheory.Limits.Shapes.Countable

@[expose] public noncomputable section

open scoped Classical
namespace Bost.KK.Coproduct

open Analytic Statement LocallyCompact CategoryTheory

universe u v


variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  {ι : Type} [Countable ι] {X : ι → Obj.{u} 𝕜 G} {Y : Obj.{u} 𝕜 G}
  [Fact (IsCStar 𝕜 Y.alg.carrier)] (z : (obj X).Cycle Y)


local notation "R" => GAlgebra.carrier (Obj.alg (obj X))

local notation "M" => carriers (pieces z)
local notation "H" => moduleSum M
local notation "P" => pre M (Fact.out : IsCStar 𝕜 Y.alg.carrier)
local notation "N" => EquivariantHilbertModule.hilbert
    (KasparovCycle.E (ContinuousKasparovCycle.toKasparovCycle z))

local notation "W" => equivariant (modules (pieces z))

def restore (kz : ‖z.operator‖ ≤ 1) (he : Essential z) :
    Unit.RotationData (cycle (pieces z) zero_le_one (fun _ => kz)) z where
  creation := creation z
  inner := creation_inner z
  dense := creation_dense z he
  rep := creation_rep z
  grading := creation_grade z
  action := creation_act z
  connection := creation_connection z kz

variable [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

theorem reconstruct_class (hs : star z.operator = z.operator) (kz : ‖z.operator‖ ≤ 1)
    (he : Essential z) :
    cls (cycle (pieces z) zero_le_one (fun _ => kz)) = cls z :=
  (restore z kz he).sameClass (dense_products (obj X))
    (cycle_selfAdjoint (pieces z) zero_le_one (fun _ => kz) (fun _ => hs)) hs

omit [Fact (IsCStar 𝕜 Y.alg.carrier)] in
theorem hom_ext (f g : obj X ⟶ Y)
    (h : ∀ i, ofHom (ιHom X i) ≫ f = ofHom (ιHom X i) ≫ g) : f = g := by
  have : Fact (IsCStar 𝕜 Y.alg.carrier) := ⟨Y.admissible.2.1⟩
  obtain ⟨c,rfl,hc,kc,ec⟩ := essential_rep f
  obtain ⟨d,rfl,hd,kd,ed⟩ := essential_rep g
  rw [← reconstruct_class c hc kc ec, ← reconstruct_class d hd kd ed]
  apply cycle_congr (pieces c) (fun _ => hc) (fun _ => kc) (pieces d) (fun _ => hd) (fun _ => kd)
  intro i
  simpa only [Criterion.Haar.pullback_class] using h i

open CategoryTheory.Limits

def cofan (X : ι → Obj.{u} 𝕜 G) : Cofan X :=
  Cofan.mk (obj X) (fun i => ofHom (ιHom X i))

def isColimit (X : ι → Obj.{u} 𝕜 G) : IsColimit (cofan X) := by
  refine Cofan.IsColimit.mk _ (fun t => (desc_exists t.inj).choose) ?_ ?_
  · intro t i
    exact (desc_exists t.inj).choose_spec i
  · intro t m hm
    apply hom_ext
    intro i
    exact (hm i).trans ((desc_exists t.inj).choose_spec i).symm

instance hasCountable : HasCountableCoproducts (Obj.{u} 𝕜 G) where
  out J _ := {
    has_colimit := fun F => by
      have : HasColimit (Discrete.functor (F.obj ∘ Discrete.mk)) :=
        HasColimit.mk ⟨_,isColimit _⟩
      exact hasColimit_of_iso Discrete.natIsoFunctor
  }

end Bost.KK.Coproduct
