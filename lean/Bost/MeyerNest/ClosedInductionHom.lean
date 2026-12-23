module

public import Bost.KK.Induction

@[expose] public noncomputable section

open CategoryTheory Set Topology
open scoped BoundedContinuousFunction

namespace Bost.MeyerNest.ClosedInduction

open KK Analytic Statement Lafforgue.Dirac

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (K : Subgroup G)

section Coefficients

variable {A B : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
  {α : IsometricAction ℂ K A} {β : IsometricAction ℂ K B}
  [α.PreservesStar] [β.PreservesStar]
  (F : A →⋆ₙₐ[ℂ] B) (hF : ∀ a, ‖F a‖ ≤ ‖a‖)
  (he : ∀ k a, F (α k a) = β k (F a))

def mapSection (x : Induced K α) : Induced K β :=
  ⟨BoundedContinuousFunction.ofNormedAddCommGroup (fun g => F (x.val g))
    ((AddMonoidHomClass.lipschitz_of_bound F 1 (fun a => by rw [one_mul]; exact hF a)).continuous.comp
      x.val.continuous) ‖x‖ (fun g => (hF _).trans (x.norm_apply_le g)),
    fun g k => (congrArg F (x.apply_mul g k)).trans (he _ _),
    x.vanishes.mono (fun g => hF _)⟩

def mapHom : Induced K α →⋆ₙₐ[ℂ] Induced K β where
  toFun := mapSection K F hF he
  map_zero' := Subtype.ext (BoundedContinuousFunction.ext (fun _ => map_zero F))
  map_add' _ _ := Subtype.ext (BoundedContinuousFunction.ext (fun _ => map_add F _ _))
  map_smul' _ _ := Subtype.ext (BoundedContinuousFunction.ext (fun _ => map_smul F _ _))
  map_mul' _ _ := Subtype.ext (BoundedContinuousFunction.ext (fun _ => map_mul F _ _))
  map_star' _ := Subtype.ext (BoundedContinuousFunction.ext (fun _ => map_star F _))

omit [IsTopologicalGroup G] in
@[simp] theorem mapHom_apply (x : Induced K α) (g : G) :
    (mapHom K F hF he x).val g = F (x.val g) := rfl

end Coefficients

variable [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [IsClosed (K : Set G)] {X Y Z : Obj.{max u v} ℂ K}

def indHom (f : EquivHom X Y) : EquivHom (X.ind K) (Y.ind K) :=
  ⟨mapHom K f.toHom f.norm_le f.equivariant,
    fun _ _ => Subtype.ext (BoundedContinuousFunction.ext (fun _ => rfl))⟩

@[simp] theorem indHom_apply (f : EquivHom X Y) (a : (X.ind K).alg.carrier) (g : G) :
    ((indHom K f).toHom a).val g = f.toHom (a.val g) := rfl

theorem indHom_id (X : Obj.{max u v} ℂ K) :
    indHom K (EquivHom.id X) = EquivHom.id (X.ind K) :=
  EquivHom.ext (fun _ => Subtype.ext (BoundedContinuousFunction.ext (fun _ => rfl)))

theorem indHom_comp (f : EquivHom X Y) (g : EquivHom Y Z) :
    indHom K (f.comp g) = (indHom K f).comp (indHom K g) :=
  EquivHom.ext (fun _ => Subtype.ext (BoundedContinuousFunction.ext (fun _ => rfl)))

end Bost.MeyerNest.ClosedInduction
