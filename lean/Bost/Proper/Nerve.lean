import Bost.Proper.Quotient

/-! # The geometric realization of the nerve of nonempty finite subsets -/
noncomputable section
open scoped Classical
namespace Bost.Proper
variable {G : Type*}

open Topology

namespace Flag

/-- Barycentric coordinates, extended by zero. -/
def coordinates (u : Pieces G) (F : Finset G) :=
  if h : F ∈ u.1.sets then u.2.val ⟨F,h⟩ else 0

/-- A face is glued by extending its ordinary simplex coordinates by zero. -/
def Nerve (G : Type*) := Quotient (Setoid.ker (coordinates (G:=G)))

instance : TopologicalSpace (Nerve G) := by unfold Nerve; infer_instance

/-- The projection of the disjoint union of the simplices to the nerve. -/
def glue : Pieces G → Nerve G := Quotient.mk _

theorem cont_glue : Continuous (glue (G:=G)) := continuous_quotient_mk'

theorem coords_weight (u : Pieces G) (F : Finset G) :
    coordinates u F = F.card * u.1.coef u.2 F := by
  by_cases hF : F ∈ u.1.sets
  · rw [coordinates,dite_eq_left hF]
    exact (u.1.coef_eq u.2 ⟨F,hF⟩).symm
  rw [coordinates,dite_eq_right hF,coef,dite_eq_right hF,mul_zero]

theorem weight_coords (u : Pieces G) (F : Finset G) :
    u.1.coef u.2 F = coordinates u F / F.card := by
  unfold coordinates coef
  split <;> simp

variable [Group G]

theorem gluing (u v : Pieces G) :
    coordinates u = coordinates v ↔ barycenter u = barycenter v := by
  rw [barycenter,barycenter,point_eq_iff]
  constructor
  · intro h F
    rw [weight_coords u,weight_coords v,h]
  · intro h
    exact funext fun F => by rw [coords_weight,coords_weight,h]

def flatten : Nerve G → Simplex G :=
  Quotient.lift barycenter fun u v h => (gluing u v).mp h

theorem flatten_bijective : Function.Bijective (flatten (G:=G)) := by
  refine ⟨?_,fun x => ?_⟩
  · intro x y
    induction x using Quotient.inductionOn with
    | _ u =>
      induction y using Quotient.inductionOn with
      | _ v => exact fun h => Quotient.sound ((gluing u v).mpr h)
  · obtain ⟨u,hu⟩ := surj x
    exact ⟨glue u,hu⟩

def realization : Nerve G ≃ₜ Simplex G where
  toEquiv := Equiv.ofBijective flatten flatten_bijective
  continuous_toFun := continuous_quot_lift _ cont_barycenter
  continuous_invFun := by
    let e := Equiv.ofBijective (flatten (G:=G)) flatten_bijective
    change Continuous e.symm
    rw [quotient.continuous_iff]
    exact cont_glue.congr fun x => (e.symm_apply_apply (glue x)).symm

theorem realization_glue (x : Pieces G) : realization (glue x) = barycenter x := rfl

theorem closed_cell (S : Flag G) : IsClosedEmbedding S.point :=
  S.cont_point.isClosedEmbedding S.point_injective

end Flag
end Bost.Proper
