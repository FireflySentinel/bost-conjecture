import Bost.DL.Orbit
import Bost.DL.Fixed

/-! # Decomposition of marked transporters into orbits -/
open scoped unitInterval Topology
noncomputable section
namespace Bost.DL
variable {𝕜 : Type} [RCLike 𝕜] {G : Type*} [Group G]
    {X : Type*} [TopologicalSpace X] [MulAction G X] {ι : Type} [Fintype ι]


namespace Diagram
variable (D : Diagram G ι)

def connected : Setoid ι where
  r i j := ∃ g, (i,g,j) ∈ D.arrows
  iseqv := by
    refine ⟨fun i => ⟨1,D.id i⟩,?_,?_⟩
    · rintro i j ⟨g,h⟩
      exact ⟨_,D.inv i g j h⟩
    · rintro i j k ⟨g,h⟩ ⟨a,b⟩
      exact ⟨_,D.comp i g j a k h b⟩

abbrev Orbits := Quotient D.connected
def orb (i : ι) : D.Orbits := Quotient.mk _ i
omit [Fintype ι] in
theorem orb_eq (i j : ι) :
    D.orb i = D.orb j ↔ ∃ g, (i,g,j) ∈ D.arrows := Quotient.eq
abbrev Fiber (a : D.Orbits) := {i : ι // D.orb i = a}

def part (a : D.Orbits) : Diagram G (D.Fiber a) where
  arrows := {t | (t.1.1,t.2.1,t.2.2.1) ∈ D.arrows}
  id i := D.id i
  inv i g j h := D.inv i g j h
  comp i g j h k s t := D.comp i g j h k s t

open Classical

omit [Fintype ι] in
theorem transitive (a : D.Orbits) (x y : (D.part a).Space) : ∃ g : G, g • x = y := by
  obtain ⟨i,u,rfl⟩ := (D.part a).generated x
  obtain ⟨j,v,rfl⟩ := (D.part a).generated y
  obtain ⟨g,h⟩ := (D.orb_eq j i).mp (j.2.trans i.2.symm)
  refine ⟨v*g*u⁻¹,?_⟩
  rw [← mul_smul,inv_mul_cancel_right,mul_smul, ← ((D.part a).transport j g i).mpr h]

def root (a : D.Orbits) : D.Fiber a :=
  ⟨Quotient.out a,Quotient.out_eq _⟩

def stabilizer (a : D.Orbits) : Subgroup G :=
  MulAction.stabilizer G ((D.part a).marks (D.root a))

omit [Fintype ι] in
theorem finite_stabilizer (l : Weight (EFin G) D) (a : D.Orbits) : Finite (D.stabilizer a) := by
  apply EFin.finite_of_fixed
  refine ⟨l.1 (D.root a),?_⟩
  intro g hg
  exact (show l.1 (D.root a) = g • l.1 (D.root a) from l.2
    (a := ((D.root a).1,g,(D.root a).1))
    (((D.part a).transport _ _ _).mp (Eq.symm hg))).symm

def splitWeight : Weight X D ≃ (∀ a : D.Orbits, Weight X (D.part a)) where
  toFun w a := ⟨fun i => w.1 i,fun {_} h => w.2 h⟩
  invFun w := ⟨fun i => (w (D.orb i)).1 ⟨i,rfl⟩,by
    rintro ⟨i,g,j⟩ h
    have he := (D.orb_eq i j).mpr ⟨g,h⟩
    have hh := (w (D.orb i)).2 (a := (⟨i,rfl⟩,g,⟨j,he.symm⟩)) h
    change _ = g • (w (D.orb j)).1 ⟨j,rfl⟩
    exact hh.trans (congrArg (g • ·) (by
      have hval : ∀ a (e : D.orb j = a), (w a).1 ⟨j,e⟩ = (w (D.orb j)).1 ⟨j,rfl⟩ := by
        rintro _ rfl; rfl
      exact hval _ he.symm))⟩
  left_inv _ := rfl
  right_inv w := by
    funext a
    apply Subtype.ext
    funext i
    rcases i with ⟨i,rfl⟩
    rfl

end Diagram
end Bost.DL
