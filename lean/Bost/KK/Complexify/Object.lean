module

public import Bost.KK.Complexify.Homomorphism
public import Bost.KK.Complexify.Evaluation
public import Bost.KK.Existence.ComplexAction
public import Bost.KK.Existence.RealComplexification
public import Bost.KK.Induction
public import Bost.KK.Zero
public import Bost.MeyerNest.WeaklyContractible

@[expose] public noncomputable section

open scoped Classical unitInterval
open Set Topology TopologicalSpace

namespace Bost.KK.Complexify

open Analytic

universe u v w

open CategoryTheory CategoryTheory.Limits Statement MeyerNest
open Existence Existence.RealComplexification Existence.ComplexAction

variable {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

attribute [local instance 1800] GAlgebra.normedSpace GAlgebra.starModule GAlgebra.scalarTower
  GAlgebra.smulCommClass

variable (X : Obj.{u} ℝ G) (Y : Obj.{u} ℂ G)

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem exists_complexification :
    ∃ (Z : Obj.{u} ℂ G) (R : RealForm X.alg.carrier Z.alg.carrier),
      IsCompat (asData R) X.alg.action Z.alg.action := by
  let : Fact (IsCStar ℝ X.alg.carrier) := ⟨X.admissible.2.1⟩
  let : PartialOrder (Existence.Cx X.alg.carrier) := CStarAlgebra.spectralOrder _
  let : StarOrderedRing (Existence.Cx X.alg.carrier) := CStarAlgebra.spectralOrderedRing _
  let R : RealForm X.alg.carrier (Existence.Cx X.alg.carrier) := realForm
  let p : Existence.Cx X.alg.carrier ≃L[ℝ] X.alg.carrier × X.alg.carrier := coordEquiv
  let : SeparableSpace (Existence.Cx X.alg.carrier) :=
    p.symm.surjective.denseRange.separableSpace p.symm.continuous
  let β := complexifyAction R X.alg.action
  let Z : Obj.{u} ℂ G := {
    alg := GAlgebra.ofCStar (Existence.Cx X.alg.carrier) β
    admissible := GAlgebra.ofCStar_admissible _ β
    continuous := ComplexAction.stronglyContinuous R X.alg.action
  }
  exact ⟨Z, R, complexifyAction_ι R X.alg.action⟩

variable {X Y} {R : RealForm X.alg.carrier Y.alg.carrier}
    (hc : IsCompat (asData R) X.alg.action Y.alg.action)

include hc in
theorem isZero (h : IsZero X) : IsZero Y := by
  obtain ⟨x, hx⟩ := exists_isHomomorphismCycle (EquivHom.id X)
  obtain ⟨z, hz⟩ := exists_isHomomorphismCycle (EquivHom.zero X X)
  have he : cls x = cls z := h.eq_of_src _ _
  have h₁ : ofHom (EquivHom.id Y) = cls (X := Y) (Y := Y) (CKCycle.complexify hc hc x) :=
    ofHom_eq_of_isHomomorphismCycle _ _
      (isHomomorphism hc hc (f := (EquivHom.id X).toHom) (g := (EquivHom.id Y).toHom) (fun _ => rfl) hx)
  have h₀ : ofHom (EquivHom.zero Y Y) = cls (X := Y) (Y := Y) (CKCycle.complexify hc hc z) :=
    ofHom_eq_of_isHomomorphismCycle _ _
      (isHomomorphism hc hc (f := (EquivHom.zero X X).toHom) (g := (EquivHom.zero Y Y).toHom) (fun _ => (map_zero R.ι).symm) hz)
  apply (IsZero.iff_id_eq_zero _).mpr
  rw [← ofHom_id, h₁, ← ofHom_zero, h₀]
  exact complexify_eq hc hc he

include hc in
theorem weaklyContractible (h : WeaklyContractible X) : WeaklyContractible Y := by
  intro K hK
  let : LocallyCompactSpace K := hK.isClosed.locallyCompactSpace
  exact isZero (X := (res K).obj X) (Y := (res K).obj Y) (R := R)
    (fun g x => hc g.val x) (h.isZero K hK)

end Bost.KK.Complexify
