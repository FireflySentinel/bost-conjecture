module

public import Bost.CoefficientAssembly.CrossedOrbit

@[expose] public section

noncomputable section
open scoped Classical
open Bost.Spec Bost.TopK
open Bost.Strict (Orbit Weight Arrow pull)

namespace Bost.CoefficientAssembly

universe u
variable {𝕜 : Type} [RCLike 𝕜] {G X : Type u} {A : Type*} [Group G]
    [NormedRing A] [NormedAlgebra 𝕜 A] [CompleteSpace A] {α : IsometricAction 𝕜 G A}
    [TopologicalSpace X] [MulAction G X] {ι : Type} [Fintype ι] [DecidableEq ι]

private def orbitOf (x : X) : Orbit G where
  T := MulAction.orbit G x
  inhabited := ⟨⟨x, 1, one_smul G x⟩⟩
  trans := by
    rintro ⟨y, g, rfl⟩ ⟨z, h, rfl⟩
    exact ⟨g * h⁻¹, Subtype.ext (by change g • x = (g * h⁻¹) • (h • x); rw [mul_smul, inv_smul_smul])⟩

private def orbitIncl (x : X) : Weight (orbitOf (G := G) x) X := ⟨Subtype.val, fun _ _ => rfl⟩

private def weightToOrbit {T : Orbit G} (w : Weight T X) (t : T.T) {x : X}
    (hx : w.val t = x) : Arrow T (orbitOf x) :=
  ⟨fun s => ⟨w.val s, by
    obtain ⟨g, hg⟩ := T.trans s t
    exact ⟨g, (congrArg (g • ·) hx.symm).trans ((w.property g t).symm.trans (congrArg w.val hg.symm))⟩⟩,
    fun g s => Subtype.ext (w.property g s)⟩

theorem crossedOrbitEval_injective :
    Function.Injective (crossedOrbitEval (α := α) (X := X) (ι := ι)) := by
  intro a b e
  induction a using Quot.inductionOn with
  | _ a =>
    induction b using Quot.inductionOn with
    | _ b =>
      have hr : crossedReferenceRel.r
          (crossedPush a.2.1.val a.2.1.property a.2.2)
          (crossedPush b.2.1.val b.2.1.property b.2.2) := Quotient.exact e
      rcases hr with h | ⟨ha, hb⟩
      · rcases isEmpty_or_nonempty (ι ⊕ ι) with hi | hi
        · letI := hi
          exact Quot.sound (CrossedOrbitRel.pt a b
            (Subtype.ext (Matrix.ext fun i _ => isEmptyElim i))
            (Subtype.ext (Matrix.ext fun i _ => isEmptyElim i)))
        · let i := Classical.choice hi
          let x := a.2.1.val (a.2.2.val.1 i)
          have hb : b.2.1.val (b.2.2.val.1 i) = x :=
            (congrArg (fun (p : CrossedPositioned α X (ι ⊕ ι)) => p.val.1 i) h).symm
          let fa := weightToOrbit a.2.1 (a.2.2.val.1 i) (x := x) rfl
          let fb := weightToOrbit b.2.1 (b.2.2.val.1 i) hb
          have he : crossedPush fa.val fa.property a.2.2 = crossedPush fb.val fb.property b.2.2 := by
            apply Subtype.ext
            exact Prod.ext (funext fun j => Subtype.ext
              (congrArg (fun (p : CrossedPositioned α X (ι ⊕ ι)) => p.val.1 j) h))
              (congrArg (fun (p : CrossedPositioned α X (ι ⊕ ι)) => p.val.2) h)
          exact (crossedOrbitRep_bal fa (orbitIncl x) a.2.2).trans
            ((congrArg (crossedOrbitRep (orbitIncl x)) he).trans
              (crossedOrbitRep_bal fb (orbitIncl x) b.2.2).symm)
      · exact Quot.sound (CrossedOrbitRel.pt a b ha hb)

theorem crossedOrbitEval_mem_range_iff (x : X) (p : CrossedPositioned α X (ι ⊕ ι)) :
    (Quotient.mk _ p : CrossedProjections α X ι) ∈ Set.range crossedOrbitEval ↔
      p.val.2 = reference _ _ ∨ ∃ y : X, ∀ i, p.val.1 i ∈ MulAction.orbit G y := by
  constructor
  · rintro ⟨z, hz⟩
    induction z using Quot.inductionOn with
    | _ z =>
      have hr : crossedReferenceRel.r (crossedPush z.2.1.val z.2.1.property z.2.2) p :=
        Quotient.exact hz
      rcases hr with he | ⟨_, hp⟩
      · let t := Classical.arbitrary z.1.T
        right
        refine ⟨z.2.1.val t, fun i => ?_⟩
        obtain ⟨g, hg⟩ := z.1.trans (z.2.2.val.1 i) t
        exact ⟨g, ((z.2.1.property g t).symm.trans (congrArg z.2.1.val hg.symm)).trans
          (congrArg (fun (r : CrossedPositioned α X (ι ⊕ ι)) => r.val.1 i) he)⟩
      · exact Or.inl hp
  · rintro (hp | ⟨y, hy⟩)
    · let t : (orbitOf x).T := ⟨x, 1, one_smul G x⟩
      refine ⟨crossedOrbitCell (orbitIncl x) (crossedBasepoint t), ?_⟩
      rw [crossedOrbitEval_cell, crossedPushProjection_base]
      exact (crossedMk_eq_basepoint x p hp).symm
    · let q : CrossedPositioned α (orbitOf y).T (ι ⊕ ι) :=
        ⟨(fun i => ⟨p.val.1 i, hy i⟩, p.val.2), (mem_crossedEndomorphisms _ _).mpr fun i j g hn =>
          Subtype.ext ((mem_crossedEndomorphisms _ _).mp p.property i j g hn)⟩
      exact ⟨crossedOrbitRep (orbitIncl y) q, rfl⟩

end Bost.CoefficientAssembly
