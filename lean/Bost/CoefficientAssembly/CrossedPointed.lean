module

public import Bost.CoefficientAssembly.CrossedProduct

@[expose] public section

noncomputable section
open scoped Classical

namespace Bost.CoefficientAssembly
open Spec TopK
variable {𝕜 : Type} [RCLike 𝕜] {G A : Type*} [Group G]
variable [NormedRing A] [NormedAlgebra 𝕜 A] [CompleteSpace A]
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {X : Type*} [TopologicalSpace X] [MulAction G X] {α : IsometricAction 𝕜 G A}

def crossedReferenceRel : Setoid (CrossedPositioned α X (ι ⊕ ι)) where
  r p q := p = q ∨
    (p.val.2 = reference (CrossedProduct α) ι ∧ q.val.2 = reference (CrossedProduct α) ι)
  iseqv := ⟨fun _ => Or.inl rfl,
    fun h => h.elim (fun he => Or.inl he.symm) (fun hr => Or.inr hr.symm),
    fun h1 h2 => by
      rcases h1 with rfl | hp
      · exact h2
      rcases h2 with rfl | hq
      · exact Or.inr hp
      exact Or.inr ⟨hp.1, hq.2⟩⟩

abbrev CrossedProjections (α : IsometricAction 𝕜 G A) (X : Type*) [TopologicalSpace X]
    [MulAction G X] (ι : Type) [Fintype ι] [DecidableEq ι] :=
  Quotient (crossedReferenceRel (α := α) (X := X) (ι := ι))

def crossedBasepoint (x : X) : CrossedProjections α X ι :=
  Quotient.mk _ ⟨((fun _ => x), reference _ _), by
    change Ctrl (fun _ : ι ⊕ ι => x)
      (embedMatrix (CrossedProduct.diagonal (α := α)) (reference (CrossedProduct α) ι).val)
    have h := TopK.onBase (ι := ι) (continuousDiagonal α)
    rw [show embedMatrix (CrossedProduct.diagonal (α := α)) (reference (CrossedProduct α) ι).val =
      (reference (Ell1 G (CrossedProduct α)) ι).val from h]
    exact reference_controlled _⟩

theorem crossedMk_eq_basepoint (x : X) (p : CrossedPositioned α X (ι ⊕ ι))
    (h : p.val.2 = reference (CrossedProduct α) ι) :
    (Quotient.mk _ p : CrossedProjections α X ι) = crossedBasepoint x :=
  Quotient.sound (Or.inr ⟨h, rfl⟩)

def crossedUnposition : CrossedProjections α X ι → Proj (CrossedProduct α) ι :=
  Quotient.lift (fun p : CrossedPositioned α X (ι ⊕ ι) => p.val.2) fun _ _ h => by
    rcases h with rfl | hr
    · rfl
    exact hr.1.trans hr.2.symm

theorem continuous_crossedUnposition :
    Continuous (crossedUnposition (α := α) (X := X) (ι := ι)) :=
  isQuotientMap_quotient_mk'.continuous_iff.mpr (continuous_snd.comp continuous_subtype_val)

@[simp] theorem crossedUnposition_basepoint (x : X) :
    crossedUnposition (crossedBasepoint x : CrossedProjections α X ι) = reference _ _ :=
  rfl

variable [BottData 𝕜]

def crossedBott (v : Euclid (B 𝕜)) (p : CrossedProjections α X ι) :
    CrossedProjections α X (Next 𝕜 ι ⊕ Next 𝕜 ι) :=
  Quotient.liftOn p (fun r => Quotient.mk _ (crossedBottPositioned v r)) fun p q h => by
    rcases h with rfl | ⟨hp, hq⟩
    · rfl
    exact Quotient.sound (Or.inr
      ⟨by change TopK.structureMap v p.val.2 = _; rw [hp, TopK.structure_base],
       by change TopK.structureMap v q.val.2 = _; rw [hq, TopK.structure_base]⟩)

theorem continuous_crossedBott :
    Continuous fun w : Euclid (B 𝕜) × CrossedProjections α X ι => crossedBott w.1 w.2 := by
  apply isQuotientMap_quotient_mk'.continuous_lift_prod_right
  exact continuous_quotient_mk'.comp continuous_crossedBottPositioned

theorem crossedBott_base (x : X) (v : Euclid (B 𝕜)) :
    crossedBott v (crossedBasepoint x : CrossedProjections α X ι) = crossedBasepoint x :=
  crossedMk_eq_basepoint x _ (TopK.structure_base v)

theorem crossedBott_outer (x : X) {v : Euclid (B 𝕜)} (hv : 1 ≤ ‖v‖)
    (p : CrossedProjections α X ι) : crossedBott v p = crossedBasepoint x := by
  induction p using Quotient.inductionOn with
  | _ p => exact crossedMk_eq_basepoint x _ (TopK.structure_outer hv _)

@[simp] theorem crossedUnposition_bott (v : Euclid (B 𝕜)) (p : CrossedProjections α X ι) :
    crossedUnposition (crossedBott v p) = TopK.structureMap v (crossedUnposition p) := by
  induction p using Quotient.inductionOn with
  | _ p => rfl

end Bost.CoefficientAssembly
