module

public import Bost.CoefficientAssembly.Positions
public import Bost.TopK.Relative

@[expose] public section

noncomputable section
open scoped Classical

namespace Bost.CoefficientAssembly
open Matrix Spec TopK
variable {G : Type*} [Group G] {R : Type*} [NormedRing R] [CompleteSpace R]
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {X : Type*} [TopologicalSpace X] [MulAction G X]

omit [TopologicalSpace X] in
theorem reference_controlled (z : ι ⊕ ι → X) :
    Ctrl z (reference (Ell1 G R) ι).val := by
  have hz : Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) = z := by funext i; cases i <;> rfl
  rw [← hz]
  exact Ctrl.fromBlocks (Ctrl.one _) (Ctrl.zero _)

def ReferenceRel : Setoid (Positioned (G := G) X R (ι ⊕ ι)) where
  r x y := x = y ∨ (forget x = reference (Ell1 G R) ι ∧ forget y = reference (Ell1 G R) ι)
  iseqv := ⟨fun _ => Or.inl rfl,
    fun h => h.elim (fun hEq => Or.inl hEq.symm) (fun hRef => Or.inr hRef.symm),
    fun h1 h2 => by
      rcases h1 with rfl | hx
      · exact h2
      rcases h2 with rfl | hy
      · exact Or.inr hx
      exact Or.inr ⟨hx.1, hy.2⟩⟩

abbrev Projections (G : Type*) [Group G] (X : Type*) [TopologicalSpace X] [MulAction G X]
    (R : Type*) [NormedRing R] [CompleteSpace R] (ι : Type) [Fintype ι] [DecidableEq ι] :=
  Quotient (ReferenceRel (G := G) (X := X) (R := R) (ι := ι))

def basepoint (x : X) : Projections G X R ι :=
  Quotient.mk _ ⟨((fun _ => x), reference _ _), reference_controlled _⟩

theorem mk_eq_basepoint (x : X) (p : Positioned (G := G) X R (ι ⊕ ι))
    (hp : forget p = reference (Ell1 G R) ι) :
    (Quotient.mk _ p : Projections G X R ι) = basepoint x :=
  Quotient.sound (Or.inr ⟨hp, rfl⟩)

theorem basepoint_independent (x y : X) :
    (basepoint x : Projections G X R ι) = basepoint y :=
  mk_eq_basepoint y _ rfl

def unposition : Projections G X R ι → Proj (Ell1 G R) ι :=
  Quotient.lift forget fun _ _ h =>
    h.elim (congrArg forget) (fun hr => hr.1.trans hr.2.symm)

theorem continuous_unposition : Continuous (unposition (G := G) (X := X) (R := R) (ι := ι)) :=
  isQuotientMap_quotient_mk'.continuous_iff.mpr continuous_forget

@[simp] theorem unposition_mk (p : Positioned (G := G) X R (ι ⊕ ι)) :
    unposition (Quotient.mk _ p : Projections G X R ι) = forget p := rfl

@[simp] theorem unposition_basepoint (x : X) :
    unposition (basepoint x : Projections G X R ι) = reference _ _ := rfl

def unpositionAtPoint : Projections G Pt R ι ≃ₜ Proj (Ell1 G R) ι where
  toFun := unposition
  invFun p := Quotient.mk _ (atPoint.symm p)
  left_inv p := by
    induction p using Quotient.inductionOn with
    | _ p => exact congrArg (Quotient.mk _) (atPoint.symm_apply_apply p)
  right_inv := atPoint.apply_symm_apply
  continuous_toFun := continuous_unposition
  continuous_invFun := continuous_quotient_mk'.comp atPoint.symm.continuous

end Bost.CoefficientAssembly
