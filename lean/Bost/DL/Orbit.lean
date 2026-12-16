import Bost.DL.Coend
open scoped unitInterval Topology
noncomputable section
namespace Bost.DL
variable {𝕜 : Type} [RCLike 𝕜] {G : Type*} [Group G]
    {X : Type*} [TopologicalSpace X] [MulAction G X] {ι : Type} [Fintype ι]

namespace Diagram

variable (D : Diagram G ι)

def orbitRel : Setoid (G × ι) where
  r a b := (a.2, a.1⁻¹*b.1, b.2) ∈ D.arrows
  iseqv := by
    constructor
    · intro a; simpa using D.id a.2
    · intro a b h
      simpa using D.inv a.2 (a.1⁻¹*b.1) b.2 h
    · intro a b c h h'
      simpa [mul_assoc] using D.comp a.2 (a.1⁻¹*b.1) b.2 (b.1⁻¹*c.1) c.2 h h'

def Space := Quotient D.orbitRel

def elt (g : G) (i : ι) : D.Space := Quotient.mk _ (g,i)

instance : MulAction G D.Space where
  smul g := Quotient.map (sa := D.orbitRel) (sb := D.orbitRel)
    (fun x => (g*x.1,x.2)) (by
      intro x y h
      change (x.2,(g*x.1)⁻¹ * (g*y.1),y.2) ∈ D.arrows
      simp only [mul_inv_rev, mul_assoc, inv_mul_cancel_left]
      exact h)
  one_smul x := by
    induction x using Quotient.inductionOn with
    | _ y =>
      change D.elt (1*y.1) y.2 = D.elt y.1 y.2
      rw [one_mul]
  mul_smul g h x := by
    induction x using Quotient.inductionOn with
    | _ y =>
      change D.elt (g*h*y.1) y.2 = D.elt (g*(h*y.1)) y.2
      rw [mul_assoc]

def marks (i : ι) := D.elt 1 i
omit [Fintype ι] in
theorem smul_marks (g : G) (i : ι) : g • D.marks i = D.elt g i := by
  change D.elt (g*1) i = _
  rw [mul_one]

omit [Fintype ι] in
theorem generated (x : D.Space) : ∃ i, ∃ g : G, x = g • D.marks i := by
  induction x using Quotient.inductionOn with
  | _ y => exact ⟨y.2,y.1,(D.smul_marks _ _).symm⟩

omit [Fintype ι] in
theorem transport (i : ι) (g : G) (j : ι) :
    D.marks i = g • D.marks j ↔ (i,g,j) ∈ D.arrows := by
  rw [smul_marks]
  change Quotient.mk D.orbitRel (1,i) = Quotient.mk D.orbitRel (g,j) ↔ _
  rw [Quotient.eq]
  change (i,(1 : G)⁻¹ * g,j) ∈ D.arrows ↔ _
  simp

omit [Fintype ι] in
theorem diagram_marks : diagram G D.marks = D := by
  apply Diagram.ext
  ext ⟨i,g,j⟩
  exact transport D i g j

def extend (l : Weight X D) : D.Space → X :=
  Quotient.lift (s := D.orbitRel) (fun x => x.1 • l.1 x.2) fun a b h => by
    have he : l.1 a.2 = (a.1⁻¹*b.1) • l.1 b.2 := l.2 h
    rw [he, ← mul_smul, mul_inv_cancel_left]

omit [TopologicalSpace X] [Fintype ι] in
theorem equivariant (l : Weight X D) (g : G) (x : D.Space) :
    D.extend l (g • x) = g • D.extend l x := by
  induction x using Quotient.inductionOn with
  | _ y => exact mul_smul g y.1 (l.1 y.2)

omit [TopologicalSpace X] [Fintype ι] in
theorem extend_marks (l : Weight X D) (i : ι) : D.extend l (D.marks i) = l.1 i :=
  one_smul G _

/-- Fixed points on a marked union of orbits are exactly the indicated weights. -/
def weightEquiv : Weight X D ≃ {f : D.Space → X // ∀ g : G, ∀ x, f (g • x) = g • f x} where
  toFun l := ⟨D.extend l, D.equivariant l⟩
  invFun f := ⟨f.1 ∘ D.marks, by
    rintro ⟨i,g,j⟩ h
    change f.1 (D.marks i) = g • f.1 (D.marks j)
    rw [(D.transport i g j).mpr h, f.2]⟩
  left_inv l := Subtype.ext (funext (D.extend_marks l))
  right_inv f := by
    apply Subtype.ext
    funext x
    obtain ⟨i,g,rfl⟩ := D.generated x
    simp only [D.equivariant, D.extend_marks, Function.comp_apply, f.2]

end Diagram
end Bost.DL

