import Bost.Coeff.Point
import Bost.Coeff.Rotation
import Bost.Spec.Join

/-! # A based homotopy to constant labels after one stabilization -/
noncomputable section
open scoped Classical
namespace Bost.Coeff
open Ell1
variable {𝕜 : Type} [RCLike 𝕜] {G : Type*} [Group G]
  {T : Type*} [MulAction G T] {o : T}
open Spec Matrix Strict
open scoped unitInterval
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

namespace Transport
variable (s : Transport G o) [TopologicalSpace T]

def reference (o : T) (ι : Type) [Fintype ι] [DecidableEq ι] :
    Idems 𝕜 G T ι := ⟨(fun _ => o,base ι _),base_mul,ctrl_base _⟩

omit [TopologicalSpace T] in
theorem up_origin (l : Slots ι → T) :
    (s.upY l (origin 𝕜 (Stab G o) Pt ι)).val.2 = base ι _ := s.upM_base l

omit [TopologicalSpace T] in
theorem section_origin :
    s.sectionAt (origin 𝕜 (Stab G o) Pt ι) = reduce (reference o ι) :=
  congrArg reduce (Subtype.ext (Prod.ext rfl (s.up_origin _)))

omit [TopologicalSpace T] in
theorem project_base :
    s.project (reduce (reference o ι : Idems 𝕜 G T ι)) = origin _ _ _ _ :=
  Subtype.ext (Prod.ext (Subsingleton.elim _ _) (s.downM_base _))

def newLabels (l : Slots ι → T) (i : Slots (ι ⊕ ι)) :=
  Sum.elim l (fun _ => o) (shuffle ι i)

def hom (t : I) (y : Idems 𝕜 G T ι) : Idems 𝕜 G T (ι ⊕ ι) :=
  s.upY (newLabels (o:=o) y.val.1) (Spec.move (s.downY y) t)

omit [TopologicalSpace T] in
theorem hom_respects (t : I) {y z : Idems 𝕜 G T ι} (h : Equal y z) :
    Equal (s.hom t y) (s.hom t z) := by
  unfold hom
  rw [← s.down_respects h]
  apply s.up_respects
  intro i hi
  have he := h.2 (src i) (s.down_used y _ (used_move _ t i hi))
  unfold newLabels
  unfold src at he
  cases hh : shuffle ι i with
  | inl j => rw [hh] at he; exact he
  | inr j => rfl

def slide (t : I) : Reduced 𝕜 G T ι → Reduced 𝕜 G T (ι ⊕ ι) :=
  Quotient.map (s.hom t) (fun _ _ h => s.hom_respects t h)

omit [TopologicalSpace T] in
theorem hom_zero (y : Idems 𝕜 G T ι) : s.hom 0 y = block y (reference o ι) := by
  apply Subtype.ext
  refine Prod.ext rfl (Matrix.ext fun i j => ?_)
  change s.up (newLabels (o:=o) y.val.1 i) (newLabels (o:=o) y.val.1 j)
      (rot (s.downY y).val.2 (base ι _) 0 (shuffle ι i) (shuffle ι j)) =
    fromBlocks y.val.2 0 0 (base ι _) (shuffle ι i) (shuffle ι j)
  rw [rot_zero]
  unfold newLabels
  cases shuffle ι i with
  | inl a =>
    cases shuffle ι j with
    | inl b => exact s.up_down (x:=y.val.1 a) (y:=y.val.1 b) (a:=y.val.2 a b) (y.property.2 a b)
    | inr b => exact s.up_zero _ _
  | inr a =>
    cases shuffle ι j with
    | inl b => exact s.up_zero _ _
    | inr b => exact s.up_base (fun _ => o) a b

omit [TopologicalSpace T] in
theorem hom_one (y : Idems 𝕜 G T ι) :
    Equal (s.hom 1 y) (block (reference o ι) (s.upY (fun _ => o) (s.downY y))) := by
  let p := Spec.move (s.downY y) 1
  have h : s.upY (fun _ => o) p = block (reference o ι) (s.upY (fun _ => o) (s.downY y)) := by
    apply Subtype.ext
    apply Prod.ext
    · funext i
      change o = Sum.elim (fun _ => o) (fun _ => o) (shuffle ι i)
      cases shuffle ι i <;> rfl
    apply Matrix.ext; intro i j
    change s.up o o (rot (s.downY y).val.2 (base ι _) 1 (shuffle ι i) (shuffle ι j)) =
      fromBlocks (base ι _) 0 0 (s.upM (fun _ => o) (s.downY y).val.2) (shuffle ι i) (shuffle ι j)
    rw [rot_one]
    cases shuffle ι i with
    | inl a =>
      cases shuffle ι j with
      | inl b => exact s.up_base (fun _ => o) a b
      | inr b => exact s.up_zero _ _
    | inr a =>
      cases shuffle ι j with
      | inl b => exact s.up_zero _ _
      | inr b => rfl
  rw [← h]
  apply s.up_respects
  intro i hi
  unfold newLabels
  cases e : shuffle ι i with
  | inr a => rfl
  | inl a =>
    exfalso
    obtain ⟨j,hj⟩ := hi
    have hf (i j : Slots (ι ⊕ ι)) :
        base (ι ⊕ ι) (Ell1 (Stab G o) 𝕜) i j =
          fromBlocks (base ι _) 0 0 (base ι _) (shuffle ι i) (shuffle ι j) :=
      congrArg (fun y => y.val.2 i j) (block_base (𝕜:=𝕜) (G:=Stab G o) (X:=Pt) (ι:=ι) (κ:=ι)).symm
    change rot (s.downY y).val.2 (base ι _) 1 (shuffle ι i) (shuffle ι j) ≠ _ ∨
      rot (s.downY y).val.2 (base ι _) 1 (shuffle ι j) (shuffle ι i) ≠ _ at hj
    rw [rot_one,hf,hf,e] at hj
    cases e' : shuffle ι j <;> simp [e'] at hj

end Transport
end Bost.Coeff
