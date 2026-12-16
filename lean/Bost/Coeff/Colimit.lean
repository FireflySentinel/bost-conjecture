import Bost.Coeff.Loops
import Bost.Spec.Canonical

/-! # Stabilizer algebras compute the periodic orbit coefficients -/
noncomputable section
open scoped Classical
namespace Bost.Coeff
open Ell1
variable {𝕜 : Type} [RCLike 𝕜] {G : Type*} [Group G]
  {T : Type*} [MulAction G T] {o : T}
open Spec Matrix Strict
open scoped unitInterval
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]


open ContinuousMap 
open scoped Topology.Homotopy
variable [TopologicalSpace T] [BottData 𝕜] {N : Type} [Fintype N] {j : ℤ}

structure Cone (𝕜 : Type) [RCLike 𝕜] [BottData 𝕜] (G : Type*) [Group G]
    {T : Type*} [TopologicalSpace T] [MulAction G T] (o : T) (j : ℤ) (A : Type*) [AddCommGroup A] where
  value : ∀ (a : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι], RPi 𝕜 G o ι (axis 𝕜 j (a+1)) → A
  mul : ∀ (a : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι] (p q : RPi 𝕜 G o ι (axis 𝕜 j (a+1))),
    value a (p*q) = value a p + value a q
  padR : ∀ (a : ℕ) {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (p : RLoop 𝕜 G o ι (axis 𝕜 j (a+1))), value a (cls (right κ p)) = value a (cls p)
  padL : ∀ (a : ℕ) {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (p : RLoop 𝕜 G o ι (axis 𝕜 j (a+1))), value a (cls (left κ p)) = value a (cls p)
  bott : ∀ (a : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι] (p : RLoop 𝕜 G o ι (axis 𝕜 j (a+1))),
    value (a+1) (cls (susp p)) = value a (cls p)

namespace Transport
variable [DiscreteTopology T] (s : Transport G o) {A : Type*} [AddCommGroup A]

def coefficients (𝕜 : Type) [RCLike 𝕜] [BottData 𝕜] (j : ℤ) :
    Cone 𝕜 G o j (StablePi 𝕜 (Stab G o) Pt j) where
  value := fun a {_} [_] [_] p => ((canonical j).atLevel a).value (s.projectPi p)
  mul := by
    intro a ι _ _ p q
    have h : s.projectPi (p*q) = s.projectPi p * s.projectPi q :=
      onPi_mul _ _ _ _ _
    rw [h]
    exact ((canonical j).atLevel a).mul _ _
  padR := by
    intro a ι κ _ _ _ _ p
    rw [s.projectPi_cls,s.projectPi_cls,s.shrink_right]
    exact ((canonical j).atLevel a).right _
  padL := by
    intro a ι κ _ _ _ _ p
    rw [s.projectPi_cls,s.projectPi_cls,s.shrink_left]
    exact ((canonical j).atLevel a).left _
  bott := by
    intro a ι _ _ p
    change ((canonical j).atLevel (a+1)).value (mark (s.shrink (susp p))) =
      ((canonical j).atLevel a).value (mark (s.shrink p))
    exact (congrArg (fun z => ((canonical j).atLevel (a+1)).value (mark z))
      (s.shrink_susp p)).trans ((canonical j).susp a _)

def pullCone (c : Cone 𝕜 G o j A) : SpectrumCocone 𝕜 (Stab G o) Pt j A where
  atLevel a := {
    value := fun p => c.value a (s.sectionPi p)
    mul := by
      intro ι _ _ p q
      have h : s.sectionPi (p*q) = s.sectionPi p * s.sectionPi q :=
        onPi_mul _ _ _ _ _
      rw [h,c.mul]
    right := by
      intro ι κ _ _ _ _ p
      rw [s.sectionPi_mark,s.sectionPi_mark,s.spread_right,c.padR]
    left := by
      intro ι κ _ _ _ _ p
      rw [s.sectionPi_mark,s.sectionPi_mark,s.spread_left,c.padL] }
  susp := by
    intro a ι _ _ p
    change c.value (a+1) (s.sectionPi (mark (suspend p))) = c.value a (s.sectionPi (mark p))
    change c.value (a+1) (cls (s.spread (suspend p))) = c.value a (cls (s.spread p))
    exact (congrArg (fun z => c.value (a+1) (cls z)) (s.spread_susp p)).trans (c.bott a _)

theorem section_stable (c : Cone 𝕜 G o j A) (a : ℕ) (p : RPi 𝕜 G o ι (axis 𝕜 j (a+1))) :
    c.value a (s.sectionPi (s.projectPi p)) = c.value a p := by
  induction p using Quotient.inductionOn with
  | _ p =>
    change c.value a (cls (s.spread (s.shrink p))) = c.value a (cls p)
    rw [← c.padL (κ:=ι),← s.spread_shrink,c.padR]

theorem isColimit (c : Cone 𝕜 G o j A) :
    ∃! f : StablePi 𝕜 (Stab G o) Pt j →+ A, ∀ (a : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι]
      (p : RPi 𝕜 G o ι (axis 𝕜 j (a+1))), f ((s.coefficients 𝕜 j).value a p) = c.value a p := by
  refine ⟨(s.pullCone c).lift,?_,?_⟩
  · intro a ι _ _ p
    exact ((s.pullCone c).lift_apply a (s.projectPi p)).trans (s.section_stable c a p)
  · intro f h
    apply (s.pullCone c).unique
    intro a ι _ _ p
    have he := h a (s.sectionPi p)
    change f (incl (a+1) (includePi (s.projectPi (s.sectionPi p)))) = _ at he
    rw [s.projectPi_sectionPi] at he
    exact he

end Transport
end Bost.Coeff
