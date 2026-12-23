module

public import Bost.Strict.Rule

@[expose] public section

open scoped unitInterval Topology
noncomputable section
namespace Bost.Strict
variable {𝕜 : Type} [RCLike 𝕜] {G : Type*} [Group G]
    {X : Type*} [TopologicalSpace X] [MulAction G X] {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {V W : Type} [TopologicalSpace V] [TopologicalSpace W]

open EFin

open Spec Matrix Cyc
variable [BottData 𝕜]

open ContinuousMap
open scoped Topology.Homotopy
variable {N : Type} [Fintype N] {j : ℤ} {a : ℕ}

theorem Single.structure {y : Y 𝕜 G ι} (h : Single y) (v : Euclid (B 𝕜)) :
    Single (structureMap y v) := by
  obtain ⟨P,_⟩ := Patch.exists (Center.pt : EFin G) zero_lt_one
  rw [← P.bend_zero]
  exact P.bend_single _ _ h

omit [Fintype N] in
theorem Cyl.Mono.susp {p : Cyl 𝕜 G ι N} {t : I} (h : p.Mono t) : p.susp.Mono t :=
  fun _ => (h _).structure _

def dropS (p : SLoop 𝕜 G ι N) : Loops 𝕜 G (EFin G) ι N :=
  post Subtype.val continuous_subtype_val rfl p

def onlyS (p : Loops 𝕜 G (EFin G) ι N) (h : ∀ x, Single (p x)) : SLoop 𝕜 G ι N :=
  ⟨⟨fun x => ⟨p x,h x⟩,p.val.continuous.subtype_mk _⟩,fun x hx => Subtype.ext (p.property x hx)⟩

def suspS (p : SLoop 𝕜 G ι N) : SLoop 𝕜 G (Next 𝕜 ι) (N ⊕ B 𝕜) :=
  onlyS (suspend (dropS p)) (fun x => (p (fun i => x (.inl i))).property.structure _)

def smark (p : SLoop 𝕜 G ι N) : SPi 𝕜 G ι N := Quotient.mk _ p
def cmark (p : CLoop 𝕜 G ι N) : CPi 𝕜 G ι N := Quotient.mk _ p

def forgetS : SPi 𝕜 G ι N → PiN 𝕜 G (EFin G) ι N :=
  onPi N Subtype.val continuous_subtype_val rfl
omit [BottData 𝕜] [Fintype N] in
theorem forget_mark (p : SLoop 𝕜 G ι N) : forgetS (smark p) = mark (dropS p) := rfl

open GenLoop
variable [DecidableEq N] [Nonempty N]
omit [BottData 𝕜] [Fintype N] in
theorem forget_mul (p q : SPi 𝕜 G ι N) :
    forgetS (p*q) = forgetS p * forgetS q := by
  induction p using Quotient.inductionOn with
  | _ p =>
    induction q using Quotient.inductionOn with
    | _ q =>
      let i := Classical.arbitrary N
      change forgetS (smark p * smark q) = mark (dropS p) * mark (dropS q)
      have h : smark p * smark q = smark (transAt i q p) :=
        HomotopyGroup.mul_spec (i := i)
      rw [h,forget_mark,← mark_trans i]
      apply congrArg mark
      apply GenLoop.ext
      intro x
      change (transAt i q p x).val = _
      simp only [transAt,GenLoop.coe_copy]
      split <;> rfl

end Bost.Strict
