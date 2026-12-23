module

public import Bost.Strict.Group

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

open scoped Classical

theorem inS_mul (a : ℕ) (p q : SPi 𝕜 G ι (axis 𝕜 j (a+1))) :
    inS a (p*q) = inS a p + inS a q := by
  have h := link_zero (Link.mul a p q)
  rw [QuotientAddGroup.mk_sub,QuotientAddGroup.mk_sub,sub_sub,sub_eq_zero] at h
  exact h

def level (a : ℕ) (p : SLoop 𝕜 G ι (axis 𝕜 j (a+1))) : GroupAt 𝕜 G j := inS a (smark p)

theorem level_padR (a : ℕ) (p : SLoop 𝕜 G ι (axis 𝕜 j (a+1)))
    (q : Loops 𝕜 G (EFin G) κ (axis 𝕜 j (a+1))) (h : ∀ x, (q x).val.2 = base κ _) :
    level a (padR p q h) = level a p := by
  have e := link_zero (Link.right a p q h)
  rw [QuotientAddGroup.mk_sub,sub_eq_zero] at e
  exact e

theorem level_padL (a : ℕ) (p : SLoop 𝕜 G ι (axis 𝕜 j (a+1)))
    (q : Loops 𝕜 G (EFin G) κ (axis 𝕜 j (a+1))) (h : ∀ x, (q x).val.2 = base κ _) :
    level a (padL q p h) = level a p := by
  have e := link_zero (Link.left a p q h)
  rw [QuotientAddGroup.mk_sub,sub_eq_zero] at e
  exact e

theorem level_iso (a : ℕ) (p : SLoop 𝕜 G ι (axis 𝕜 j (a+1))) (q : SLoop 𝕜 G κ (axis 𝕜 j (a+1)))
    (h : Stage.Iso (dropS p) (dropS q)) : level a p = level a q := by
  have e := link_zero (Link.iso a p q h)
  rw [QuotientAddGroup.mk_sub,sub_eq_zero] at e
  exact e

theorem level_susp (a : ℕ) (p : SLoop 𝕜 G ι (axis 𝕜 j (a+1))) :
    level (j := j) (a+1) (suspS p) = level a p := by
  have e := link_zero (Link.susp a p)
  rw [QuotientAddGroup.mk_sub,sub_eq_zero] at e
  exact e

theorem level_hom {p q : SLoop 𝕜 G ι (axis 𝕜 j (a+1))} (h : GenLoop.Homotopic p q) :
    level a p = level a q := congrArg (inS a) (show smark p = smark q from Quotient.sound h)

theorem level_const :
    level a (GenLoop.const : SLoop 𝕜 G ι (axis 𝕜 j (a+1))) = 0 := by
  let e : SPi 𝕜 G ι (axis 𝕜 j (a+1)) := 1
  have h := inS_mul a e e
  simp only [e,one_mul] at h
  have he : smark (GenLoop.const : SLoop 𝕜 G ι (axis 𝕜 j (a+1))) = 1 :=
    HomotopyGroup.one_def.symm
  rw [level,he]
  exact (add_left_cancel ((add_zero _).trans h)).symm

end Bost.Strict
