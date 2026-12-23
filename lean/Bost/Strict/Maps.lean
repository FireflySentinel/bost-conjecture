module

public import Bost.Strict.Extend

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

def Rename.loop (r : Rename 𝕜 G ι κ) (p : CLoop 𝕜 G κ N) : CLoop 𝕜 G ι N :=
  post r.act r.cont_act r.act_unit p

def rightC (κ : Type) [Fintype κ] [DecidableEq κ] (p : CLoop 𝕜 G ι N) : CLoop 𝕜 G (ι ⊕ κ) N :=
  post (extendR κ) extendR_cont extendR_unit p

def leftC (κ : Type) [Fintype κ] [DecidableEq κ] (p : CLoop 𝕜 G ι N) : CLoop 𝕜 G (κ ⊕ ι) N :=
  post (extendL κ) extendL_cont extendL_unit p

omit [Fintype N] [BottData 𝕜] in
theorem right_compress (p : SLoop 𝕜 G ι N) (q : Loops 𝕜 G (EFin G) κ N)
    (h : ∀ x, (q x).val.2 = base κ _) :
    rightC κ (compress p) = compress (padR p q h) :=
  GenLoop.ext _ _ fun x => extendR_pack (p x) (q x) (h x)

omit [Fintype N] [BottData 𝕜] in
theorem left_compress (p : SLoop 𝕜 G ι N) (q : Loops 𝕜 G (EFin G) κ N)
    (h : ∀ x, (q x).val.2 = base κ _) :
    leftC κ (compress p) = compress (padL q p h) :=
  GenLoop.ext _ _ fun x => extendL_pack (p x) (q x) (h x)

omit [Fintype N] [BottData 𝕜] in
theorem rename_compress (p : SLoop 𝕜 G ι N) (q : SLoop 𝕜 G κ N)
    (h : Stage.Iso (dropS p) (dropS q)) :
    ∃ r : Rename 𝕜 G ι κ, compress p = r.loop (compress q) := by
  obtain ⟨e,hp,hb,hl⟩ := h
  let r : Rename 𝕜 G ι κ := ⟨e,hb⟩
  refine ⟨r,GenLoop.ext _ _ fun x => ?_⟩
  change pack (p x) = r.act (pack (q x))
  rw [r.act_pack]
  exact congrArg pack (Subtype.ext (Subtype.ext (Prod.ext (funext (hl x)) (Matrix.ext (hp x)))))

open GenLoop
omit [BottData 𝕜] [Fintype N] in
theorem pack_mul [Nonempty N] [DecidableEq N] (p q : SPi 𝕜 G ι N) :
    packPi (p*q) = packPi p * packPi q := by
  induction p using Quotient.inductionOn with
  | _ p =>
    induction q using Quotient.inductionOn with
    | _ q =>
      let i := Classical.arbitrary N
      change packPi (smark p * smark q) = cmark (compress p) * cmark (compress q)
      have h : smark p * smark q = smark (transAt i q p) :=
        HomotopyGroup.mul_spec (i := i)
      have k : cmark (compress p) * cmark (compress q) = cmark (transAt i (compress q) (compress p)) :=
        HomotopyGroup.mul_spec (i := i)
      rw [h,k]
      change cmark (compress _) = _
      apply congrArg cmark
      apply GenLoop.ext
      intro x
      change pack (transAt i q p x) = _
      simp only [transAt,GenLoop.coe_copy]
      split <;> rfl

end Bost.Strict
