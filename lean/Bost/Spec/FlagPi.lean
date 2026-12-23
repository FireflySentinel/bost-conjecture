module

public import Bost.Spec.Post

@[expose] public section

open scoped unitInterval Topology
noncomputable section
namespace Bost.Spec
variable {𝕜 : Type} [RCLike 𝕜] {G : Type*} [Group G]
    {X : Type*} [TopologicalSpace X] [MulAction G X] {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {V W : Type} [TopologicalSpace V] [TopologicalSpace W]

open DL ContinuousMap
open scoped Topology.Homotopy
variable {N : Type} [Fintype N]

variable {p q : FlagLoop 𝕜 G ι N}

omit [Fintype N] in
theorem clip_boundary (h : ∀ x, DL.forget (p x).val = DL.forget (q x).val)
    (t : I) (x : I^N) (hx : x ∈ Cube.boundary N) : clipFlag t (p x) (q x) (h x) = baseFlag := by
  have he := h x
  change clipFlag t (p x) (q x) he = _
  revert he
  rw [show p x = baseFlag from p.property x hx,show q x = baseFlag from q.property x hx]
  exact fun _ => clipFlag_self _ _

def meetLoop (h : ∀ x, DL.forget (p x).val = DL.forget (q x).val) : FlagLoop 𝕜 G ι N :=
  ⟨⟨fun x => clipFlag 0 (p x) (q x) (h x),
    clipFlag_cont h continuous_const p.val.continuous q.val.continuous⟩,
    clip_boundary h 0⟩

omit [Fintype N] in
theorem meet_hom (h : ∀ x, DL.forget (p x).val = DL.forget (q x).val) :
    GenLoop.Homotopic (meetLoop h) p := by
  refine post_hom (fun z => clipFlag z.1 (p z.2) (q z.2) (h _))
    (clipFlag_cont (x := fun z : I × (I^N) => p z.2) (y := fun z => q z.2) (fun z => h z.2) continuous_fst
      (p.val.continuous.comp continuous_snd) (q.val.continuous.comp continuous_snd))
    (fun _ => rfl) (fun x => clipFlag_one _ _ _) (clip_boundary h)

omit [Fintype N] in
theorem hom_of_equal (h : ∀ x, DL.forget (p x).val = DL.forget (q x).val) :
    GenLoop.Homotopic p q := by
  refine (meet_hom h).symm.trans ?_
  have e : meetLoop h = meetLoop (p := q) (q := p) (fun x => (h x).symm) :=
    GenLoop.ext _ _ fun x => clipFlag_zero (p x) (q x) (h x)
  rw [e]
  exact meet_hom _

omit [Fintype N] in
theorem add_drop (p : FlagLoop 𝕜 G ι N) :
    GenLoop.Homotopic p (addFlag (dropFlag p)) :=
  (carry_hom p).trans (hom_of_equal fun x => carry_forget (p x))

def flaggedEquiv : FlagPi 𝕜 G ι N ≃ PiN 𝕜 G (EFin G) ι N where
  toFun := onPi N projection cont_projection projection_base
  invFun := onPi N raise cont_raise rfl
  left_inv := by
    intro v
    induction v using Quotient.inductionOn with
    | _ p => exact Quotient.sound (add_drop p).symm
  right_inv := by
    intro v
    induction v using Quotient.inductionOn with
    | _ p => exact Quotient.sound (drop_add p).symm

end Bost.Spec
