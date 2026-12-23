module

public import Bost.Strict.Cylinder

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

namespace Cyl

def changed (p : Cyl 𝕜 G ι N) : Cyl 𝕜 G ι N :=
  ⟨⟨fun z => alter 1 (p.val z),alter_cont.comp (continuous_const.prodMk p.val.continuous)⟩,
    fun t x hx => by
      change alter 1 (p.val (t,x)) = _
      rw [p.bd t x hx]
      exact congrArg Subtype.val (tune_unit 1)⟩

omit [BottData 𝕜] [Fintype N] in
theorem slice_changed (p : Cyl 𝕜 G ι N) : Slice p p.changed p.Mono := by
  refine slice (fun z => alter z.1 (p.val z.2))
    (alter_cont.comp (continuous_fst.prodMk (p.val.continuous.comp continuous_snd)))
    (fun z => Subtype.ext (Prod.ext rfl (toModel _).adjust_zero)) (fun _ => rfl) ?_
    (fun s t h x => alter_single _ (h x))
  intro s t x hx
  rw [p.bd t x hx]
  exact congrArg Subtype.val (tune_unit s)

def painted (p : Cyl 𝕜 G ι N) (ps : List (Patch G)) (f : C(I × (I^N),ℕ → ℝ)) :
    Cyl 𝕜 G ι N :=
  ⟨⟨fun z => paint ps 1 (f z) (p.val z),paint_cont _ continuous_const f.continuous p.val.continuous⟩,
    fun t x hx => by
      change paint ps 1 _ (p.val (t,x)) = _
      rw [p.bd t x hx,paint_origin]⟩

omit [BottData 𝕜] [Fintype N] in
theorem slice_painted (p : Cyl 𝕜 G ι N) (ps : List (Patch G)) (f : C(I × (I^N),ℕ → ℝ)) :
    Slice p.changed (p.painted ps f) p.changed.Mono := by
  refine slice (fun z => paint ps z.1 (f z.2) (p.val z.2))
    (paint_cont _ continuous_fst (f.continuous.comp continuous_snd) (p.val.continuous.comp continuous_snd))
    (fun z => paint_zero _ _ _) (fun _ => rfl) ?_ ?_
  · intro s t x hx
    rw [p.bd t x hx,paint_origin]
  · intro s t h x i j hi hj
    obtain ⟨g,hg⟩ := h x i j hi hj
    exact ⟨g,(congrArg (ink ps (s*(toModel (p.val (t,x))).bright) (f (t,x))) hg).trans
      (ink_smul _ _ _ _ _)⟩

def bent (p : Cyl 𝕜 G ι N) (P : Patch G) : Cyl 𝕜 G (Next 𝕜 ι) (N ⊕ B 𝕜) := by
  refine ⟨⟨fun z => P.bend 1 (right 𝕜 z) (p.val (left 𝕜 z)),
    P.cont_bend continuous_const cont_right (p.val.continuous.comp cont_left)⟩,?_⟩
  rintro t x ⟨i,hi⟩
  change P.bend 1 _ (p.val (t,fun i => x (.inl i))) = _
  cases i with
  | inl i => rw [p.bd _ _ ⟨i,hi⟩,P.bend_origin]
  | inr i => exact P.bend_outer _ _ _ (expand_boundary zero_le_one ⟨i,hi⟩)

omit [Fintype N] in
theorem slice_bent (p : Cyl 𝕜 G ι N) (P : Patch G) : Slice p.susp (p.bent P) p.Mono := by
  refine slice (fun z => P.bend z.1 (right 𝕜 z.2) (p.val (left 𝕜 z.2)))
    (P.cont_bend continuous_fst (cont_right.comp continuous_snd)
      (p.val.continuous.comp (cont_left.comp continuous_snd)))
    (fun z => P.bend_zero _ _) (fun _ => rfl) ?_
    (fun _ _ h _ => P.bend_single _ _ (h _))
  rintro s t x ⟨i,hi⟩
  change P.bend s _ (p.val (t,fun i => x (.inl i))) = _
  cases i with
  | inl i => rw [p.bd _ _ ⟨i,hi⟩,P.bend_origin]
  | inr i => exact P.bend_outer _ _ _ (expand_boundary zero_le_one ⟨i,hi⟩)

end Cyl
end Bost.Strict
