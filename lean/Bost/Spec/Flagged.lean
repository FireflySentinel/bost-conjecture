module

public import Bost.Spec.Fixed

@[expose] public section

open scoped unitInterval Topology
noncomputable section
namespace Bost.Spec
variable {𝕜 : Type} [RCLike 𝕜] {G : Type*} [Group G]
    {X : Type*} [TopologicalSpace X] [MulAction G X] {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {V W : Type} [TopologicalSpace V] [TopologicalSpace W]

open Matrix
open scoped Topology.Homotopy
variable {N : Type} [Fintype N]

open DL
open scoped Matrix.Norms.Operator

abbrev Flagged (𝕜 : Type) [RCLike 𝕜] (G : Type*) [Group G] (ι : Type) [Fintype ι] :=
  {x : ProperBar 𝕜 G (ι ⊕ ι) // diag (DL.forget x)}

abbrev Points (𝕜 : Type) [RCLike 𝕜] (G : Type*) [Group G] (ι : Type) [Fintype ι] :=
  Idems 𝕜 G (EFin G) ι

def dup (y : Points 𝕜 G ι) : ProperPoint 𝕜 G (ι ⊕ ι) :=
  ⟨(y.val.1,⟨(y.val.2,y.val.2),y.property.1,y.property.1⟩),by
    rintro ⟨i,g,j⟩ (h|h) <;> exact y.property.2 i j g h⟩

def first (x : ProperPoint 𝕜 G (ι ⊕ ι)) : Points 𝕜 G ι :=
  ⟨(x.1.1,x.1.2.1.1),x.1.2.2.1, fun i j g h => x.2 (a := (i,g,j)) (Or.inl h)⟩

omit [DecidableEq ι] in
theorem dup_first {x : ProperPoint 𝕜 G (ι ⊕ ι)} (h : diag x) : dup (first x) = x :=
  Subtype.ext (Prod.ext rfl (Subtype.ext (Prod.ext rfl h)))

omit [DecidableEq ι] in
theorem cont_dup : Continuous (dup (G := G) (𝕜 := 𝕜) (ι := ι)) := by
  have h : Continuous fun y : Points 𝕜 G ι => y.val := continuous_subtype_val
  unfold dup
  exact (h.fst.prodMk ((h.snd.prodMk h.snd).subtype_mk _)).subtype_mk _

omit [DecidableEq ι] in
theorem cont_first : Continuous (first (G := G) (𝕜 := 𝕜) (ι := ι)) := by
  have h : Continuous fun y : ProperPoint 𝕜 G (ι ⊕ ι) => y.val := continuous_subtype_val
  unfold first
  exact (h.fst.prodMk (h.snd.subtype_val.fst)).subtype_mk _

def projection (x : Flagged 𝕜 G ι) : Points 𝕜 G ι := first (DL.forget x.val)

omit [DecidableEq ι] in
theorem cont_projection : Continuous (projection (G := G) (𝕜 := 𝕜) (ι := ι)) :=
  cont_first.comp (DL.forget.continuous.comp continuous_subtype_val)

def anchor (𝕜 : Type) [RCLike 𝕜] (G : Type*) [Group G] (ι : Type) [Fintype ι] [DecidableEq ι] :=
  Smoothing.project (dup (origin 𝕜 G (EFin G) ι))

def smooth (𝕜 : Type) [RCLike 𝕜] (G : Type*) [Group G] (ι : Type) [Fintype ι] [DecidableEq ι] :=
  (smoothing_at (anchor 𝕜 G ι)).choose

theorem smooth_fixed (t : I) :
    (smooth 𝕜 G ι).move t (dup (origin 𝕜 G (EFin G) ι)) = dup (origin _ _ _ _) := by
  apply Subtype.ext
  refine Prod.ext rfl ?_
  change (smooth 𝕜 G ι).slide t (anchor 𝕜 G ι) = (anchor 𝕜 G ι).1
  have h : (smooth 𝕜 G ι).b (anchor 𝕜 G ι) = (anchor 𝕜 G ι).1.1 :=
    (smoothing_at (anchor 𝕜 G ι)).choose_spec
  refine Eq.trans ?_ ((smooth 𝕜 G ι).slide_zero (anchor 𝕜 G ι))
  apply Subtype.ext
  simp [Smoothing.slide,Smoothing.segment,h]

def raise (y : Points 𝕜 G ι) : Flagged 𝕜 G ι :=
  ⟨(smooth 𝕜 G ι).lift (dup y),(smooth 𝕜 G ι).slide_diag 1 (Smoothing.project (dup y)) rfl⟩
theorem cont_raise : Continuous (raise (G := G) (𝕜 := 𝕜) (ι := ι)) :=
  ((smooth 𝕜 G ι).lift.continuous.comp cont_dup).subtype_mk _
def baseFlag := raise (origin 𝕜 G (EFin G) ι)

theorem projection_base : projection (baseFlag (𝕜 := 𝕜) (G := G) (ι := ι)) = origin _ _ _ _ :=
  congrArg first (smooth_fixed 1)

end Bost.Spec
