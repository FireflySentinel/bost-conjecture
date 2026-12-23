module

public import Bost.CoefficientAssembly.Transport
public import Bost.CoefficientAssembly.Bott
public import Bost.TopK.Map
public import Bost.CrossedProduct.Diagonal

@[expose] public section

noncomputable section
open scoped Classical unitInterval

namespace Bost.CoefficientAssembly
open CrossedProduct
variable {𝕜 : Type} [RCLike 𝕜] {G A : Type*} [Group G]
variable [NormedRing A] [NormedAlgebra 𝕜 A] [CompleteSpace A]
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {X : Type*} [MulAction G X] {α : IsometricAction 𝕜 G A}

abbrev crossedEndomorphisms (α : IsometricAction 𝕜 G A) (z : ι → X) :=
  endomorphisms (diagonal (α := α)) z

theorem mem_crossedEndomorphisms (z : ι → X) (p : Matrix ι ι (CrossedProduct α)) :
    p ∈ crossedEndomorphisms α z ↔ ∀ i j g, p i j g ≠ 0 → z i = g • z j := by
  rw [mem_endomorphisms]
  constructor
  · intro h i j g hg
    apply h i j g
    rw [diagonal_apply]
    intro hzero
    apply hg
    simpa using congrArg (fun r : CrossedProduct α => r g) hzero
  · intro h i j g hg
    apply h i j g
    intro hzero
    apply hg
    rw [diagonal_apply, hzero]
    exact single_zero _

theorem isClosed_crossedEndomorphisms (z : ι → X) :
    IsClosed (crossedEndomorphisms α z : Set (Matrix ι ι (CrossedProduct α))) :=
  isClosed_endomorphisms _ isometry_diagonal.continuous z

variable [TopologicalSpace X]

abbrev CrossedPositioned (α : IsometricAction 𝕜 G A) (X : Type*) [TopologicalSpace X]
    [MulAction G X] (ι : Type) [Fintype ι] [DecidableEq ι] :=
  {p : (ι → X) × {m : Matrix ι ι (CrossedProduct α) // m * m = m} //
    p.2.val ∈ crossedEndomorphisms α p.1}

def embedPositioned (p : CrossedPositioned α X ι) :
    Positioned (G := G) X (CrossedProduct α) ι := by
  let e := diagonal (α := α)
  refine ⟨(p.val.1, ⟨embedMatrix e p.val.2.val, by rw [← map_mul, p.val.2.property]⟩), ?_⟩
  change Ctrl p.val.1 (embedMatrix e p.val.2.val)
  exact p.property

@[simp] theorem forget_embedPositioned (p : CrossedPositioned α X ι) :
    (forget (embedPositioned p)).val = embedMatrix diagonal p.val.2.val := rfl

theorem continuous_embedPositioned :
    Continuous (embedPositioned (α := α) (X := X) (ι := ι)) := by
  apply Continuous.subtype_mk
  refine (continuous_fst.comp continuous_subtype_val).prodMk ((continuous_matrix fun i j =>
    (isometry_diagonal (α := α)).continuous.comp
      ((continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)).matrix_elem i j)
    ).subtype_mk _)

theorem crossedPosition_homotopic {Z : Type*} [TopologicalSpace Z] [CompactSpace Z]
    (f g : C(Z, CrossedPositioned α (Proper.Simplex G) ι))
    (hp : ∀ z, (f z).val.2 = (g z).val.2) : f.Homotopic g := by
  let f' : C(Z, Positioned (G := G) (Proper.Simplex G) (CrossedProduct α) ι) :=
    ⟨fun z => embedPositioned (f z), continuous_embedPositioned.comp f.continuous⟩
  let g' : C(Z, Positioned (G := G) (Proper.Simplex G) (CrossedProduct α) ι) :=
    ⟨fun z => embedPositioned (g z), continuous_embedPositioned.comp g.continuous⟩
  have hp' (z : Z) : forget (f' z) = forget (g' z) :=
    Subtype.ext (congrArg (fun p : {m : Matrix ι ι (CrossedProduct α) // m * m = m} =>
      embedMatrix (diagonal (α := α)) p.val) (hp z))
  obtain ⟨F, hF⟩ := compact_position_list (continuous_fst.comp
    (continuous_subtype_val.comp f.continuous))
  obtain ⟨K, hK⟩ := compact_position_list (continuous_fst.comp
    (continuous_subtype_val.comp g.continuous))
  let H := positionHomotopy f' g' hp' (F ∪ K)
    (fun z i a ha => Finset.mem_union_left _ (hF z i ha))
    (fun z i a ha => Finset.mem_union_right _ (hK z i ha))
  refine ⟨{
    toFun := fun w => ⟨((H w).val.1, (f w.2).val.2), ?_⟩
    continuous_toFun := ?_
    map_zero_left := ?_
    map_one_left := ?_
  }⟩
  · change Ctrl (H w).val.1 (embedMatrix (diagonal (α := α)) (f w.2).val.2.val)
    exact (H w).property
  · exact (((continuous_fst.comp continuous_subtype_val).comp H.continuous).prodMk
      ((continuous_snd.comp continuous_subtype_val).comp (f.continuous.comp continuous_snd))).subtype_mk _
  · intro z
    exact Subtype.ext (Prod.ext (congrArg (fun p => p.val.1) (H.apply_zero z)) rfl)
  · intro z
    exact Subtype.ext (Prod.ext (congrArg (fun p => p.val.1) (H.apply_one z)) (hp z))

open Spec TopK

def continuousDiagonal (α : IsometricAction 𝕜 G A) :
    CrossedProduct α →A[𝕜] Ell1 G (CrossedProduct α) :=
  ⟨CrossedProduct.diagonal, CrossedProduct.continuous_diagonal⟩

variable [BottData 𝕜]

def crossedBottPositioned (v : Euclid (B 𝕜)) (p : CrossedPositioned α X (ι ⊕ ι)) :
    CrossedPositioned α X ((Next 𝕜 ι ⊕ Next 𝕜 ι) ⊕ (Next 𝕜 ι ⊕ Next 𝕜 ι)) := by
  let q := bottPositioned v (embedPositioned p)
  let r := TopK.structureMap v p.val.2
  refine ⟨(q.val.1, r), ?_⟩
  have he : embedMatrix diagonal r.val = (forget q).val :=
    congrArg Subtype.val (TopK.onStructure (continuousDiagonal α) v p.val.2)
  change Ctrl q.val.1 (embedMatrix diagonal r.val)
  rw [he]
  exact q.property

@[simp] theorem embed_crossedBottPositioned (v : Euclid (B 𝕜))
    (p : CrossedPositioned α X (ι ⊕ ι)) :
    embedPositioned (crossedBottPositioned v p) = bottPositioned v (embedPositioned p) := by
  apply Subtype.ext
  refine Prod.ext rfl (Subtype.ext ?_)
  exact congrArg Subtype.val (TopK.onStructure (continuousDiagonal α) v p.val.2)

theorem continuous_crossedBottPositioned :
    Continuous fun w : Euclid (B 𝕜) × CrossedPositioned α X (ι ⊕ ι) =>
      crossedBottPositioned w.1 w.2 := by
  have h : Continuous fun w : Euclid (B 𝕜) × CrossedPositioned α X (ι ⊕ ι) =>
      bottPositioned (𝕜 := 𝕜) w.1 (embedPositioned w.2) :=
    (continuous_bottPositioned (𝕜 := 𝕜) (G := G) (R := CrossedProduct α) (X := X) (ι := ι)).comp
      (continuous_fst.prodMk
        ((continuous_embedPositioned (α := α) (X := X) (ι := ι ⊕ ι)).comp continuous_snd))
  apply Continuous.subtype_mk
  refine ((continuous_fst.comp continuous_subtype_val).comp h).prodMk ?_
  apply Continuous.subtype_mk
  apply continuous_matrix
  intro i j
  apply (CrossedProduct.isometry_diagonal (α := α)).isEmbedding.continuous_iff.mpr
  refine ((continuous_forget.comp h).subtype_val.matrix_elem i j).congr fun w => ?_
  change (forget (bottPositioned w.1 (embedPositioned w.2))).val i j =
    (forget (embedPositioned (crossedBottPositioned w.1 w.2))).val i j
  rw [embed_crossedBottPositioned]

end Bost.CoefficientAssembly
