module

public import Bost.CoefficientAssembly.CrossedLimit
public import Bost.CoefficientAssembly.SystemMap

@[expose] public section

noncomputable section
open scoped Classical
open Bost.Spec Bost.TopK

namespace Bost.CoefficientAssembly

variable {𝕜 : Type} [RCLike 𝕜] {G A D : Type*} [Group G]
    [NormedRing A] [NormedAlgebra 𝕜 A] [CompleteSpace A]
    [NormedRing D] [NormedAlgebra 𝕜 D] [CompleteSpace D]
    {α : IsometricAction 𝕜 G A} {β : IsometricAction 𝕜 G D}
    {X : Type*} [TopologicalSpace X] [MulAction G X]
    {ι : Type} [Fintype ι] [DecidableEq ι]

def crossedPositionedMap (f : CrossedProduct α →A[𝕜] CrossedProduct β)
    (hf : ∀ a g, a g = 0 → f a g = 0) (p : CrossedPositioned α X ι) :
    CrossedPositioned β X ι := by
  let q := onMatrix f p.val.2.val
  refine ⟨(p.val.1, ⟨q, by rw [← map_mul, p.val.2.property]⟩), ?_⟩
  apply (mem_crossedEndomorphisms _ _).mpr
  intro i j g h
  exact (mem_crossedEndomorphisms _ _).mp p.property i j g fun hz => h (hf _ _ hz)

theorem continuous_crossedPositionedMap (f : CrossedProduct α →A[𝕜] CrossedProduct β)
    (hf : ∀ a g, a g = 0 → f a g = 0) :
    Continuous (crossedPositionedMap (X := X) (ι := ι) f hf) := by
  apply Continuous.subtype_mk
  refine (continuous_fst.comp continuous_subtype_val).prodMk (Continuous.subtype_mk ?_ _)
  exact continuous_matrix fun i j => f.continuous.comp
    ((continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)).matrix_elem i j)

def crossedProjectionMap (f : CrossedProduct α →A[𝕜] CrossedProduct β)
    (hf : ∀ a g, a g = 0 → f a g = 0) :
    CrossedProjections α X ι → CrossedProjections β X ι :=
  Quotient.map (crossedPositionedMap f hf) fun _ _ h => by
    rcases h with rfl | ⟨hp, hq⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨(congrArg (onProj f) hp).trans (onProj_ref f),
        (congrArg (onProj f) hq).trans (onProj_ref f)⟩

theorem continuous_crossedProjectionMap (f : CrossedProduct α →A[𝕜] CrossedProduct β)
    (hf : ∀ a g, a g = 0 → f a g = 0) :
    Continuous (crossedProjectionMap (X := X) (ι := ι) f hf) :=
  isQuotientMap_quotient_mk'.continuous_iff.mpr
    (continuous_quotient_mk'.comp (continuous_crossedPositionedMap f hf))

theorem crossedProjectionMap_base (f : CrossedProduct α →A[𝕜] CrossedProduct β)
    (hf : ∀ a g, a g = 0 → f a g = 0) (x : X) :
    crossedProjectionMap (ι := ι) f hf (crossedBasepoint x) = crossedBasepoint x :=
  crossedMk_eq_basepoint x _ (onProj_ref f)

theorem crossedProjectionMap_forget (f : CrossedProduct α →A[𝕜] CrossedProduct β)
    (hf : ∀ a g, a g = 0 → f a g = 0) (p : CrossedProjections α X ι) :
    crossedUnposition (crossedProjectionMap f hf p) = onProj f (crossedUnposition p) :=
  Quotient.inductionOn p fun _ => rfl

theorem crossedProjectionMap_comp_eq_id (f : CrossedProduct α →A[𝕜] CrossedProduct β)
    (g : CrossedProduct β →A[𝕜] CrossedProduct α)
    (hf : ∀ a k, a k = 0 → f a k = 0) (hg : ∀ a k, a k = 0 → g a k = 0)
    (h : g.comp f = ContinuousAlgHom.id 𝕜 _) (p : CrossedProjections α X ι) :
    crossedProjectionMap g hg (crossedProjectionMap f hf p) = p := by
  induction p using Quotient.inductionOn with
  | _ p =>
    apply congrArg (Quotient.mk _)
    exact Subtype.ext (Prod.ext rfl (Subtype.ext (Matrix.ext fun i j =>
      DFunLike.congr_fun h (p.val.2.val i j))))

variable [BottData 𝕜]

theorem crossedProjectionMap_bott (f : CrossedProduct α →A[𝕜] CrossedProduct β)
    (hf : ∀ a g, a g = 0 → f a g = 0) (v : Euclid (B 𝕜)) (p : CrossedProjections α X ι) :
    crossedProjectionMap f hf (crossedBott v p) = crossedBott v (crossedProjectionMap f hf p) := by
  induction p using Quotient.inductionOn with
  | _ p =>
    apply congrArg (Quotient.mk _)
    exact Subtype.ext (Prod.ext rfl (onStructure f v p.val.2))

def crossedSystemMap (f : CrossedProduct α →A[𝕜] CrossedProduct β)
    (hf : ∀ a g, a g = 0 → f a g = 0) (x : X) :
    BottSystem.CoeffMap f (crossedSystem α x) (crossedSystem β x) where
  stage _ := crossedProjectionMap f hf
  continuous_stage _ := continuous_crossedProjectionMap f hf
  stage_base _ := crossedProjectionMap_base f hf x
  stage_bott _ := crossedProjectionMap_bott f hf
  stage_forget _ := crossedProjectionMap_forget f hf

end Bost.CoefficientAssembly
