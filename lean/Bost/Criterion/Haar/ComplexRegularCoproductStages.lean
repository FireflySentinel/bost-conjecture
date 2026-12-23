module

public import Bost.Criterion.Haar.RealReducedFunctorBase
public import Bost.Criterion.Haar.SuspensionSquare
public import Bost.KK.Coproduct.Object
public import Bost.LocallyCompact.HaarC0FiniteProduct

@[expose] public noncomputable section

open Set Topology MeasureTheory MeasureTheory.Measure
open scoped Classical

namespace Bost.Criterion.Haar

open KK LocallyCompact Statement Analytic

universe u v

set_option backward.isDefEq.respectTransparency false

attribute [local instance 1800] GAlgebra.normedSpace GAlgebra.starModule
  GAlgebra.scalarTower GAlgebra.smulCommClass

attribute [local instance] coefficientSumReal coefficientSumRealTower
  coefficientSumRealMulTower coefficientSumRealMulComm

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]
  {ι : Type} [Countable ι] (X : ι → Obj.{u} ℂ G)

local notation "O" => KK.Coproduct.obj X
local notation "α" => fun i => GAlgebra.action (Obj.alg (X i))
local notation "HaarSum" => GAlgebra.Crossed μ (Obj.alg O)
local notation "R" => Reduced μ (Obj.alg O)
local notation "cmp" => toReduced μ (Obj.alg O)

def complexRegularReducedCoefficientTruncate (s : Finset ι) : EquivHom O O where
  toHom :=
    { __ := c0CoefficientTruncate s
      map_star' x := Subtype.ext (lp.ext (funext fun i => by
        change (if i ∈ s then star (x.val i) else 0) = star (if i ∈ s then x.val i else 0)
        by_cases hi : i ∈ s <;> simp [hi])) }
  equivariant g x := by
    have h := c0CoefficientTruncate_equivariant (𝕜 := ℂ)
      (A := fun i => (X i).alg.carrier) (α) s g x
    exact h

def complexRegularReducedTruncate (s : Finset ι) : R →ₙₐ[ℂ] R :=
  regularReducedCrossed μ (complexRegularReducedCoefficientTruncate X s)

theorem continuous_complexRegularReducedTruncate (s : Finset ι) : Continuous (complexRegularReducedTruncate μ X s) :=
  continuous_regularReducedCrossed μ (complexRegularReducedCoefficientTruncate X s)

omit [T2Space G] [InnerRegular μ] in
theorem complex_regular_crossed_truncate (s : Finset ι) (x : HaarSum) :
    crossed μ (complexRegularReducedCoefficientTruncate X s) x = haarC0Truncate (α) μ s x := by
  apply HaarCrossedProduct.ext
  filter_upwards [crossed_ae μ (complexRegularReducedCoefficientTruncate X s) x,
    haarC0Truncate_ae (α) μ s x] with g h₁ h₂
  exact h₁.trans h₂.symm

theorem complexRegularReducedTruncate_apply (s : Finset ι) (x : HaarSum) :
    complexRegularReducedTruncate μ X s (cmp x) = cmp (haarC0Truncate (α) μ s x) :=
  (regularReducedCrossed_apply μ (complexRegularReducedCoefficientTruncate X s) x).trans
    (congrArg cmp (complex_regular_crossed_truncate μ X s x))

theorem complexRegularReducedTruncate_comp {s t : Finset ι} (h : s ⊆ t) (x : R) :
    complexRegularReducedTruncate μ X t (complexRegularReducedTruncate μ X s x) = complexRegularReducedTruncate μ X s x := by
  apply isClosed_property (denseRange_toReduced μ (O).alg)
    (isClosed_eq ((continuous_complexRegularReducedTruncate μ X t).comp (continuous_complexRegularReducedTruncate μ X s))
      (continuous_complexRegularReducedTruncate μ X s))
  intro a
  simp only [Function.comp_apply, complexRegularReducedTruncate_apply, haarC0Truncate_comp (α) μ h]

def complexRegularReducedStage (s : Finset ι) : NonUnitalSubalgebra ℂ R :=
  (complexRegularReducedTruncate μ X s).range

theorem mem_complexRegularReducedStage_iff (s : Finset ι) (x : R) :
    x ∈ complexRegularReducedStage μ X s ↔ complexRegularReducedTruncate μ X s x = x := by
  constructor
  · rintro ⟨y,rfl⟩
    exact complexRegularReducedTruncate_comp μ X (Finset.Subset.refl s) y
  · exact fun h => ⟨x,h⟩

theorem complexRegularReducedStage_mono {s t : Finset ι} (h : s ⊆ t) :
    complexRegularReducedStage μ X s ≤ complexRegularReducedStage μ X t := by
  rintro _ ⟨y,rfl⟩
  exact (mem_complexRegularReducedStage_iff μ X t _).mpr (complexRegularReducedTruncate_comp μ X h y)

theorem isClosed_complexRegularReducedStage (s : Finset ι) : IsClosed (complexRegularReducedStage μ X s : Set R) := by
  have he : (complexRegularReducedStage μ X s : Set R) = {x | complexRegularReducedTruncate μ X s x = x} :=
    Set.ext fun x => mem_complexRegularReducedStage_iff μ X s x
  rw [he]
  exact isClosed_eq (continuous_complexRegularReducedTruncate μ X s) continuous_id

def complexRegularReducedStageCompare (s : Finset ι) : haarC0Stage (α) μ s →ₙₐ[ℂ] complexRegularReducedStage μ X s :=
  ((cmp).toNonUnitalAlgHom.comp (NonUnitalSubalgebraClass.subtype (haarC0Stage (α) μ s))).codRestrict
    (complexRegularReducedStage μ X s) fun x =>
      (mem_complexRegularReducedStage_iff μ X s _).2 ((complexRegularReducedTruncate_apply μ X s x.val).trans
        (congrArg cmp ((mem_haarC0Stage_iff (α) μ s x.val).1 x.property)))

theorem denseRange_complexRegularReducedStageCompare (s : Finset ι) : DenseRange (complexRegularReducedStageCompare μ X s) := by
  let p (x : R) : complexRegularReducedStage μ X s := ⟨complexRegularReducedTruncate μ X s x, ⟨x,rfl⟩⟩
  have hp : Continuous p := (continuous_complexRegularReducedTruncate μ X s).subtype_mk _
  have hs : Function.Surjective p := fun x => ⟨x.val,
    Subtype.ext ((mem_complexRegularReducedStage_iff μ X s x.val).1 x.property)⟩
  refine (hs.denseRange.comp (denseRange_toReduced μ (O).alg) hp).mono ?_
  rintro _ ⟨y,rfl⟩
  exact ⟨⟨haarC0Truncate (α) μ s y,⟨y,rfl⟩⟩,Subtype.ext (complexRegularReducedTruncate_apply μ X s y).symm⟩

private theorem dense_stages_of_comparison {Source Target J : Type*} [TopologicalSpace Source] [TopologicalSpace Target]
    (e : Source → Target) (hc : Continuous e) (he : DenseRange e) (S : J → Set Source) (T : J → Set Target)
    (hd : Dense (⋃ j, S j)) (hm : ∀ j x, x ∈ S j → e x ∈ T j) : Dense (⋃ j, T j) := by
  have h : e '' (⋃ j, S j) ⊆ ⋃ j, T j := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨j, hj⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨j, hm j x hj⟩
  intro x
  refine closure_minimal ?_ isClosed_closure (he x)
  rintro _ ⟨y, rfl⟩
  exact closure_mono h (image_closure_subset_closure_image hc ⟨y, hd y, rfl⟩)

theorem dense_iUnion_complexRegularReducedStage : Dense (⋃ s, (complexRegularReducedStage μ X s : Set R)) := by
  let S (s : Finset ι) : Set HaarSum := (haarC0Stage (α) μ s).carrier
  let T (s : Finset ι) : Set R := complexRegularReducedStage μ X s
  have h (s : Finset ι) (x : HaarSum) (hx : x ∈ S s) : cmp x ∈ T s :=
    (complexRegularReducedStageCompare μ X s ⟨x,hx⟩).property
  have hb := dense_stages_of_comparison (cmp) (continuous_toReduced μ (O).alg)
    (denseRange_toReduced μ (O).alg) S T (dense_iUnion_haarC0Stage (α) μ) h
  exact hb

end Bost.Criterion.Haar
