module

public import Bost.KK.Coproduct.Coefficients
public import Bost.KK.Category
public import Bost.KK.Existence.Separable

@[expose] public noncomputable section

open scoped Classical ENNReal
namespace Bost.KK.Coproduct

open Statement LocallyCompact RealCStar TopologicalSpace

universe u v w


variable {𝕜 : Type} [RCLike 𝕜] {ι : Type} {A : ι → Type u}
  [∀ i, NonUnitalNormedRing (A i)] [∀ i, StarRing (A i)] [∀ i, CStarRing (A i)]
  [∀ i, NormedSpace 𝕜 (A i)] [∀ i, StarModule 𝕜 (A i)] [∀ i, IsScalarTower 𝕜 (A i) (A i)]
  [∀ i, SMulCommClass 𝕜 (A i) (A i)] [∀ i, CompleteSpace (A i)]

local notation "C" => c0CoefficientSum (𝕜 := 𝕜) (A := A)
local notation "D" => coefficients (𝕜 := 𝕜) (A := A)

omit [∀ (i : ι), CStarRing (A i)] [∀ (i : ι), StarModule 𝕜 (A i)] [∀ (i : ι), CompleteSpace (A i)] [(i : ι) → StarRing (A i)] [∀ (i : ι), IsScalarTower 𝕜 (A i) (A i)] [∀ (i : ι), SMulCommClass 𝕜 (A i) (A i)] in
theorem separable [Countable ι] [∀ i, SeparableSpace (A i)] :
    SeparableSpace ↥C := by
  let S : ι → Set ↥C := fun i => Set.range (c0CoefficientSingle (𝕜 := 𝕜) (A := A) i)
  have hs (i : ι) : IsSeparable (S i) := isSeparable_range (continuous_c0CoefficientSingle i)
  let L := Submodule.span 𝕜 (⋃ i, S i)
  have hd : Dense (L : Set ↥C) := by
    refine dense_iUnion_c0CoefficientStage.mono ?_
    intro x hx
    obtain ⟨s, hsx⟩ := Set.mem_iUnion.mp hx
    rw [c0CoefficientStage_eq_sum x hsx]
    exact L.sum_mem fun i _ => Submodule.subset_span
      (Set.mem_iUnion.mpr ⟨i, Set.mem_range_self _⟩)
  exact isSeparable_univ_iff.mp (hd.closure_eq ▸ ((IsSeparable.iUnion hs).span (R := 𝕜)).closure)

def evaluation (i : ι) : D →⋆ₙₐ[𝕜] A i where
  __ := c0CoefficientEval i
  map_star' _ := rfl

def insertion (i : ι) : A i →⋆ₙₐ[𝕜] D where
  __ := c0CoefficientInsert i
  map_star' x := Subtype.ext (lp.ext (funext fun j => by
    change lp.single ∞ i (star x) j = star (lp.single ∞ i x j)
    by_cases h : j = i
    · subst j
      simp
    · simp only [lp.single_apply_ne _ _ _ h, star_zero]))

variable {G : Type v} [Group G] (α : ∀ i, IsometricAction 𝕜 G (A i))

abbrev sumAction : IsometricAction 𝕜 G ↥D := c0CoefficientAction α

instance sum_preservesStar [∀ i, (α i).PreservesStar] : (sumAction α).PreservesStar where
  map_star g x := Subtype.ext (lp.ext (funext fun i =>
    IsometricAction.PreservesStar.map_star (α := α i) g (x.val i)))

def algebra : GAlgebra.{u} 𝕜 G := by
  letI : NormedSpace ℝ ↥D := NormedSpace.restrictScalars ℝ 𝕜 ↥D
  exact {
    carrier := D
    cstarRing := ⟨fun x => CStarRing.norm_mul_self_le x.val⟩
    complete := inferInstanceAs (CompleteSpace ↥C)
    realTower := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
    realScalarTower := ⟨fun r x y => smul_mul_assoc (algebraMap ℝ 𝕜 r) x y⟩
    realSMulCommClass := ⟨fun r x y => smul_comm (algebraMap ℝ 𝕜 r) x y⟩
    action := sumAction α }

variable [TopologicalSpace G] [Countable ι] (X : ι → Obj.{u} 𝕜 G)

def obj : Obj.{u} 𝕜 G where
  alg := algebra (fun i => (X i).alg.action)
  admissible := ⟨sum_preservesStar _, coefficients_isCStar (fun i => (X i).admissible.2.1),
    separable (𝕜 := 𝕜) (A := fun i => (X i).alg.carrier)⟩
  continuous := c0CoefficientAction_stronglyContinuous _

def ιHom (i : ι) : EquivHom (X i) (obj X) where
  toHom := insertion (𝕜 := 𝕜) (A := fun j => (X j).alg.carrier) i
  equivariant := c0CoefficientInsert_equivariant (fun j => (X j).alg.action) i

def πHom (i : ι) : EquivHom (obj X) (X i) where
  toHom := evaluation (𝕜 := 𝕜) (A := fun j => (X j).alg.carrier) i
  equivariant := c0CoefficientEval_equivariant (fun j => (X j).alg.action) i

end Bost.KK.Coproduct
