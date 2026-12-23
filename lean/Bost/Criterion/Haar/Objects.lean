module

public import Bost.KK.Category
public import Bost.KK.SuspensionAlgebra
public import Bost.Statement.Assembly
public import Bost.TopSide.Cocompact

@[expose] public noncomputable section
open CategoryTheory MeasureTheory MeasureTheory.Measure
open scoped Classical

namespace Bost.Criterion.Haar

open KK Statement Analytic LocallyCompact LocallyCompact.HaarCrossedProduct

universe u v w

open scoped ZeroAtInfty
open TopologicalSpace

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]

theorem scalar_isCStar (𝕜 : Type) [RCLike 𝕜] : IsCStar 𝕜 𝕜 := by
  apply RealCStar.isCStar_iff_quasi.mpr
  intro a
  have hn : 1 + star a * a ≠ 0 := by
    rw [RCLike.star_def,RCLike.conj_mul,← RCLike.ofReal_pow,← RCLike.ofReal_one (K := 𝕜),
      ← RCLike.ofReal_add]
    exact RCLike.ofReal_ne_zero.mpr (by positivity)
  refine ⟨-(star a * a) / (1 + star a * a), ?_, ?_⟩ <;> field_simp <;> ring

omit [TopologicalSpace G] in
theorem admissible_susp {B : GAlgebra.{u} 𝕜 G} (hB : B.Admissible) (m : ℕ) :
    (B.susp m).Admissible := by
  have := hB.1
  have := hB.2.2
  have := UniformSpace.secondCountable_of_separable B.carrier
  exact ⟨GAlgebra.susp_preservesStar B m, Suspension.isCStar_c0 hB.2.1,
    inferInstanceAs (SeparableSpace C₀(openCube m, B.carrier))⟩

def suspObj (B : Obj.{u} 𝕜 G) (m : ℕ) : Obj.{u} 𝕜 G where
  alg := B.alg.susp m
  admissible := admissible_susp B.admissible m
  continuous := Suspension.stronglyContinuous_suspensionAction B.alg.action m

variable [IsTopologicalGroup G] [LocallyCompactSpace G]
  {X : Type u} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [SecondCountableTopology X] [MulAction G X] [ContinuousSMul G X]

def spaceObj (𝕜 : Type) [RCLike 𝕜] (Y : CocompactSubspace G X) : Obj.{u} 𝕜 G where
  alg := functionAlgebra 𝕜 Y
  admissible := ⟨functionAlgebra_preservesStar Y, Suspension.isCStar_c0 (scalar_isCStar 𝕜),
    inferInstanceAs (SeparableSpace C₀(Y, 𝕜))⟩

def restrict {Y W : CocompactSubspace G X} (h : Y ≤ W) :
    EquivHom (spaceObj 𝕜 W) (spaceObj 𝕜 Y) where
  toHom := restrictHom h
  equivariant := restrictHom_equivariant h

end Bost.Criterion.Haar
