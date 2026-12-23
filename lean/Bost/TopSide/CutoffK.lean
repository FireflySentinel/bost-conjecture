module

public import Bost.TopSide.Cocompact
public import Bost.TopSide.CutoffHomotopy
public import Bost.Analytic.IdempotentKZero

@[expose] public section

noncomputable section
open scoped ZeroAtInfty
open Set MeasureTheory MeasureTheory.Measure Topology
open Bost.Analytic Bost.LocallyCompact Bost.TopK

namespace Bost.TopSide

variable {G Y Z : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [TopologicalSpace Y] [T2Space Y]
  [MulAction G Y] [ProperSMul G Y] [TopologicalSpace Z] [T2Space Z]
  [MulAction G Z] [ProperSMul G Z]
variable {μ : Measure G} [IsHaarMeasure μ]

def CutoffAlgebra (𝕜 : Type) [RCLike 𝕜] (Y : Type*) [TopologicalSpace Y] [T2Space Y]
    [MulAction G Y] [ProperSMul G Y] (μ : Measure G) : Type _ :=
  HaarCrossedProduct (zeroAtInftyAction (𝕜 := 𝕜) (G := G) (X := Y) (A := 𝕜)) μ

section CutoffAlgebra

variable (𝕜 : Type) [RCLike 𝕜]
local notation "L" => HaarCrossedProduct (zeroAtInftyAction (𝕜 := 𝕜) (G := G) (X := Y) (A := 𝕜)) μ

instance : NonUnitalNormedRing (CutoffAlgebra 𝕜 Y μ) := inferInstanceAs (NonUnitalNormedRing L)
instance : NormedSpace 𝕜 (CutoffAlgebra 𝕜 Y μ) := inferInstanceAs (NormedSpace 𝕜 L)
instance : IsScalarTower 𝕜 (CutoffAlgebra 𝕜 Y μ) (CutoffAlgebra 𝕜 Y μ) :=
  inferInstanceAs (IsScalarTower 𝕜 L L)
instance : SMulCommClass 𝕜 (CutoffAlgebra 𝕜 Y μ) (CutoffAlgebra 𝕜 Y μ) :=
  inferInstanceAs (SMulCommClass 𝕜 L L)

end CutoffAlgebra

variable (𝕜 : Type) [RCLike 𝕜] [BottData 𝕜] [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)]

namespace Cutoff

variable (c d : Cutoff μ Y)

def kClass (s : ℝ) : NonUnitalK 𝕜 (I := CutoffAlgebra 𝕜 Y μ) 0 :=
  idealIdempotentKZero (𝕜 := 𝕜) (A := CutoffAlgebra 𝕜 Y μ) (c.projection 𝕜 s)
    (c.projection_idempotent 𝕜 s)

theorem kClass_exponent (s s' : ℝ) : c.kClass 𝕜 s = c.kClass 𝕜 s' := by
  have hv : Continuous fun t : Set.Icc (0 : ℝ) 1 => (1 - t.val) * s + t.val * s' :=
    ((continuous_const.sub continuous_subtype_val).mul continuous_const).add
      (continuous_subtype_val.mul continuous_const)
  exact idealIdempotentKZero_parameter_path (𝕜 := 𝕜) (A := CutoffAlgebra 𝕜 Y μ)
    (fun r => (c.projection 𝕜 r : CutoffAlgebra 𝕜 Y μ))
    (fun r => c.projection_idempotent 𝕜 r) (fun t => (1 - t.val) * s + t.val * s')
    ((c.continuous_projection 𝕜).comp hv) (by simp) (by simp)

theorem kClass_eq (s : ℝ) : c.kClass 𝕜 s = d.kClass 𝕜 s :=
  idealIdempotentKZero_parameter_path (𝕜 := 𝕜) (A := CutoffAlgebra 𝕜 Y μ) (T := Cutoff μ Y)
    (a := c) (b := d) (fun u => (u.projection 𝕜 s : CutoffAlgebra 𝕜 Y μ)) (fun u => u.projection_idempotent 𝕜 s) (c.blend d)
    (c.continuous_blend_projection d 𝕜 s) (c.blend_zero d) (c.blend_one d)

theorem kClass_eq_of_exponent (s s' : ℝ) : c.kClass 𝕜 s = d.kClass 𝕜 s' :=
  (c.kClass_eq 𝕜 d s).trans (d.kClass_exponent 𝕜 s s')

theorem restrictHom_kClass {e : Z → Y} (he : IsClosedEmbedding e)
    (hG : ∀ (g : G) (z : Z), e (g • z) = g • e z) (s : ℝ) :
    nonUnitalKComparisonMap (𝕜 := 𝕜) (E := CutoffAlgebra 𝕜 Y μ) (R := CutoffAlgebra 𝕜 Z μ)
      (restrictHom (μ := μ) he hG 𝕜)
      (continuous_restrictHom he hG 𝕜) 0 (c.kClass 𝕜 s) = (c.restrict he hG).kClass 𝕜 s :=
  map_idealIdempotentKZero_eq (𝕜 := 𝕜) (A := CutoffAlgebra 𝕜 Y μ) (D := CutoffAlgebra 𝕜 Z μ)
    (restrictHom (μ := μ) he hG 𝕜)
    (continuous_restrictHom he hG 𝕜) (c.projection 𝕜 s) (c.projection_idempotent 𝕜 s)
    ((c.restrict he hG).projection 𝕜 s) ((c.restrict he hG).projection_idempotent 𝕜 s)
    (c.restrictHom_projection he hG 𝕜 s)

end Cutoff

end Bost.TopSide

namespace Bost.Statement.CocompactSubspace

open Bost.TopSide

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G]
  [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [IsHaarMeasure μ]
  (𝕜 : Type) [RCLike 𝕜] [BottData 𝕜] [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)]

variable {X : Type*} [TopologicalSpace X] [T2Space X] [MulAction G X] [ProperSMul G X]
  [LocallyCompactSpace X] [FirstCountableTopology X]
variable (μ) in
def cutoffClass (Y : CocompactSubspace G X) : NonUnitalK 𝕜 (I := CutoffAlgebra 𝕜 Y μ) 0 :=
  (Classical.choice (Y.exists_cutoff μ)).kClass 𝕜 (-1/2)

theorem cutoffClass_eq (Y : CocompactSubspace G X) (c : Cutoff μ Y) (s : ℝ) :
    cutoffClass μ 𝕜 Y = c.kClass 𝕜 s :=
  Cutoff.kClass_eq_of_exponent 𝕜 _ c _ _

theorem restrictHom_cutoffClass {Y W : CocompactSubspace G X} (h : Y ≤ W) :
    nonUnitalKComparisonMap (𝕜 := 𝕜) (E := CutoffAlgebra 𝕜 W μ) (R := CutoffAlgebra 𝕜 Y μ)
      (Cutoff.restrictHom (μ := μ) (isClosedEmbedding_restrict h) (restrict_smul h) 𝕜)
      (Cutoff.continuous_restrictHom _ _ 𝕜) 0 (cutoffClass μ 𝕜 W) = cutoffClass μ 𝕜 Y := by
  rw [cutoffClass, Cutoff.restrictHom_kClass, cutoffClass_eq]

end Bost.Statement.CocompactSubspace
