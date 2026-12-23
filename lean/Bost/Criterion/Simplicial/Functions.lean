module

public import Bost.Criterion.Haar.TopStage
public import Bost.MeyerNest.KKCone.Basic
public import Bost.KK.Orbit.InducedSpace
public import Bost.KK.Orbit.InductionData
public import Bost.KK.BottProductSections

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Set Topology
open scoped ZeroAtInfty Classical

namespace Bost.Simplicial

open KK Statement Analytic LocallyCompact Criterion.Haar KK.Orbit

universe u v

section Functions

variable (𝕜 : Type) [RCLike 𝕜] {H : Type v} [Group H] [TopologicalSpace H]
  [IsTopologicalGroup H] [LocallyCompactSpace H]

def c0Obj (Y : Type u) [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y]
    [SecondCountableTopology Y] [MulAction H Y] [ContinuousSMul H Y] : Obj.{u} 𝕜 H where
  alg := { carrier := C₀(Y,𝕜)
           action := zeroAtInftyAction (𝕜 := 𝕜) (G := H) (X := Y) (A := 𝕜) }
  admissible := ⟨⟨fun _ _ => ZeroAtInftyContinuousMap.ext fun _ => rfl⟩,
    Suspension.isCStar_c0 (scalar_isCStar 𝕜),inferInstanceAs (SeparableSpace C₀(Y,𝕜))⟩
  continuous := inferInstanceAs
    (zeroAtInftyAction (𝕜 := 𝕜) (G := H) (X := Y) (A := 𝕜)).StronglyContinuous

variable {Y Z : Type u} [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y]
  [SecondCountableTopology Y] [MulAction H Y] [ContinuousSMul H Y] [TopologicalSpace Z] [T2Space Z]
  [LocallyCompactSpace Z] [SecondCountableTopology Z] [MulAction H Z] [ContinuousSMul H Z]

def c0Pull (f : Y → Z) (hf : IsClosedEmbedding f) (he : ∀ (h : H) y, f (h • y) = h • f y) :
    EquivHom (c0Obj 𝕜 (H := H) Z) (c0Obj 𝕜 (H := H) Y) where
  toHom :=
    { toFun := fun φ : C₀(Z,𝕜) => φ.comp ⟨⟨f,hf.continuous⟩,hf.tendsto_cocompact⟩
      map_smul' := fun _ _ => ZeroAtInftyContinuousMap.ext fun _ => rfl
      map_zero' := ZeroAtInftyContinuousMap.ext fun _ => rfl
      map_add' := fun _ _ => ZeroAtInftyContinuousMap.ext fun _ => rfl
      map_mul' := fun _ _ => ZeroAtInftyContinuousMap.ext fun _ => rfl
      map_star' := fun _ => ZeroAtInftyContinuousMap.ext fun _ => rfl }
  equivariant g φ := ZeroAtInftyContinuousMap.ext fun y => by
    change (show C₀(Z,𝕜) from φ) (g⁻¹ • f y) = (show C₀(Z,𝕜) from φ) (f (g⁻¹ • y))
    rw [he]

def CubeProduct (n : ℕ) (Y : Type u) := openCube n × Y

instance (n : ℕ) : TopologicalSpace (CubeProduct n Y) :=
  inferInstanceAs (TopologicalSpace (openCube n × Y))

instance (n : ℕ) : T2Space (CubeProduct n Y) := inferInstanceAs (T2Space (openCube n × Y))

instance (n : ℕ) : LocallyCompactSpace (CubeProduct n Y) :=
  inferInstanceAs (LocallyCompactSpace (openCube n × Y))

instance (n : ℕ) : SecondCountableTopology (CubeProduct n Y) :=
  inferInstanceAs (SecondCountableTopology (openCube n × Y))

omit [IsTopologicalGroup H] [LocallyCompactSpace H] [TopologicalSpace H] [TopologicalSpace Y]
  [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y] [ContinuousSMul H Y] in
instance (n : ℕ) : MulAction H (CubeProduct n Y) where
  smul h p := (p.1,h • p.2)
  one_smul p := Prod.ext rfl (one_smul H p.2)
  mul_smul g h p := Prod.ext rfl (mul_smul g h p.2)

instance (n : ℕ) : ContinuousSMul H (CubeProduct n Y) where
  continuous_smul := (continuous_fst.comp continuous_snd :
    Continuous fun q : H × (openCube n × Y) => q.2.1).prodMk
      (continuous_fst.smul (continuous_snd.comp continuous_snd))

def cubeFunctions (n : ℕ) :
    EquivHom (c0Obj 𝕜 (H := H) (CubeProduct n Y)) ((c0Obj 𝕜 (H := H) Y).suspN n) :=
  letI := metrizableSpaceMetric Y
  { toHom :=
      { toFun := fun f : C₀(openCube n × Y,𝕜) => BottCube.curryC0 f
        map_smul' := fun _ _ => ZeroAtInftyContinuousMap.ext fun _ =>
          ZeroAtInftyContinuousMap.ext fun _ => rfl
        map_zero' := ZeroAtInftyContinuousMap.ext fun _ =>
          ZeroAtInftyContinuousMap.ext fun _ => rfl
        map_add' := fun _ _ => ZeroAtInftyContinuousMap.ext fun _ =>
          ZeroAtInftyContinuousMap.ext fun _ => rfl
        map_mul' := fun _ _ => ZeroAtInftyContinuousMap.ext fun _ =>
          ZeroAtInftyContinuousMap.ext fun _ => rfl
        map_star' := fun _ => ZeroAtInftyContinuousMap.ext fun _ =>
          ZeroAtInftyContinuousMap.ext fun _ => rfl }
    equivariant := fun _ _ => ZeroAtInftyContinuousMap.ext fun _ =>
      ZeroAtInftyContinuousMap.ext fun _ => rfl }

theorem cubeFunctions_bijective (n : ℕ) :
    Function.Bijective (cubeFunctions 𝕜 (H := H) (Y := Y) n).toHom := by
  let := metrizableSpaceMetric Y
  exact (BottCube.curryEquiv (𝕜 := 𝕜) (X := openCube n) (Y := Y) (V := 𝕜)).bijective

end Functions

section Induced

variable (𝕜 : Type) [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  (U : OpenSubgroup G)

abbrev Induce (Y : Type u) := InducedSpace U (representatives U) (representatives_smul U) Y

variable {Y Z : Type u} [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y]
  [SecondCountableTopology Y] [MulAction U Y] [ContinuousSMul U Y]
  [TopologicalSpace Z] [T2Space Z] [LocallyCompactSpace Z] [SecondCountableTopology Z]
  [MulAction U Z] [ContinuousSMul U Z]

def inducedFunctions :
    EquivHom (c0Obj 𝕜 (H := G) (Induce U Y)) (indObj U (c0Obj 𝕜 (H := U) Y)) where
  toHom := inducedSpaceCurry U (representatives U) (representatives_smul U)
  equivariant g f :=
    inducedSpaceCurry_equivariant U (representatives U) (representatives_smul U) g f

omit [T2Space G] in
theorem inducedFunctions_bijective :
    Function.Bijective (inducedFunctions 𝕜 U (Y := Y)).toHom := by
  refine ⟨fun a b h => ?_,fun b => ?_⟩
  · refine ZeroAtInftyContinuousMap.ext fun p => ?_
    exact DFunLike.congr_fun (DFunLike.congr_fun
      (F := C₀(Cosets U,C₀(Y,𝕜))) h p.1) p.2
  · refine ⟨uncurryC0Discrete (show C₀(Cosets U,C₀(Y,𝕜)) from b),?_⟩
    exact ZeroAtInftyContinuousMap.ext (β := C₀(Y,𝕜)) fun _ =>
      ZeroAtInftyContinuousMap.ext fun _ => rfl

def induceMap (n : ℕ) (j : Y → Z) (p : Induce U (CubeProduct n Y)) : Induce U (CubeProduct n Z) :=
  (p.1,(p.2.1,j p.2.2))

omit [LocallyCompactSpace G] [T2Space G] [T2Space Y] [LocallyCompactSpace Y]
  [SecondCountableTopology Y] [MulAction U Y] [ContinuousSMul U Y] [T2Space Z]
  [LocallyCompactSpace Z] [SecondCountableTopology Z] [MulAction U Z] [ContinuousSMul U Z] in
theorem isClosedEmbedding_induceMap (n : ℕ) {j : Y → Z} (hj : IsClosedEmbedding j) :
    IsClosedEmbedding (induceMap U n j) :=
  (IsClosedEmbedding.id (X := Cosets U)).prodMap
    ((IsClosedEmbedding.id (X := openCube n)).prodMap hj)

omit [LocallyCompactSpace G] [T2Space G] [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y]
  [SecondCountableTopology Y] [ContinuousSMul U Y] [TopologicalSpace Z] [T2Space Z]
  [LocallyCompactSpace Z] [SecondCountableTopology Z] [ContinuousSMul U Z] in
theorem induceMap_smul (n : ℕ) {j : Y → Z} (he : ∀ (h : U) y, j (h • y) = h • j y) (g : G)
    (p : Induce U (CubeProduct n Y)) : induceMap U n j (g • p) = g • induceMap U n j p :=
  Prod.ext rfl (Prod.ext rfl (he _ _))

end Induced

end Bost.Simplicial
