module

public import Bost.Amenable.Asymptotic.Rho
public import Bost.Amenable.Asymptotic.MatrixFamily
public import Bost.Amenable.Asymptotic.RhoProjection

@[expose] public section

noncomputable section
open Set Filter Topology TopologicalSpace ContinuousLinearMap
open scoped ZeroAtInfty BoundedContinuousFunction unitInterval

namespace Bost.Asymptotic

open Analytic Statement KK KK.Group Criterion.Universal

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G]

def unitSectionHomTwo : C₀(openCube 1, C₀(openCube 1, ℂ)) →⋆ₙₐ[ℂ]
    (Obj.unit (G := G) : Obj.{u} ℂ G).susp.susp.alg.carrier where
  toFun h := (⟨⟨fun y => unitSectionHom.{u} (G := G) (h y),
      (continuous_unitSectionHom (G := G)).comp h.continuous⟩,
    (show Tendsto (unitSectionHom.{u} (G := G)) (𝓝 0) (𝓝 0) by
      simpa only [map_zero] using (continuous_unitSectionHom.{u} (G := G)).tendsto 0).comp
        h.zero_at_infty'⟩ :
      C₀(openCube 1, (Obj.unit (G := G) : Obj.{u} ℂ G).susp.alg.carrier))
  map_smul' c h := ZeroAtInftyContinuousMap.ext fun y =>
    map_smul (unitSectionHom.{u} (G := G)) c (h y)
  map_zero' := ZeroAtInftyContinuousMap.ext fun _ => map_zero (unitSectionHom.{u} (G := G))
  map_add' h k := ZeroAtInftyContinuousMap.ext fun y =>
    map_add (unitSectionHom.{u} (G := G)) (h y) (k y)
  map_mul' h k := ZeroAtInftyContinuousMap.ext fun y =>
    map_mul (unitSectionHom.{u} (G := G)) (h y) (k y)
  map_star' h := ZeroAtInftyContinuousMap.ext fun y =>
    map_star (unitSectionHom.{u} (G := G)) (h y)

theorem continuous_unitSectionHomTwo : Continuous (unitSectionHomTwo.{u} (G := G)) :=
  AddMonoidHomClass.continuous_of_bound (unitSectionHomTwo.{u} (G := G)) 1 fun h => by
    rw [one_mul]
    refine (BoundedContinuousFunction.norm_le (norm_nonneg h)).mpr fun y => ?_
    refine le_trans ?_ (h.toBCF.norm_coe_le_norm y)
    exact (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr fun x =>
      (h y).toBCF.norm_coe_le_norm x

theorem unitSectionHomTwo_equivariant (g : G) (h : C₀(openCube 1, C₀(openCube 1, ℂ))) :
    unitSectionHomTwo.{u} (G := G) ((IsometricAction.trivial : IsometricAction ℂ G _) g h) =
      (Obj.unit (G := G) : Obj.{u} ℂ G).susp.susp.alg.action g (unitSectionHomTwo h) :=
  ZeroAtInftyContinuousMap.ext fun _ => ZeroAtInftyContinuousMap.ext fun _ => rfl

section Two

variable {B : Obj.{u} ℂ G} (c : ModuleCycle (Obj.unit (G := G) : Obj.{u} ℂ G).susp.susp B)

local instance : Fact (IsCStar ℂ B.alg.carrier) := ⟨B.admissible.2.1⟩

local notation "M" => c.target.module.hilbert
local notation "D" => sumModule c.target.module.hilbert c.target.module.hilbert

def rhoMorphismTwo : AsymptoticMorphism
    (IsometricAction.trivial : IsometricAction ℂ G C₀(openCube 1, C₀(openCube 1, ℂ)))
    c.target.compacts.alg.action :=
  c.morphism.precomp unitSectionHomTwo IsometricAction.trivial continuous_unitSectionHomTwo
    unitSectionHomTwo_equivariant

def rhoEntry (a : C₀(openCube 1, C₀(openCube 1, ℂ))) :
    openCube 1 →ᵇ (M).adjointable :=
  c.target.inclusionFamily (rhoElem (rhoMorphismTwo c) a)

def rhoProjection (en : Fin 2 → Fin 2 → Susp 1 (Susp 1 ℂ)) : openCube 1 →ᵇ (D).adjointable :=
  matrixFamily c.target (rhoEntry c (en 0 0)) (rhoEntry c (en 0 1))
    (rhoEntry c (en 1 0)) (1 + rhoEntry c (en 1 1))

theorem rhoProjection_apply (en : Fin 2 → Fin 2 → Susp 1 (Susp 1 ℂ)) (x : openCube 1) :
    rhoProjection c en x = matrixOp c.target (rhoEntry c (en 0 0) x)
      (rhoEntry c (en 0 1) x) (rhoEntry c (en 1 0) x)
      (1 + rhoEntry c (en 1 1) x) := rfl

theorem rhoEntry_mem (a : C₀(openCube 1, C₀(openCube 1, ℂ))) (x : openCube 1) :
    (rhoEntry c a x).val ∈ (M).compactOperators :=
  c.target.inclusionFamily_mem _ x

theorem translate_rhoEntry_sub (g : G) (a : C₀(openCube 1, C₀(openCube 1, ℂ)))
    (x : openCube 1) :
    c.target.module.translate g (rhoEntry c a x) - rhoEntry c a x =
      c.target.compactsInclusion (c.target.compacts.alg.action g
        (rhoElem (rhoMorphismTwo c) a x) - rhoElem (rhoMorphismTwo c) a x) := by
  change multiplierAction c.target.module g
    (c.target.compactsInclusion (rhoElem (rhoMorphismTwo c) a x)) -
    c.target.compactsInclusion (rhoElem (rhoMorphismTwo c) a x) = _
  rw [map_sub, c.target.compactsInclusion_equivariant]

theorem tendsto_translate_rhoEntry (g : G) (a : C₀(openCube 1, C₀(openCube 1, ℂ))) :
    Tendsto (fun x => c.target.module.translate g (rhoEntry c a x) - rhoEntry c a x)
      (cocompact (openCube 1)) (𝓝 0) := by
  simp only [translate_rhoEntry_sub]
  exact c.target.tendsto_compactsInclusion
    (tendsto_rhoElem_translate (rhoMorphismTwo c) a (fun _ => rfl) g)

theorem translate_rhoEntry_mem (g : G) (a : C₀(openCube 1, C₀(openCube 1, ℂ)))
    (x : openCube 1) :
    (c.target.module.translate g (rhoEntry c a x) - rhoEntry c a x).val ∈
      (M).compactOperators := by
  rw [translate_rhoEntry_sub]
  exact c.target.compactsInclusion_mem _

theorem continuous_translateFamily_rhoEntry (a : C₀(openCube 1, C₀(openCube 1, ℂ))) :
    Continuous fun g : G => translateFamily c.target g (rhoEntry c a) := by
  have h (g : G) : translateFamily c.target g (rhoEntry c a) =
      c.target.inclusionFamily (BoundedContinuousFunction.ofNormedAddCommGroup
        (fun x => c.target.compacts.alg.action g (rhoElem (rhoMorphismTwo c) a x))
        ((AddMonoidHomClass.isometry_of_norm (c.target.compacts.alg.action g)
          (c.target.compacts.alg.action.norm_toMonoidHom g)).continuous.comp
            (rhoElem (rhoMorphismTwo c) a).continuous)
        ‖rhoElem (rhoMorphismTwo c) a‖
        (fun x => (c.target.compacts.alg.action.norm_toMonoidHom g _).trans_le
          ((rhoElem (rhoMorphismTwo c) a).norm_coe_le_norm x))) :=
    BoundedContinuousFunction.ext fun _ => rfl
  simp only [h]
  exact c.target.continuous_translate_inclusionFamily
    (continuous_rhoElem_translate (rhoMorphismTwo c) a)

theorem tendsto_rhoEntry_adjoint {en : Fin 2 → Fin 2 → Susp 1 (Susp 1 ℂ)} (hh : ProjectionEntries en) (i j : Fin 2) :
    Tendsto (fun x => star (rhoEntry c (en i j) x) - rhoEntry c (en j i) x)
      (cocompact (openCube 1)) (𝓝 0) := by
  have e (x : openCube 1) :
      star (rhoEntry c (en i j) x) - rhoEntry c (en j i) x =
        c.target.compactsInclusion (star (rhoMatrix (rhoMorphismTwo c) en i j x) -
          rhoMatrix (rhoMorphismTwo c) en j i x) := by
    rw [map_sub, map_star]
    rfl
  simp only [e]
  exact c.target.tendsto_compactsInclusion (tendsto_rhoMatrix_adjoint (rhoMorphismTwo c) hh i j)

theorem tendsto_rhoProjection_adjoint {en : Fin 2 → Fin 2 → Susp 1 (Susp 1 ℂ)} (hh : ProjectionEntries en) :
    Tendsto (fun x => star (rhoProjection c en x) - rhoProjection c en x)
      (cocompact (openCube 1)) (𝓝 0) := by
  have e (x : openCube 1) : star (rhoProjection c en x) - rhoProjection c en x =
      matrixOp c.target
        (star (rhoEntry c (en 0 0) x) - rhoEntry c (en 0 0) x)
        (star (rhoEntry c (en 1 0) x) - rhoEntry c (en 0 1) x)
        (star (rhoEntry c (en 0 1) x) - rhoEntry c (en 1 0) x)
        (star (rhoEntry c (en 1 1) x) - rhoEntry c (en 1 1) x) := by
    rw [rhoProjection_apply, matrixOp_star, matrixOp_sub, star_add, star_one,
      add_sub_add_left_eq_sub]
  simp only [e]
  exact tendsto_matrixOp c.target (tendsto_rhoEntry_adjoint c hh 0 0)
    (tendsto_rhoEntry_adjoint c hh 1 0) (tendsto_rhoEntry_adjoint c hh 0 1)
    (tendsto_rhoEntry_adjoint c hh 1 1)

theorem rhoProjection_square_sub (en : Fin 2 → Fin 2 → Susp 1 (Susp 1 ℂ)) (x : openCube 1) :
    rhoProjection c en x * rhoProjection c en x - rhoProjection c en x =
      matrixOp c.target
        (rhoEntry c (en 0 0) x * rhoEntry c (en 0 0) x +
          rhoEntry c (en 0 1) x * rhoEntry c (en 1 0) x -
          rhoEntry c (en 0 0) x)
        (rhoEntry c (en 0 0) x * rhoEntry c (en 0 1) x +
          rhoEntry c (en 0 1) x * rhoEntry c (en 1 1) x)
        (rhoEntry c (en 1 0) x * rhoEntry c (en 0 0) x +
          rhoEntry c (en 1 1) x * rhoEntry c (en 1 0) x)
        (rhoEntry c (en 1 0) x * rhoEntry c (en 0 1) x +
          rhoEntry c (en 1 1) x * rhoEntry c (en 1 1) x +
          rhoEntry c (en 1 1) x) := by
  rw [rhoProjection_apply, matrixOp_mul, matrixOp_sub]
  congr 1 <;> noncomm_ring

theorem tendsto_rhoEntry_idempotent {en : Fin 2 → Fin 2 → Susp 1 (Susp 1 ℂ)} (hh : ProjectionEntries en) (i j : Fin 2) :
    Tendsto (fun x => rhoEntry c (en i 0) x * rhoEntry c (en 0 j) x +
      rhoEntry c (en i 1) x * rhoEntry c (en 1 j) x +
      (if i = 1 then rhoEntry c (en i j) x else 0) +
      (if j = 1 then rhoEntry c (en i j) x else 0) - rhoEntry c (en i j) x)
      (cocompact (openCube 1)) (𝓝 0) := by
  have e (x : openCube 1) : rhoEntry c (en i 0) x * rhoEntry c (en 0 j) x +
      rhoEntry c (en i 1) x * rhoEntry c (en 1 j) x +
      (if i = 1 then rhoEntry c (en i j) x else 0) +
      (if j = 1 then rhoEntry c (en i j) x else 0) - rhoEntry c (en i j) x =
        c.target.compactsInclusion
          (rhoMatrix (rhoMorphismTwo c) en i 0 x * rhoMatrix (rhoMorphismTwo c) en 0 j x +
            rhoMatrix (rhoMorphismTwo c) en i 1 x * rhoMatrix (rhoMorphismTwo c) en 1 j x +
            (if i = 1 then rhoMatrix (rhoMorphismTwo c) en i j x else 0) +
            (if j = 1 then rhoMatrix (rhoMorphismTwo c) en i j x else 0) -
            rhoMatrix (rhoMorphismTwo c) en i j x) := by
    split_ifs <;> simp only [map_sub, map_add, map_mul, map_zero] <;> rfl
  simp only [e]
  exact c.target.tendsto_compactsInclusion (tendsto_rhoMatrix_idempotent (rhoMorphismTwo c) hh i j)

theorem tendsto_rhoProjection_square {en : Fin 2 → Fin 2 → Susp 1 (Susp 1 ℂ)} (hh : ProjectionEntries en) :
    Tendsto (fun x => rhoProjection c en x * rhoProjection c en x - rhoProjection c en x)
      (cocompact (openCube 1)) (𝓝 0) := by
  simp only [rhoProjection_square_sub]
  refine tendsto_matrixOp c.target ?_ ?_ ?_ ?_
  · refine (tendsto_rhoEntry_idempotent c hh 0 0).congr fun x => ?_
    rw [ite_eq_right (by decide), add_zero, add_zero]
  · refine (tendsto_rhoEntry_idempotent c hh 0 1).congr fun x => ?_
    rw [ite_eq_right (by decide), ite_eq_left rfl, add_zero, add_sub_cancel_right]
  · refine (tendsto_rhoEntry_idempotent c hh 1 0).congr fun x => ?_
    rw [ite_eq_left rfl, ite_eq_right (by decide), add_zero, add_sub_cancel_right]
  · refine (tendsto_rhoEntry_idempotent c hh 1 1).congr fun x => ?_
    rw [ite_eq_left rfl, add_sub_cancel_right]

end Two

end Bost.Asymptotic
