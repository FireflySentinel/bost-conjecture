module

public import Bost.Amenable.Asymptotic.EndpointSymbol
public import Bost.Amenable.Asymptotic.ContinuousElements

@[expose] public section

noncomputable section
open Set Filter Topology TopologicalSpace
open scoped ZeroAtInfty

namespace Bost.Asymptotic

open Analytic Statement KK Criterion.Universal

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] {D : Type*} [CStarAlgebra D] (m P Q : D)

theorem continuous_endpointSymbol (hm : IsSelfAdjoint (1 - m)) :
    Continuous fun x : Susp 1 (Obj.unit (G := G) : Obj.{u} ℂ G).alg.carrier =>
      endpointSymbol m P Q x := by
  have : IsStarNormal (1 - m) := hm.isStarNormal
  refine (LipschitzWith.of_dist_le_mul (K := ‖P * Q‖₊) fun x y => ?_).continuous
  rw [dist_eq_norm, dist_eq_norm, coe_nnnorm, mul_comm ‖P * Q‖]
  change ‖cfc (extendZero cubeCoordinate (unitSymbol x)) (1 - m) * (P * Q) -
    cfc (extendZero cubeCoordinate (unitSymbol y)) (1 - m) * (P * Q)‖ ≤ _
  rw [← sub_mul, ← cfc_sub _ _ (1 - m) (continuous_extendZero_unitSymbol x).continuousOn
    (continuous_extendZero_unitSymbol y).continuousOn]
  refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  refine norm_cfc_le (norm_nonneg _) fun z _ => ?_
  have h (w : Susp 1 (Obj.unit (G := G) : Obj.{u} ℂ G).alg.carrier) (p : openCube 1) :
      ‖unitSymbol w p‖ ≤ ‖w‖ := by
    refine (NonUnitalStarAlgHom.norm_apply_le (Obj.unitDown.{u} (G := G)) _).trans ?_
    exact w.toBCF.norm_coe_le_norm p
  have e : extendZero cubeCoordinate (unitSymbol (x - y)) z =
      extendZero cubeCoordinate (unitSymbol x) z -
        extendZero cubeCoordinate (unitSymbol y) z := by
    rw [map_sub]
    exact extendZero_cases (P := fun a b c => c = a - b) cubeCoordinate (unitSymbol x)
      (unitSymbol y) (unitSymbol x - unitSymbol y) (fun _ => rfl) (sub_zero 0).symm
      isOpenEmbedding_cubeCoordinate.injective z
  rw [← e]
  exact extendZero_cases (P := fun a _ _ => ‖a‖ ≤ ‖x - y‖) cubeCoordinate (unitSymbol (x - y))
    (unitSymbol (x - y)) (unitSymbol (x - y)) (fun p => h (x - y) p)
    (by rw [norm_zero]; exact norm_nonneg _) isOpenEmbedding_cubeCoordinate.injective z

theorem endpointSymbol_mem_contElems (αD : IsometricAction ℂ G D) [αD.PreservesStar]
    (hm : IsSelfAdjoint (1 - m)) (h : 1 - m ∈ contElems αD) (hPQ : P * Q ∈ contElems αD)
    (x : Susp 1 (Obj.unit (G := G) : Obj.{u} ℂ G).alg.carrier) :
    endpointSymbol m P Q x ∈ contElems αD := by
  have : IsStarNormal (1 - m) := hm.isStarNormal
  have : IsClosed (contElems αD : Set D) := isClosed_contElems αD
  exact mul_mem (StarAlgebra.elemental.le_of_mem this h (cfc_mem_elemental _ _)) hPQ

end Bost.Asymptotic
