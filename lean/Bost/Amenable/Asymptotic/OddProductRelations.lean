module

public import Bost.Amenable.Asymptotic.OddProductSelection
public import Bost.Amenable.Asymptotic.OddProductCalkin
public import Bost.Amenable.Asymptotic.OddProductAlgebra
public import Bost.Amenable.Asymptotic.OddProductSlots

@[expose] public section

noncomputable section
open Set Filter Topology TopologicalSpace ContinuousLinearMap
open scoped ZeroAtInfty BoundedContinuousFunction CStarAlgebra

namespace Bost.Asymptotic

open Analytic Statement KK KK.Group Criterion.Universal Amenable.HigsonKasparov.OddSuspension
  OAI.Pureness

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] {A B : Obj.{u} ℂ G} (E : HilbertObj B)
  (π : A.alg.carrier →⋆ₙₐ[ℂ] E.module.hilbert.adjointable)

local instance oddRelationsCoefficient : Fact (IsCStar ℂ B.alg.carrier) := ⟨B.admissible.2.1⟩

local notation "D" => E.module.hilbert.adjointable
local notation "W" => E.suspension.suspension.module.hilbert.adjointable

theorem biHom_commute_of_scalar (V : SquareField E) (c : openCube 1 → openCube 1 → ℂ)
    (hV : ∀ s r, V s r = c s r • 1) (Z : W) : Commute (biHom E V) Z := by
  have hval (w : (squareModule E).V) (s r : openCube 1) :
      squareValue E ((biHom E V).val w) s r = c s r • squareValue E w s r :=
    congrArg (fun T : D => T.val (squareValue E w s r)) (hV s r)
  refine Subtype.ext (ContinuousLinearMap.ext fun w => ?_)
  change (biHom E V).val (Z.val w) = Z.val ((biHom E V).val w)
  refine (squareModule E).eq_of_inner_eq fun z => ?_
  have hscalar (x y : (squareModule E).V) (s r : openCube 1) :
      (show C₀(openCube 1, B.alg.carrier) from
          (show C₀(openCube 1, C₀(openCube 1, B.alg.carrier)) from
            (squareModule E).inner x ((biHom E V).val y)) s) r =
        c s r • (show C₀(openCube 1, B.alg.carrier) from
          (show C₀(openCube 1, C₀(openCube 1, B.alg.carrier)) from
            (squareModule E).inner x y) s) r := by
    rw [squareInner_apply, squareInner_apply, hval, E.module.hilbert.inner_smul]
  have hadj (y : (squareModule E).V) : (squareModule E).inner z (Z.val y) =
      (squareModule E).inner ((star Z).val z) y := by
    have h := (squareModule E).isAdjoint_star (star Z) z y
    rw [star_star] at h
    exact h.symm
  refine ZeroAtInftyContinuousMap.ext fun s => ZeroAtInftyContinuousMap.ext fun r => ?_
  refine (hscalar z (Z.val w) s r).trans (Eq.symm ?_)
  rw [hadj, hadj]
  exact hscalar _ w s r

theorem biHom_outerScalar_commute (f : openCube 1 →ᵇ ℂ) (Z : W) :
    Commute (biHom E (outerScalar E f)) Z :=
  biHom_commute_of_scalar E _ (fun s _ => f s) (fun _ _ => rfl) Z

theorem biHom_innerScalar_commute (f : openCube 1 →ᵇ ℂ) (Z : W) :
    Commute (biHom E (innerScalar E f)) Z :=
  biHom_commute_of_scalar E _ (fun _ r => f r) (fun _ _ => rfl) Z

theorem doubleField_apply (S : D) (s r : openCube 1) :
    (outerScalar E cosineWeight.toBCF * innerSymbol E S) s r =
      (cosineWeight s * cosineWeight r) • S := by
  change (cosineWeight s • (1 : D)) * innerSymbol E S s r = _
  rw [innerSymbol_apply, smul_mul_smul_comm, one_mul]

theorem doubleField_mem_compact {S : D} (hS : S.val ∈ E.module.hilbert.compactOperators) :
    (doubleField E S).val ∈ E.suspension.suspension.module.hilbert.compactOperators := by
  let V : ℂ →L[ℂ] D := (ContinuousLinearMap.id ℂ ℂ).smulRight S
  have h : doubleField E S =
      biHom E (squareTensor E (mapVanishing V cosineWeight) cosineWeight) := by
    refine congrArg (biHom E) (BoundedContinuousFunction.ext fun s =>
      BoundedContinuousFunction.ext fun r => ?_)
    change (outerScalar E cosineWeight.toBCF * innerSymbol E S) s r =
      cosineWeight r • (cosineWeight s • S)
    rw [doubleField_apply, smul_smul, mul_comm]
  rw [h]
  exact biHom_squareTensor_mem E _ _ fun s => E.module.hilbert.compactOperators.smul_mem _ hS

def rootWeight : openCube 1 →ᵇ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => (Real.sqrt (cubeCosine x.val) : ℂ))
    (Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp
      (continuous_cubeCosine.comp continuous_subtype_val))) 1 fun x => by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_le_one]
    have h := norm_cubeCosine_le x.val
    rwa [Real.norm_of_nonneg (cubeCosine_nonneg _)] at h

theorem rootWeight_square (x : openCube 1) :
    star (rootWeight x) * rootWeight x = cosineWeight x := by
  change star (Real.sqrt (cubeCosine x.val) : ℂ) * (Real.sqrt (cubeCosine x.val) : ℂ) = _
  rw [cosineWeight_apply, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (cubeCosine_nonneg _)]

theorem exists_square_outerScalar : ∃ w : W,
    biHom E (outerScalar E cosineWeight.toBCF) = star w * w := by
  refine ⟨biHom E (outerScalar E rootWeight), ?_⟩
  rw [← map_star, ← map_mul]
  refine congrArg (biHom E) (BoundedContinuousFunction.ext fun s =>
    BoundedContinuousFunction.ext fun _ => ?_)
  change cosineWeight s • (1 : D) = star (rootWeight s • (1 : D)) * (rootWeight s • 1)
  rw [star_smul, star_one, smul_mul_smul_comm, one_mul, rootWeight_square]

theorem exists_square_innerSymbol (m : D) : ∃ w : W,
    biHom E (innerSymbol E (star m * m)) = star w * w := by
  refine ⟨biHom E (innerScalar E rootWeight * squareConstant E m), ?_⟩
  rw [← map_star, ← map_mul]
  refine congrArg (biHom E) (BoundedContinuousFunction.ext fun _ =>
    BoundedContinuousFunction.ext fun r => ?_)
  change innerSymbol E (star m * m) _ r =
    star ((rootWeight r • (1 : D)) * m) * ((rootWeight r • (1 : D)) * m)
  rw [innerSymbol_apply, smul_mul_assoc, one_mul, star_smul, smul_mul_smul_comm,
    rootWeight_square]

theorem outer_circle :
    biHom E (outerScalar E cosineWeight.toBCF) * biHom E (outerScalar E cosineWeight.toBCF) +
      outerSine E * outerSine E = 1 := by
  rw [outerSine, ← map_mul, ← map_mul, ← map_add, ← map_one (biHom E)]
  refine congrArg (biHom E) (BoundedContinuousFunction.ext fun s =>
    BoundedContinuousFunction.ext fun _ => ?_)
  change (cosineWeight s • (1 : D)) * (cosineWeight s • 1) +
    (sineWeight s • (1 : D)) * (sineWeight s • 1) = 1
  rw [smul_mul_smul_comm, smul_mul_smul_comm, one_mul, ← add_smul, ← pow_two, ← pow_two,
    weightIdentity, one_smul]

theorem inner_circle :
    biHom E (innerScalar E cosineWeight.toBCF) * biHom E (innerScalar E cosineWeight.toBCF) +
      innerSine E * innerSine E = 1 := by
  rw [innerSine, ← map_mul, ← map_mul, ← map_add, ← map_one (biHom E)]
  refine congrArg (biHom E) (BoundedContinuousFunction.ext fun _ =>
    BoundedContinuousFunction.ext fun r => ?_)
  change (cosineWeight r • (1 : D)) * (cosineWeight r • 1) +
    (sineWeight r • (1 : D)) * (sineWeight r • 1) = 1
  rw [smul_mul_smul_comm, smul_mul_smul_comm, one_mul, ← add_smul, ← pow_two, ← pow_two,
    weightIdentity, one_smul]

theorem outerField_square_representation {R : D} {a : A.alg.carrier} (ha : R * R - 1 = π a) :
    ∃ f : A.susp.alg.carrier,
      outerField E R * outerField E R - biHom E (outerScalar E cosineWeight.toBCF) *
        biHom E (outerScalar E cosineWeight.toBCF) = squareRepresentation E π f := by
  let g := mapVanishing ((ContinuousLinearMap.id ℂ ℂ).smulRight a) cosineWeight
  have hg : Tendsto (fun s => cosineWeight s • g s) (cocompact (openCube 1)) (𝓝 0) := by
    refine squeeze_zero_norm (fun s => ?_) (tendsto_norm_zero.comp g.zero_at_infty')
    rw [norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) (norm_cosineWeight_le s)
  let f : C₀(openCube 1, A.alg.carrier) :=
    ⟨⟨fun s => cosineWeight s • g s, cosineWeight.continuous.smul g.continuous⟩, hg⟩
  refine ⟨show A.susp.alg.carrier from f, ?_⟩
  change _ = biHom E (representationSquare E π (show A.susp.alg.carrier from f))
  rw [outerField, ← map_mul, ← map_mul, ← map_sub]
  refine congrArg (biHom E) (BoundedContinuousFunction.ext fun s =>
    BoundedContinuousFunction.ext fun r => ?_)
  change outerSymbol E R s r * outerSymbol E R s r -
    (cosineWeight s • (1 : D)) * (cosineWeight s • 1) =
      π (cosineWeight s • (cosineWeight s • a))
  rw [outerSymbol_apply, smul_mul_smul_comm, smul_mul_smul_comm, one_mul, ← smul_sub, ha,
    map_smul, map_smul, smul_smul]

end Bost.Asymptotic
