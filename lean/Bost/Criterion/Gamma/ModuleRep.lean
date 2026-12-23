module

public import Bost.KK.External.LinkingEmbedding
public import Bost.KK.Group.DirectSum
public import Bost.KK.Homomorphism
public import Bost.KK.Induction

@[expose] public noncomputable section

open ContinuousLinearMap TopologicalSpace
open scoped InnerProductSpace ComplexOrder TensorProduct CStarAlgebra

namespace Bost.Criterion.Gamma.ModuleRep

open Analytic Statement KK KK.Group KK.External KK.External.Linking OAI.WeakPureInfiniteness

universe u w

local instance : PartialOrder ℂ := Complex.partialOrder
local instance : StarOrderedRing ℂ := inferInstance

variable {B : Type u} [NonUnitalCStarAlgebra B] (M : HilbertModule.{0,u,w} ℂ B)
  (H : ComplexHilbert.{u}) (ρ : B →⋆ₙₐ[ℂ] (H →L[ℂ] H))

local instance moduleRepCStar : Fact (IsCStar ℂ B) := ⟨isCStar_of_nonUnitalCStarAlgebra B⟩

local instance moduleRepOrder : PartialOrder (Unitization ℂ B) := CStarAlgebra.spectralOrder _
local instance moduleRepStarOrder : StarOrderedRing (Unitization ℂ B) :=
  CStarAlgebra.spectralOrderedRing _

abbrev total : HilbertModule ℂ B := sumModule M (selfHilbertModule (𝕜 := ℂ) (B := B))

abbrev induced : HilbertModule ℂ ℂ :=
  tensorModule (total M) (hilbertSpaceModule H) (repU H ρ).toNonUnitalStarAlgHom

abbrev space := (induced M H ρ).V

instance innerSpace : InnerProductSpace ℂ (space M H ρ) := Scalar.innerSpace (induced M H ρ)

def tmul : (total M).V →ₗ[ℂ] H →ₗ[ℂ] space M H ρ :=
  (TensorProduct.mk ℂ (total M).V H).compr₂ (tensorPreHilbert (total M) (hilbertSpaceModule H)
    (repU H ρ).toNonUnitalStarAlgHom).embed

theorem tmul_apply (x : (total M).V) (y : H) : tmul M H ρ x y =
    moduleTmul (total M) (hilbertSpaceModule H) (repU H ρ).toNonUnitalStarAlgHom x y := rfl

theorem inner_tmul (x x' : (total M).V) (y y' : H) :
    ⟪tmul M H ρ x y, tmul M H ρ x' y'⟫_ℂ = ⟪y, ρ ((total M).inner x x') y'⟫_ℂ := by
  refine (moduleTmul_inner (total M) (hilbertSpaceModule H) (repU H ρ).toNonUnitalStarAlgHom
    x x' y y').trans ?_
  change ⟪y, (repU H ρ ((total M).inner x x' : Unitization ℂ B)).val y'⟫_ℂ = _
  rw [repU_inr]
  rfl

def first : M.V →ₗ[ℂ] (total M).V where
  toFun x := sumMk M (selfHilbertModule (𝕜 := ℂ) (B := B)) x (0 : B)
  map_add' x y := by
    refine Prod.ext rfl ?_
    exact (add_zero (0 : B)).symm
  map_smul' c x := by
    refine Prod.ext rfl ?_
    exact (smul_zero c).symm

def second : B →ₗ[ℂ] (total M).V where
  toFun d := sumMk M (selfHilbertModule (𝕜 := ℂ) (B := B)) (0 : M.V) d
  map_add' x y := by
    refine Prod.ext ?_ rfl
    exact (add_zero (0 : M.V)).symm
  map_smul' c x := by
    refine Prod.ext ?_ rfl
    exact (smul_zero c).symm

theorem first_add_second (z : (total M).V) : first M z.1 + second M z.2 = z := by
  refine Prod.ext ?_ ?_
  · change z.1 + 0 = z.1
    exact add_zero _
  · change (0 : B) + (show B from z.2) = z.2
    exact zero_add _

theorem inner_first (x x' : M.V) : (total M).inner (first M x) (first M x') = M.inner x x' := by
  change M.inner x x' + star (0 : B) * 0 = _
  rw [mul_zero, add_zero]

theorem inner_second (d d' : B) : (total M).inner (second M d) (second M d') = star d * d' := by
  change M.inner 0 0 + star d * d' = _
  rw [M.inner_zero_left, zero_add]

theorem inner_first_second (x : M.V) (d : B) : (total M).inner (first M x) (second M d) = 0 := by
  change M.inner x 0 + star (0 : B) * d = 0
  rw [← M.inner_star, M.inner_zero_left, star_zero, zero_mul, add_zero]

theorem dense_span_tmul :
    Dense (Submodule.span ℂ {z | ∃ x y, tmul M H ρ x y = z} : Set (space M H ρ)) := by
  have h : Set.range (tensorPreHilbert (total M) (hilbertSpaceModule H)
      (repU H ρ).toNonUnitalStarAlgHom).embed ⊆
      (Submodule.span ℂ {z | ∃ x y, tmul M H ρ x y = z} : Set (space M H ρ)) := by
    rintro _ ⟨t, rfl⟩
    change (tensorPreHilbert (total M) (hilbertSpaceModule H) (repU H ρ).toNonUnitalStarAlgHom).embed t ∈
      Submodule.span ℂ {z | ∃ x y, tmul M H ρ x y = z}
    induction (show (total M).V ⊗[ℂ] H from t) using TensorProduct.inductionOn with
    | tmul x y => exact Submodule.subset_span ⟨x, y, rfl⟩
    | add a b ha hb => exact (map_add (tensorPreHilbert (total M) (hilbertSpaceModule H)
        (repU H ρ).toNonUnitalStarAlgHom).embed a b).symm ▸ add_mem ha hb
  exact (tensorPreHilbert (total M) (hilbertSpaceModule H)
    (repU H ρ).toNonUnitalStarAlgHom).denseRange_embed.mono h

def operator : (total M).adjointable →⋆ₙₐ[ℂ] (space M H ρ →L[ℂ] space M H ρ) :=
  Scalar.hilbertRepresentation (induced M H ρ) (moduleAmp (total M) (hilbertSpaceModule H)
    (repU H ρ).toNonUnitalStarAlgHom).toNonUnitalStarAlgHom

theorem operator_tmul (T : (total M).adjointable) (x : (total M).V) (y : H) :
    operator M H ρ T (tmul M H ρ x y) = tmul M H ρ (T.val x) y :=
  moduleAmp_tmul (total M) (hilbertSpaceModule H) (repU H ρ).toNonUnitalStarAlgHom T x y

theorem operator_injective (hρ : Function.Injective ρ) : Function.Injective (operator M H ρ) := by
  refine (injective_iff_map_eq_zero (operator M H ρ)).mpr fun T hT => ?_
  refine Subtype.ext (ContinuousLinearMap.ext fun x => ?_)
  obtain ⟨c, hc⟩ := (total M).inner_positive (T.val x)
  have h : ρ c = 0 := by
    refine ContinuousLinearMap.ext fun y => ?_
    have h₁ : tmul M H ρ (T.val x) y = 0 := by
      rw [← operator_tmul, hT, _root_.zero_apply]
    have h₂ := inner_tmul M H ρ (T.val x) (T.val x) y y
    rw [h₁, inner_zero_left, hc, map_mul, map_star, ContinuousLinearMap.star_eq_adjoint,
      mul_apply_eq_comp, adjoint_inner_right] at h₂
    exact inner_self_eq_zero.mp h₂.symm
  have h0 : c = 0 := hρ (h.trans (map_zero ρ).symm)
  have hx : (total M).inner (T.val x) (T.val x) = 0 := by rw [hc, h0, mul_zero]
  refine norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp ?_)
  rw [← (total M).inner_norm, hx, norm_zero]

end Bost.Criterion.Gamma.ModuleRep
