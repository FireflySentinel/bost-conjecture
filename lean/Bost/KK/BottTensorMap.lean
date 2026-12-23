module

public import Bost.KK.Fiber.PreHilbert
public import Bost.KK.RealCStar.Adjointable

@[expose] public section

noncomputable section

open TensorProduct ContinuousLinearMap

namespace Bost.KK.Fiber.PreHilbert

open Analytic Statement RealCStar

variable {𝕜 : Type} {C : Type*} [RCLike 𝕜] [NonUnitalNormedRing C] [StarRing C] [CStarRing C]
  [NormedSpace 𝕜 C] [StarModule 𝕜 C] [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C]
  [CompleteSpace C] [Fact (IsCStar 𝕜 C)]
  (P : PreHilbert 𝕜 C)

section Alg

variable {𝒜 : Type*} [NormedRing 𝒜] [StarRing 𝒜] [CStarRing 𝒜] [CompleteSpace 𝒜]
  [NormedAlgebra 𝕜 𝒜] [StarModule 𝕜 𝒜]

local instance : NormedAlgebra ℝ 𝒜 := NormedAlgebra.restrictScalars ℝ 𝕜 𝒜
local instance : StarModule ℝ 𝒜 where
  star_smul r T := by
    change star ((r : 𝕜) • T) = (r : 𝕜) • star T
    rw [star_smul, RCLike.star_def, RCLike.conj_ofReal]

def squareComplement (T : 𝒜) : 𝒜 := algebraMap ℝ 𝒜 (‖T‖ ^ 2) - star T * T

theorem squareComplement_factor [NormOneClass 𝒜] [Nontrivial 𝒜] (hA : SpecReal 𝒜) (T : 𝒜) :
    ∃ R : 𝒜, squareComplement (𝕜 := 𝕜) T = star R * R := by
  have h : Pos (squareComplement (𝕜 := 𝕜) T) := by
    unfold squareComplement
    rw [pow_two, ← CStarRing.norm_star_mul_self]
    exact pos_algebraMap_norm_sub (IsSelfAdjoint.star_mul_self T)
  obtain ⟨R,hR,hRR,_⟩ := h.sqrt hA
  exact ⟨R, by rw [hR.1.star_eq, hRR]⟩

omit [CStarRing 𝒜] [CompleteSpace 𝒜] [StarModule 𝕜 𝒜] in
theorem norm_pair_map_le_real (Φ : 𝒜 →ₐ[𝕜] Module.End 𝕜 P.X)
    (hΦ : ∀ T x y, P.pair (Φ T x) y = P.pair x (Φ (star T) y))
    (hA : ∀ T : 𝒜, ∃ R : 𝒜, squareComplement (𝕜 := 𝕜) T = star R * R)
    (T : 𝒜) (x : P.X) :
    ‖P.pair (Φ T x) (Φ T x)‖ ≤ ‖T‖ ^ 2 * ‖P.pair x x‖ := by
  let d := ‖T‖ ^ 2
  let D := squareComplement (𝕜 := 𝕜) T
  obtain ⟨R,hR⟩ := hA T
  have hsq (S : 𝒜) : P.pair x (Φ (star S * S) x) = P.pair (Φ S x) (Φ S x) := by
    rw [hΦ S x (Φ S x), map_mul, Module.End.mul_apply]
  have hp : IsPos (P.pair x (Φ D x)) := by
    rw [show D = star R * R from hR, hsq]
    exact P.pair_nonneg _
  have hscalar : Φ (algebraMap ℝ 𝒜 d) x = (d : 𝕜) • x := by
    change Φ (algebraMap 𝕜 𝒜 (d : 𝕜)) x = (d : 𝕜) • x
    rw [AlgHom.commutes, Module.algebraMap_end_apply]
  have hdiff : Φ D x = (d : 𝕜) • x - Φ (star T * T) x := by
    change Φ (algebraMap ℝ 𝒜 d - star T * T) x = _
    rw [map_sub, LinearMap.sub_apply, hscalar]
  rw [hdiff, map_sub, map_smul, hsq] at hp
  exact ((IsPos.norm_le (Fact.out : IsCStar 𝕜 C) (P.pair_nonneg _) hp)).trans_eq
    (by rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (sq_nonneg ‖T‖)])

def mapCLMReal (Φ : 𝒜 →ₐ[𝕜] Module.End 𝕜 P.X)
    (hΦ : ∀ T x y, P.pair (Φ T x) y = P.pair x (Φ (star T) y))
    (hA : ∀ T : 𝒜, ∃ R : 𝒜, squareComplement (𝕜 := 𝕜) T = star R * R) (T : 𝒜) :
    P.toModule.V →L[𝕜] P.toModule.V :=
  P.extend P (Φ T) ‖T‖ (norm_nonneg T) (P.norm_pair_map_le_real Φ hΦ hA T)

omit [CStarRing 𝒜] [CompleteSpace 𝒜] [StarModule 𝕜 𝒜] in
theorem mapCLMReal_embed (Φ : 𝒜 →ₐ[𝕜] Module.End 𝕜 P.X)
    (hΦ : ∀ T x y, P.pair (Φ T x) y = P.pair x (Φ (star T) y))
    (hA : ∀ T : 𝒜, ∃ R : 𝒜, squareComplement (𝕜 := 𝕜) T = star R * R)
    (T : 𝒜) (x : P.X) :
    P.mapCLMReal Φ hΦ hA T (P.embed x) = P.embed (Φ T x) :=
  P.extend_embed P _ _ _ _ x

omit [CStarRing 𝒜] [CompleteSpace 𝒜] [StarModule 𝕜 𝒜] in
theorem norm_mapCLMReal_le (Φ : 𝒜 →ₐ[𝕜] Module.End 𝕜 P.X)
    (hΦ : ∀ T x y, P.pair (Φ T x) y = P.pair x (Φ (star T) y))
    (hA : ∀ T : 𝒜, ∃ R : 𝒜, squareComplement (𝕜 := 𝕜) T = star R * R) (T : 𝒜) :
    ‖P.mapCLMReal Φ hΦ hA T‖ ≤ ‖T‖ :=
  P.norm_extend_le P _ _ _ _

omit [CStarRing 𝒜] [CompleteSpace 𝒜] [StarModule 𝕜 𝒜] in
theorem isAdjoint_mapCLMReal (Φ : 𝒜 →ₐ[𝕜] Module.End 𝕜 P.X)
    (hΦ : ∀ T x y, P.pair (Φ T x) y = P.pair x (Φ (star T) y))
    (hA : ∀ T : 𝒜, ∃ R : 𝒜, squareComplement (𝕜 := 𝕜) T = star R * R) (T : 𝒜) :
    P.toModule.IsAdjoint (P.mapCLMReal Φ hΦ hA T) (P.mapCLMReal Φ hΦ hA (star T)) :=
  P.inner_extend_adjoint P _ _ _ _ _ _ _ _ (hΦ T)

def mapHomReal (Φ : 𝒜 →ₐ[𝕜] Module.End 𝕜 P.X)
    (hΦ : ∀ T x y, P.pair (Φ T x) y = P.pair x (Φ (star T) y))
    (hA : ∀ T : 𝒜, ∃ R : 𝒜, squareComplement (𝕜 := 𝕜) T = star R * R) :
    𝒜 →⋆ₐ[𝕜] P.toModule.adjointable where
  toFun T := ⟨P.mapCLMReal Φ hΦ hA T, P.mapCLMReal Φ hΦ hA (star T), P.isAdjoint_mapCLMReal Φ hΦ hA T⟩
  map_one' := Subtype.ext (P.ext_embed fun x => by
    change P.mapCLMReal Φ hΦ hA 1 (P.embed x) = P.embed x
    rw [P.mapCLMReal_embed, map_one, Module.End.one_apply])
  map_mul' T S := Subtype.ext (P.ext_embed fun x => by
    change P.mapCLMReal Φ hΦ hA (T * S) (P.embed x) =
      P.mapCLMReal Φ hΦ hA T (P.mapCLMReal Φ hΦ hA S (P.embed x))
    rw [P.mapCLMReal_embed, P.mapCLMReal_embed, P.mapCLMReal_embed, map_mul, Module.End.mul_apply])
  map_zero' := Subtype.ext (P.ext_embed fun x => by
    change P.mapCLMReal Φ hΦ hA 0 (P.embed x) = 0
    rw [P.mapCLMReal_embed, map_zero, LinearMap.zero_apply, map_zero])
  map_add' T S := Subtype.ext (P.ext_embed fun x => by
    change P.mapCLMReal Φ hΦ hA (T + S) (P.embed x) =
      P.mapCLMReal Φ hΦ hA T (P.embed x) + P.mapCLMReal Φ hΦ hA S (P.embed x)
    rw [P.mapCLMReal_embed, P.mapCLMReal_embed, P.mapCLMReal_embed, map_add, LinearMap.add_apply, map_add])
  commutes' r := Subtype.ext (P.ext_embed fun x => by
    change P.mapCLMReal Φ hΦ hA (algebraMap 𝕜 𝒜 r) (P.embed x) =
      (algebraMap 𝕜 (P.toModule.V →L[𝕜] P.toModule.V) r) (P.embed x)
    rw [P.mapCLMReal_embed, AlgHom.commutes, Module.algebraMap_end_apply,
      Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self, map_smul])
  map_star' T := Subtype.ext ((P.toModule.isAdjoint_star _).unique (by
    change P.toModule.IsAdjoint (P.mapCLMReal Φ hΦ hA T) (P.mapCLMReal Φ hΦ hA (star T))
    exact P.isAdjoint_mapCLMReal Φ hΦ hA T)).symm

omit [CStarRing 𝒜] [CompleteSpace 𝒜] [StarModule 𝕜 𝒜] in
theorem mapHomReal_val (Φ : 𝒜 →ₐ[𝕜] Module.End 𝕜 P.X)
    (hΦ : ∀ T x y, P.pair (Φ T x) y = P.pair x (Φ (star T) y))
    (hA : ∀ T : 𝒜, ∃ R : 𝒜, squareComplement (𝕜 := 𝕜) T = star R * R) (T : 𝒜) :
    (P.mapHomReal Φ hΦ hA T).val = P.mapCLMReal Φ hΦ hA T := rfl

end Alg

end Bost.KK.Fiber.PreHilbert

