module

public import Bost.KK.Fiber.PreHilbert

@[expose] public section

noncomputable section
open UniformSpace Completion ContinuousLinearMap Filter
open scoped Topology

namespace Bost.KK.Fiber.PreHilbert

open Analytic Statement

variable {𝕜 : Type} [RCLike 𝕜]
  {C D : Type*} [NonUnitalNormedRing C] [StarRing C] [CStarRing C]
  [NormedSpace 𝕜 C] [StarModule 𝕜 C] [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C] [CompleteSpace C]
  [Fact (IsCStar 𝕜 C)]
  [NonUnitalNormedRing D] [StarRing D] [CStarRing D]
  [NormedSpace 𝕜 D] [StarModule 𝕜 D] [IsScalarTower 𝕜 D D] [SMulCommClass 𝕜 D D] [CompleteSpace D]
  [Fact (IsCStar 𝕜 D)] (P : PreHilbert 𝕜 C) (Q : PreHilbert 𝕜 D)

theorem mapsTo_radicalAcross (T : P.X →ₗ[𝕜] Q.X) (K : ℝ)
    (hT : ∀ x, ‖Q.pair (T x) (T x)‖ ≤ K ^ 2 * ‖P.pair x x‖) : P.radical ≤ Q.radical.comap T := by
  intro x hx
  rw [Submodule.mem_comap, Q.mem_radical]
  have h := hT x
  rw [(P.mem_radical x).mp hx, norm_zero, mul_zero] at h
  exact norm_eq_zero.mp (le_antisymm h (norm_nonneg _))

def sepMapAcross (T : P.X →ₗ[𝕜] Q.X) (K : ℝ)
    (hT : ∀ x, ‖Q.pair (T x) (T x)‖ ≤ K ^ 2 * ‖P.pair x x‖) : P.Sep →ₗ[𝕜] Q.Sep :=
  P.radical.mapQ Q.radical T (P.mapsTo_radicalAcross Q T K hT)

theorem norm_sepMapAcross (T : P.X →ₗ[𝕜] Q.X) (K : ℝ) (hK : 0 ≤ K)
    (hT : ∀ x, ‖Q.pair (T x) (T x)‖ ≤ K ^ 2 * ‖P.pair x x‖) (p : P.Sep) :
    ‖P.sepMapAcross Q T K hT p‖ ≤ K * ‖p‖ := by
  induction p using Submodule.Quotient.induction_on with | _ x =>
  apply le_of_sq_le_sq _ (by positivity)
  change ‖(Submodule.Quotient.mk (T x) : Q.Sep)‖ ^ 2 ≤ _
  rw [Q.norm_mk_sep_sq, mul_pow, P.norm_mk_sep_sq]
  exact hT x

def extendAuxAcross (T : P.X →ₗ[𝕜] Q.X) (K : ℝ) (hK : 0 ≤ K)
    (hT : ∀ x, ‖Q.pair (T x) (T x)‖ ≤ K ^ 2 * ‖P.pair x x‖) : P.V →L[𝕜] Q.V :=
  (Q.inclusion.comp ((P.sepMapAcross Q T K hT).mkContinuous K (P.norm_sepMapAcross Q T K hK hT))).extend
    P.inclusion

theorem extendAux_coeAcross (T : P.X →ₗ[𝕜] Q.X) (K : ℝ) (hK : 0 ≤ K)
    (hT : ∀ x, ‖Q.pair (T x) (T x)‖ ≤ K ^ 2 * ‖P.pair x x‖) (p : P.Sep) :
    P.extendAuxAcross Q T K hK hT (p : P.V) = (P.sepMapAcross Q T K hT p : Q.V) :=
  ContinuousLinearMap.extend_eq _ P.dense_inclusion P.isUniformInducing_inclusion p

def extendAcross (T : P.X →ₗ[𝕜] Q.X) (K : ℝ) (hK : 0 ≤ K)
    (hT : ∀ x, ‖Q.pair (T x) (T x)‖ ≤ K ^ 2 * ‖P.pair x x‖) : P.toModule.V →L[𝕜] Q.toModule.V :=
  P.extendAuxAcross Q T K hK hT

@[simp] theorem extend_embedAcross (T : P.X →ₗ[𝕜] Q.X) (K : ℝ) (hK : 0 ≤ K)
    (hT : ∀ x, ‖Q.pair (T x) (T x)‖ ≤ K ^ 2 * ‖P.pair x x‖) (x : P.X) :
    P.extendAcross Q T K hK hT (P.embed x) = Q.embed (T x) :=
  P.extendAux_coeAcross Q T K hK hT (Submodule.Quotient.mk x)

theorem norm_extend_leAcross (T : P.X →ₗ[𝕜] Q.X) (K : ℝ) (hK : 0 ≤ K)
    (hT : ∀ x, ‖Q.pair (T x) (T x)‖ ≤ K ^ 2 * ‖P.pair x x‖) : ‖P.extendAcross Q T K hK hT‖ ≤ K := by
  refine ContinuousLinearMap.opNorm_le_bound _ hK ?_
  refine isClosed_property P.denseRange_embed
    (isClosed_le (P.extendAcross Q T K hK hT).continuous.norm (continuous_const.mul continuous_norm))
    (fun x => ?_)
  rw [P.extend_embedAcross]
  apply le_of_sq_le_sq _ (by positivity)
  rw [Q.norm_embed_sq, mul_pow, P.norm_embed_sq]
  exact hT x


end Bost.KK.Fiber.PreHilbert
