module

public import Bost.KK.Bott11.ProductSpace
public import Bost.KK.BottTensorMixed
public import Bost.Analytic.HilbertModuleMixedCompact

@[expose] public noncomputable section

open ContinuousLinearMap TopologicalSpace Set
open scoped ZeroAtInfty BoundedContinuousFunction InnerProductSpace

namespace Bost.KK.Bott11

open Analytic Statement BottTensor Criterion.Universal

theorem mixedCompact_comp_adjointable {𝕜 B : Type*} [RCLike 𝕜] [NonUnitalNormedRing B]
    [NormedSpace 𝕜 B] [StarRing B] [CStarRing B] [StarModule 𝕜 B] (M N : HilbertModule 𝕜 B) {S : M.V →L[𝕜] N.V}
    (hS : S ∈ M.mixedCompactOperators N) (T : M.adjointable) :
    S.comp T.val ∈ M.mixedCompactOperators N := by
  let R := (ContinuousLinearMap.compL 𝕜 M.V M.V N.V).flip T.val
  have hs : Submodule.span 𝕜 (Set.range fun p : N.V × M.V => M.mixedRankOne N p.1 p.2) ≤
      (M.mixedCompactOperators N).comap R.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨x, y⟩, rfl⟩
    change (M.mixedRankOne N x y).comp T.val ∈ M.mixedCompactOperators N
    obtain ⟨V, hV⟩ := T.2
    have h : (M.mixedRankOne N x y).comp T.val = M.mixedRankOne N x (V y) := by
      refine ContinuousLinearMap.ext fun z => ?_
      change N.right (M.inner y (T.val z)) x = N.right (M.inner (V y) z) x
      have e : M.inner y (T.val z) = M.inner (V y) z := by
        rw [← M.inner_star, hV, M.inner_star]
      rw [e]
    rw [h]
    exact M.mixedRankOne_mem_compact N _ _
  exact closure_minimal hs ((Submodule.isClosed_topologicalClosure _).preimage R.continuous) hS

universe u v

set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

attribute [local instance 1800] GAlgebra.normedSpace GAlgebra.starModule GAlgebra.scalarTower
  GAlgebra.smulCommClass

variable {G : Type v} [Group G] [TopologicalSpace G] (X : Obj.{u} ℝ G)

local notation "B₀" => X.alg.carrier
local notation "M" => selfHilbertModule (𝕜 := ℝ) (B := B₀)
local notation "H" => Plane.HS ℝ
local notation "K" => Osc.HZ
local notation "N" => HilbertTensor.hilb M H
local notation "P" => HilbertTensor.hilb M K

local instance productAmpFact : Fact (IsCStar ℝ B₀) := ⟨X.admissible.2.1⟩

local instance productAmpStar : StarRing (N).adjointable :=
  HilbertModule.instStarRingSubtypeContinuousLinearMapIdVMemSubalgebraAdjointable N

local instance productAmpStarP : StarRing (P).adjointable :=
  HilbertModule.instStarRingSubtypeContinuousLinearMapIdVMemSubalgebraAdjointable P

def productAmpInj (i : Fin 2) : (N).V →L[ℝ] (P).V := mixedAmp H K B₀ M (productInj i)

theorem productAmpInj_orthogonal (i j : Fin 2) (x y : (N).V) :
    (P).inner (productAmpInj X i x) (productAmpInj X j y) = if i = j then (N).inner x y else 0 := by
  rw [productAmpInj, mixedAmp_adjoint, productInj_adjoint]
  have he : (mixedAmp K H B₀ M (productProj i)).comp (productAmpInj X j) =
      if i = j then 1 else 0 := by
    apply mixedAmp_ext H H B₀ M
    intro d b
    rw [comp_apply, productAmpInj, mixedAmp_tmul, mixedAmp_tmul, productProj_inj]
    split
    · rfl
    · rw [map_zero, zero_apply, zero_apply]
  change (N).inner x (((mixedAmp K H B₀ M (productProj i)).comp (productAmpInj X j)) y) = _
  rw [he]
  split
  · rfl
  · rw [zero_apply]
    exact map_zero ((N).innerCLM x)

theorem sum_productAmpInj_proj (x : (P).V) :
    ∑ i : Fin 2, productAmpInj X i (mixedAmp K H B₀ M (productProj i) x) = x := by
  have h : ∑ i : Fin 2, (productAmpInj X i).comp (mixedAmp K H B₀ M (productProj i)) = 1 := by
    apply mixedAmp_ext K K B₀ M
    intro z a
    rw [sum_apply, one_apply_eq_self]
    have h (i : Fin 2) : (productAmpInj X i).comp (mixedAmp K H B₀ M (productProj i))
        (HilbertTensor.tmul M K z a) = HilbertTensor.tmul M K (productInj i (productProj i z)) a := by
      rw [comp_apply, mixedAmp_tmul, productAmpInj, mixedAmp_tmul]
    simp_rw [h]
    change ∑ i : Fin 2, (HilbertTensor.tmul M K).flip a (productInj i (productProj i z)) =
      (HilbertTensor.tmul M K).flip a z
    rw [← map_sum, sum_productInj_proj]
  have he := DFunLike.congr_fun h x
  simpa only [sum_apply, comp_apply, one_apply_eq_self] using he

theorem mixedAmp_right (T : H →L[ℝ] K) (b : B₀) (x : (N).V) :
    mixedAmp H K B₀ M T ((N).right b x) = (P).right b (mixedAmp H K B₀ M T x) := by
  have h : (mixedAmp H K B₀ M T).comp ((N).right b) = ((P).right b).comp (mixedAmp H K B₀ M T) := by
    apply mixedAmp_ext H K B₀ M
    intro d n
    rw [comp_apply, comp_apply, HilbertTensor.right_tmul_eq, mixedAmp_tmul, mixedAmp_tmul,
      HilbertTensor.right_tmul_eq]
  exact DFunLike.congr_fun h x

theorem mixedAmp_comp_compact (T : H →L[ℝ] K) {R : (N).V →L[ℝ] (N).V} (hR : R ∈ (N).compactOperators) :
    (mixedAmp H K B₀ M T).comp R ∈ (N).mixedCompactOperators (P) :=
  (N).comp_compact_mem_mixedCompact (P) (mixedAmp H K B₀ M T)
    (fun x b => mixedAmp_right X T b x) hR

end Bost.KK.Bott11
