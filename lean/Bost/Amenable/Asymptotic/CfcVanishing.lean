module

public import Bost.Amenable.Asymptotic.Equivalence
public import Bost.Amenable.Asymptotic.ExtendZero

@[expose] public section

noncomputable section
open Set Filter Topology BoundedContinuousFunction

namespace Bost.Asymptotic

open Analytic OAI.Pureness

theorem tendsto_cfc_mul_of_approximate {M : Type*} [CStarAlgebra M] (w : Set.Ici (1 : ℝ) → M)
    (hwc : Continuous w) (hsa : ∀ t, IsSelfAdjoint (w t)) (hn : ∀ t, ‖w t‖ ≤ 1) (k : M)
    (hk : Tendsto (fun t => w t * k - k) atTop (𝓝 0)) (h : ℂ → ℂ) (hh : Continuous h)
    (h1 : h 1 = 0) : Tendsto (fun t => cfc h (w t) * k) atTop (𝓝 0) := by
  let γ := trivialUnitAction M
  have hc (F : Set.Ici (1 : ℝ) →ᵇ M) : F ∈ contFns γ :=
    show Continuous fun g : PUnit.{1} => translateFun γ g F from continuous_of_discreteTopology
  let W : contFns γ := ⟨BoundedContinuousFunction.ofNormedAddCommGroup w hwc 1 hn, hc _⟩
  let K : contFns γ := ⟨BoundedContinuousFunction.const _ k, hc _⟩
  let I := vanishing γ
  let q := I.quotientStarHom
  have hqc : Continuous q := I.quotientStarHom_continuous
  have hW : IsSelfAdjoint W := Subtype.ext (BoundedContinuousFunction.ext fun t => hsa t)
  have hUk : q W * q K = q K := by
    rw [← map_mul, ← sub_eq_zero, ← map_sub, I.quotientStarHom_eq_zero]
    exact (mem_vanishing γ _).mpr hk
  have : IsStarNormal W := hW.isStarNormal
  have : IsStarNormal (q W) := (hW.map q).isStarNormal
  have hz := cfc_mul_eq_zero_of_mul_eq (q W) (q K) hUk h hh h1
  have hm : q (cfc h W) = cfc h (q W) :=
    StarAlgHom.map_cfc (S := ℂ) q h W hh.continuousOn hqc inferInstance inferInstance
  rw [← hm, ← map_mul, I.quotientStarHom_eq_zero] at hz
  refine ((mem_vanishing γ _).mp hz).congr fun t => ?_
  have : IsStarNormal (evalFns γ t W) := (hsa t).isStarNormal
  have e := StarAlgHom.map_cfc (S := ℂ) (evalFns γ t) h W hh.continuousOn (continuous_evalFns γ t)
    inferInstance this
  change (cfc h W).val t * k = cfc h (w t) * k
  exact congrArg (· * k) e

end Bost.Asymptotic
