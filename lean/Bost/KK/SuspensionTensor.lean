module

public import Bost.KK.SuspensionCycle

@[expose] public section

noncomputable section
open scoped ZeroAtInfty BoundedContinuousFunction

namespace Bost.KK.Suspension

open Bost.Analytic Statement

variable {𝕜 : Type} [RCLike 𝕜]

section Tensor

variable {V W R : Type*} [NormedAddCommGroup V] [NormedSpace 𝕜 V]
  [NormedAddCommGroup W] [NormedSpace 𝕜 W] [NormedAddCommGroup R] [NormedSpace 𝕜 R]
  {J : Type*} [TopologicalSpace J] [LocallyCompactSpace J] [T2Space J]

def pointTensor (T : V →L[𝕜] W →L[𝕜] R) :
    C₀(J, V) →L[𝕜] C₀(J, W) →L[𝕜] C₀(J, R) :=
  fieldCLM.comp (toBCFCLM.comp (constField T))

omit [LocallyCompactSpace J] [T2Space J] in
@[simp] theorem pointTensor_apply (T : V →L[𝕜] W →L[𝕜] R)
    (e : C₀(J, V)) (b : C₀(J, W)) (t : J) : pointTensor T e b t = T (e t) (b t) := rfl

theorem pointTensor_dense (T : V →L[𝕜] W →L[𝕜] R)
    (hT : Dense (Submodule.span 𝕜 (Set.range fun p : V × W => T p.1 p.2) : Set R)) :
    Dense (Submodule.span 𝕜 (Set.range fun p : C₀(J, V) × C₀(J, W) => pointTensor T p.1 p.2) :
      Set C₀(J, R)) := by
  let S := Submodule.span 𝕜 (Set.range fun p : C₀(J, V) × C₀(J, W) => pointTensor T p.1 p.2)
  refine (dense_weighted (𝕜 := 𝕜) (Y := J) hT).mono ?_
  apply Submodule.span_le.mpr
  rintro _ ⟨r, hr, g, h, rfl⟩
  change weighted (g * star h) r ∈ S
  induction hr using Submodule.span_induction with
  | mem r hr =>
    obtain ⟨⟨e, b⟩, rfl⟩ := hr
    refine Submodule.subset_span ⟨(weighted g e, weighted (star h) b), ?_⟩
    ext t
    simp only [pointTensor_apply, weighted_apply, ZeroAtInftyContinuousMap.mul_apply,
      map_smul, smul_apply, smul_smul, mul_comm]
  | zero =>
    have hz : weighted (g * star h) (0 : R) = 0 := ZeroAtInftyContinuousMap.ext fun t => smul_zero _
    rw [hz]
    exact S.zero_mem
  | add r s _ _ hr hs =>
    have hAdd : weighted (g * star h) (r + s) = weighted (g * star h) r + weighted (g * star h) s :=
      ZeroAtInftyContinuousMap.ext fun t => smul_add _ _ _
    rw [hAdd]
    exact S.add_mem hr hs
  | smul a r _ hr =>
    have hSmul : weighted (g * star h) (a • r) = a • weighted (g * star h) r :=
      ZeroAtInftyContinuousMap.ext fun t => smul_comm _ _ _
    rw [hSmul]
    exact S.smul_mem a hr

end Tensor

end Bost.KK.Suspension
