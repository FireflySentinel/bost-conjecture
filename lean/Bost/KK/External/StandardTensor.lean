module

public import Bost.KK.External.TensorModel
public import Bost.Analytic.DenseHilbertModuleEquivalence

@[expose] public section

noncomputable section
open Bost.Analytic OAI.WeakPureInfiniteness TopologicalSpace ContinuousLinearMap

namespace Bost.KK.External.TensorModel

universe u


variable {B N L : Type u} [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra N] [NonUnitalCStarAlgebra L]
  {M : HilbertModule.{0,u,u} ℂ B} (e : ModuleEmbedding (N := N) (L₀ := L) M) (f : M.V →L[ℂ] B)

local notation "A₀" => MinimalTensor B N
local instance standardTensorOrder1 : PartialOrder A₀ := CStarAlgebra.spectralOrder _
local instance standardTensorStarOrder1 : StarOrderedRing A₀ := CStarAlgebra.spectralOrderedRing _

local notation "H" => hilb e
local notation "K" => HilbertModule.nonUnitalStandard (B := A₀)
local notation "uH" => (fun p : M.V × N => tmul e (Prod.fst p) (Prod.snd p))
local notation "vK" => (fun p : M.V × N => minimalElementary (f (Prod.fst p)) (Prod.snd p))

variable (hf : Function.Surjective f) (hi : ∀ x y, star (f x) * f y = M.inner x y)

include hf in
theorem standardTensor_dense : Dense (Submodule.span ℂ (Set.range (vK)) : Set A₀) := by
  apply dense_minimalElementary.mono (Submodule.span_mono _)
  rintro _ ⟨⟨b,n⟩,rfl⟩
  obtain ⟨x,rfl⟩ := hf b
  exact ⟨(x,n),rfl⟩

include hi in
theorem standardTensor_pair (p p' : M.V × N) : (K).inner (vK p) (vK p') = (H).inner (uH p) (uH p') := by
  change star (minimalElementary (f p.1) p.2) * minimalElementary (f p'.1) p'.2 = _
  rw [elementary_star,elementary_mul,hi]
  exact (inner_tmul e p.1 p'.1 p.2 p'.2).symm

include hf hi in
def standardTensorIso : (H).V ≃ₗᵢ[ℂ] A₀ :=
  HilbertModule.equivalenceOfSpanningFamily (H) (K) (uH) (vK) (dense_tmul_span e)
    (standardTensor_dense f hf) (standardTensor_pair e f hi)

include hf hi in
@[simp] theorem standardTensorIso_tmul (x : M.V) (n : N) :
    standardTensorIso e f hf hi (tmul e x n) = minimalElementary (f x) n :=
  HilbertModule.equivalenceOfSpanningFamily_apply (H) (K) (uH) (vK) (dense_tmul_span e)
    (standardTensor_dense f hf) (standardTensor_pair e f hi) (x,n)

include hf hi in
theorem standardTensorIso_inner (x y : (H).V) :
    star (standardTensorIso e f hf hi x) * standardTensorIso e f hf hi y = (H).inner x y :=
  HilbertModule.equivalenceOfSpanningFamily_inner (H) (K) (uH) (vK) (dense_tmul_span e)
    (standardTensor_dense f hf) (standardTensor_pair e f hi) x y

end Bost.KK.External.TensorModel
