module

public import Bost.Amenable.HigsonKasparovTwoPoint
public import Mathlib.Analysis.CStarAlgebra.ContinuousMap

@[expose] public noncomputable section

open Filter Topology
open scoped ZeroAtInfty

namespace Bost.Amenable.HigsonKasparov

variable {X Y A B : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [CStarAlgebra A] [CStarAlgebra B]

def spectralSection (ι : A →⋆ₐ[ℂ] B) (r : X → ℝ) (T : X → B)
    (hT : ∀ x, IsSelfAdjoint (T x)) (hSq : ∀ x, T x*T x = (r x)^2 • (1:B))
    (hc : ∀ x a, Commute (T x) (ι a)) (hr : Continuous r) (hTc : Continuous T)
    (plus minus : CocompactMap X Y) (hjoin : ∀ x, r x = 0 → plus x = minus x)
    (f : C₀(Y,A)) : C₀(X,B) where
  toFun x := spectralPair ι (r x) (T x) (hT x) (hSq x) (hc x) (f (plus x),f (minus x))
  continuous_toFun := continuous_spectralPair ι r T hT hSq hc (fun x => f (plus x))
    (fun x => f (minus x)) hr hTc ((map_continuous f).comp (map_continuous plus))
    ((map_continuous f).comp (map_continuous minus)) (fun x hx => congrArg f (hjoin x hx))
  zero_at_infty' := by
    apply squeeze_zero_norm (fun x => spectralPair_norm_le ι (r x) (T x) (hT x) (hSq x) (hc x)
      (f (plus x)) (f (minus x)))
    have h : Tendsto f (cocompact Y) (𝓝 0) := ZeroAtInftyContinuousMapClass.zero_at_infty f
    have hp : Tendsto (fun x => f (plus x)) (cocompact X) (𝓝 0) :=
      h.comp (CocompactMapClass.cocompact_tendsto plus)
    have hn : Tendsto (fun x => f (minus x)) (cocompact X) (𝓝 0) :=
      h.comp (CocompactMapClass.cocompact_tendsto minus)
    simpa only [norm_zero,max_self] using hp.norm.max hn.norm

def fieldHom (F : C₀(Y,A) → C₀(X,B)) (ev : X → (A × A) →⋆ₐ[ℂ] B)
    (plus minus : X → Y) (hF : ∀ f x, F f x = ev x (f (plus x),f (minus x))) :
    C₀(Y,A) →⋆ₙₐ[ℂ] C₀(X,B) where
  toFun := F
  map_zero' := by
    apply ZeroAtInftyContinuousMap.ext
    intro x
    rw [hF]
    exact map_zero (ev x)
  map_add' f g := by
    apply ZeroAtInftyContinuousMap.ext
    intro x
    change F (f+g) x = F f x + F g x
    rw [hF,hF,hF]
    exact map_add (ev x) (f (plus x),f (minus x)) (g (plus x),g (minus x))
  map_mul' f g := by
    apply ZeroAtInftyContinuousMap.ext
    intro x
    change F (f*g) x = F f x * F g x
    rw [hF,hF,hF]
    exact map_mul (ev x) (f (plus x),f (minus x)) (g (plus x),g (minus x))
  map_smul' c f := by
    apply ZeroAtInftyContinuousMap.ext
    intro x
    change F (c • f) x = c • F f x
    rw [hF,hF]
    exact map_smul (ev x) c (f (plus x),f (minus x))
  map_star' f := by
    apply ZeroAtInftyContinuousMap.ext
    intro x
    change F (star f) x = star (F f x)
    rw [hF,hF]
    exact map_star (ev x) (f (plus x),f (minus x))

end Bost.Amenable.HigsonKasparov
