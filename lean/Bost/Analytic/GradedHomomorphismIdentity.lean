module

public import Bost.Analytic.GradedHomotopy

@[expose] public noncomputable section

namespace Bost.Analytic

universe w

variable {G B : Type*} [Group G] [TopologicalSpace G] [NonUnitalCStarAlgebra B]
  {β : IsometricAction ℂ G B} (κ : CoefficientGrading β)

structure GradedHomomorphismIdentity (c : GradedKasparovCycle.{w,_,_,_} κ κ) where
  map : c.E.hilbert.V ≃ₗᵢ[ℂ] B
  inner (x y : c.E.hilbert.V) : star (map x) * map y = c.E.hilbert.inner x y
  right (x : c.E.hilbert.V) (b : B) : map (c.E.hilbert.right b x) = map x * b
  equivariant (g : G) (x : c.E.hilbert.V) : map (c.E.act g x) = β g (map x)
  grading (x : c.E.hilbert.V) : map (c.grading x) = κ.grade (map x)
  representation (b : B) (x : c.E.hilbert.V) : map (c.representation b x) = b * map x
  operator (x : c.E.hilbert.V) : c.operator.val x = 0

end Bost.Analytic
