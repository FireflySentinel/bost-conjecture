module

public import Bost.Amenable.Asymptotic.Radius
public import Bost.Amenable.Asymptotic.CircleAlgebra

@[expose] public section

noncomputable section
open Set Filter Topology TopologicalSpace ContinuousLinearMap
open scoped ZeroAtInfty BoundedContinuousFunction

namespace Bost.Asymptotic

open Analytic Statement KK KK.Group Criterion.Universal

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] {B : Obj.{u} ℂ G} {E : HilbertObj B}

local instance : Fact (IsCStar ℂ B.alg.carrier) := ⟨B.admissible.2.1⟩

local instance : CStarAlgebra E.module.hilbert.adjointable :=
  HilbertModule.complexAdjointable E.module.hilbert

local instance : PartialOrder (openCube 1 →ᵇ E.module.hilbert.adjointable) :=
  CStarAlgebra.spectralOrder _

local instance : StarOrderedRing (openCube 1 →ᵇ E.module.hilbert.adjointable) :=
  CStarAlgebra.spectralOrderedRing _

structure Radius (F : E.module.hilbert.adjointable)
    (r : openCube 1 →ᵇ E.module.hilbert.adjointable) : Prop extends RadiusBounds E r where
  commute : Negligible E (r * BoundedContinuousFunction.const (openCube 1) F -
    BoundedContinuousFunction.const (openCube 1) F * r)
  absorb (k : E.module.hilbert.adjointable) (hk : k.val ∈ E.module.hilbert.compactOperators) :
    Negligible E (r * (1 - r) * BoundedContinuousFunction.const (openCube 1) k)
  translate (g : G) : Negligible E (translateFamily E g r - r)
  continuous_translate : Continuous fun g : G => translateFamily E g r

theorem Radius.circleData {F : E.module.hilbert.adjointable}
    {r : openCube 1 →ᵇ E.module.hilbert.adjointable} (h : Radius F r)
    (hF : ScalarFredholm E F) :
    CircleData (negligibleClosedIdeal E) r (BoundedContinuousFunction.const (openCube 1) F) := by
  have hm (x : openCube 1 →ᵇ E.module.hilbert.adjointable) (hx : Negligible E x) :
      x ∈ (negligibleClosedIdeal E).ideal := (mem_negligibleIdeal E x).mpr hx
  refine ⟨h.selfAdjoint, h.spectrum, hm _ h.commute, hm _ ?_, hm _ ?_⟩
  · have e : star (BoundedContinuousFunction.const (openCube 1) F) *
          BoundedContinuousFunction.const (openCube 1) F - 1 =
        BoundedContinuousFunction.const (openCube 1) (star F * F - 1) :=
      BoundedContinuousFunction.ext fun _ => rfl
    rw [e]
    exact h.absorb _ hF.isometry
  · have e : BoundedContinuousFunction.const (openCube 1) F *
          star (BoundedContinuousFunction.const (openCube 1) F) - 1 =
        BoundedContinuousFunction.const (openCube 1) (F * star F - 1) :=
      BoundedContinuousFunction.ext fun _ => rfl
    rw [e]
    exact h.absorb _ hF.coisometry

end Bost.Asymptotic
