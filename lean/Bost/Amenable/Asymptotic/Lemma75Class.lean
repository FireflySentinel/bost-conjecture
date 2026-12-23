module

public import Bost.Amenable.Asymptotic.Lemma75ChainOff

@[expose] public section

noncomputable section
open Set Filter Topology TopologicalSpace
open scoped ZeroAtInfty BoundedContinuousFunction unitInterval

namespace Bost.Asymptotic

open Analytic Statement KK KK.Group Criterion.Universal Amenable.HigsonKasparov.OddSuspension

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] {B : Obj.{u} ℂ G} (E : HilbertObj B)

local instance classStage1 : Fact (IsCStar ℂ B.alg.carrier) := ⟨B.admissible.2.1⟩

local instance classStage2 : CStarAlgebra E.module.hilbert.adjointable :=
  HilbertModule.complexAdjointable E.module.hilbert

local instance classStage3 : NonUnitalCStarAlgebra E.compacts.alg.carrier :=
  GAlgebra.toNonUnitalCStarAlgebra E.compacts.alg

local instance classStage4 : PartialOrder (openCube 1 →ᵇ E.module.hilbert.adjointable) :=
  CStarAlgebra.spectralOrder _

local instance classStage5 : StarOrderedRing (openCube 1 →ᵇ E.module.hilbert.adjointable) :=
  CStarAlgebra.spectralOrderedRing _

local instance classStage6 :
    ContinuousFunctionalCalculus ℝ (openCube 1 →ᵇ E.module.hilbert.adjointable) IsSelfAdjoint :=
  IsSelfAdjoint.instContinuousFunctionalCalculus

variable {S : Set E.module.hilbert.adjointable}
  (w : QuasicentralUnit E.compacts.alg.action E.compactsInclusion S)
  (F : E.module.hilbert.adjointable) (hF : ScalarFredholm E F)

theorem circleFamily_class_eq_weightCycle (y : E.module.hilbert.adjointable) (hy : y ∈ S)
    (hyF : F - y - 1 ∈ range E.compactsInclusion)
    (h : ProjectionFamily E.double (circleFamily F (etaRadius w 0))) :
    Quotient.mk (oddHomotopySetoid (Obj.unit (G := G)) B.susp) h.cycle =
      Quotient.mk (oddHomotopySetoid (Obj.unit (G := G)) B.susp) (weightCycle E F hF) := by
  have hR (τ : I) : ProjectionFamily E.double (circleFamily F (etaRadius w τ.val)) :=
    circleFamily_family hF (etaRadius_radius w F y hy hyF τ.property.1 τ.property.2)
  have hS (τ : I) : ProjectionFamily E.double (circleFamily F (scalarPathRadius E τ)) :=
    circleFamily_family hF (scalarPathRadius_radius E F τ)
  have p1 := ProjectionFamily.class_eq_of_path (E := E.double)
    ⟨fun τ : I => circleFamily F (etaRadius w τ.val), continuous_circleFamily F
      (fun τ : I => etaRadius w τ.val) (continuous_etaRadius w)
      (fun τ => etaRadius_bounds w τ.property.1 τ.property.2)⟩ hR
  have e : circleFamily F (etaRadius w 1) = circleFamily F (scalarPathRadius E 0) := by
    refine congrArg (circleFamily F) ?_
    rw [etaRadius_one]
    refine BoundedContinuousFunction.ext fun x => ?_
    change (rhoWeight x : ℂ) • (1 : E.module.hilbert.adjointable) =
      ((scalarPath 0 x : ℝ) : ℂ) • 1
    rw [scalarPath, sub_zero, one_mul, zero_mul, add_zero]
  have p2 := ProjectionFamily.class_eq_of_eq (E := E.double) (hR 1) (hS 0) e
  have p3 := ProjectionFamily.class_eq_of_path (E := E.double)
    ⟨fun τ : I => circleFamily F (scalarPathRadius E τ), continuous_circleFamily F
      (scalarPathRadius E) (continuous_scalarPathRadius E)
      (fun τ => (scalarPathRadius_radius E F τ).toRadiusBounds)⟩ hS
  have p4 := ProjectionFamily.class_eq_of_eq (E := E.double) (hS 1)
    (weightFamily_projection E F hF) (circleFamily_coordinate E F)
  exact p1.trans (p2.trans (p3.trans p4))

omit [LocallyCompactSpace G] in
theorem conjugate_class_eq_circleFamily (hr : Radius F (etaRadius w 0))
    (hc : ProjectionFamily E.double (circleFamily F (etaRadius w 0)))
    (hT : ProjectionFamily E.double (rotationFamily E (etaRadius w 0) 1 *
      circleFamily F (etaRadius w 0) * star (rotationFamily E (etaRadius w 0) 1))) :
    Quotient.mk (oddHomotopySetoid (Obj.unit (G := G)) B.susp) hc.cycle =
      Quotient.mk (oddHomotopySetoid (Obj.unit (G := G)) B.susp) hT.cycle := by
  have hsa := hr.selfAdjoint
  exact ProjectionFamily.class_eq_conjugate (E := E.double) hc
    ⟨fun s : I => rotationFamily E (etaRadius w 0) s.val,
      rotationFamily_continuous E hr.spectrum⟩
    (rotationFamily_zero E hsa) (fun s x => congrArg (fun f => f x)
      (star_rotationFamily_mul E hsa s.val))
    (fun s g => rotationFamily_translate_negligible E hr g s.val)
    (fun s => rotationFamily_continuous_translate E hr s.val) hT

end Bost.Asymptotic
