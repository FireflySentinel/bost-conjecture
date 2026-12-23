module

public import Bost.Amenable.Asymptotic.ScalarCycle
public import Bost.Amenable.Asymptotic.EtaEven
public import Bost.Amenable.Asymptotic.RhoPath

@[expose] public section

noncomputable section
open Set Filter Topology TopologicalSpace
open scoped ZeroAtInfty

namespace Bost.Asymptotic

open Analytic Statement KK Criterion.Universal

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] {B : Obj.{u} ℂ G} (E : HilbertObj B)
  (F : E.module.hilbert.adjointable) (h : ScalarFredholm E F)

local instance endpointEvenCoefficient : Fact (IsCStar ℂ B.alg.carrier) := ⟨B.admissible.2.1⟩

theorem isEta_scalarCycle
    (s : Susp 1 (Obj.unit (G := G) : Obj.{u} ℂ G).alg.carrier → E.module.hilbert.adjointable)
    (hmul : ∀ x y, s (x * y) - s x * s y ∈ range E.compactsInclusion)
    (hadd : ∀ x y, s (x + y) - (s x + s y) ∈ range E.compactsInclusion)
    (hsmul : ∀ (c : ℂ) x, s (c • x) - c • s x ∈ range E.compactsInclusion)
    (hstar : ∀ x, s (star x) - star (s x) ∈ range E.compactsInclusion)
    (hcircle : ∀ a, s (scalarCoefficientSection circleGenerator a) -
      (F - 1) * scalarRepresentation E a ∈ range E.compactsInclusion)
    (φ : AsymptoticMorphism (suspensionAction (suspensionAction
      (Obj.unit (G := G) : Obj.{u} ℂ G).alg.action 1) 1) E.compacts.alg.action)
    (w : QuasicentralUnit E.compacts.alg.action E.compactsInclusion (range s))
    (hφ : ∀ (f : C₀(openCube 1, ℂ)) (x : Susp 1 (Obj.unit (G := G) : Obj.{u} ℂ G).alg.carrier),
      Tendsto (fun t => E.compactsInclusion (φ.map t (scalarCoefficientSection f x)) -
        cfc (extendZero cubeCoordinate f) (E.compactsInclusion (w.unit t)) * s x)
        atTop (𝓝 0)) :
    (scalarCycle E F h).IsEta φ := by
  let w' : QuasicentralUnit E.compacts.alg.action E.compactsInclusion
      (range (scalarRepresentation E) ∪ range s) :=
    { w with
      central := by
        rintro x (⟨a, rfl⟩ | hx)
        · refine tendsto_const_nhds.congr fun t => ?_
          have h := scalarRepresentation_commute E a (E.compactsInclusion (w.unit t))
          rw [← neg_sub] at h
          exact (neg_eq_zero.mp h).symm
        · exact w.central x hx }
  exact ⟨s, w', hmul, hadd, hsmul, hstar, hcircle, hφ⟩

end Bost.Asymptotic
