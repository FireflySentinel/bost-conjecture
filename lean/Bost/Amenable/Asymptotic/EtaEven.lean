module

public import Bost.Amenable.Asymptotic.Cycle
public import Bost.Amenable.Asymptotic.EtaModule
public import Bost.Amenable.Asymptotic.EtaEvenGeneric

@[expose] public section

noncomputable section
open Set Filter Topology TopologicalSpace
open scoped ZeroAtInfty

namespace Bost.Asymptotic

open Analytic Statement KK Criterion.Universal

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G]

namespace EvenCycle

variable {A B : Obj.{u} ℂ G} (c : EvenCycle A B)

def IsEta (φ : AsymptoticMorphism (suspensionAction (suspensionAction A.alg.action 1) 1)
    c.target.compacts.alg.action) : Prop :=
  ∃ (s : Susp 1 A.alg.carrier → c.target.module.hilbert.adjointable)
    (w : QuasicentralUnit c.target.compacts.alg.action c.target.compactsInclusion
      (range c.representation ∪ range s)),
    (∀ x y, s (x * y) - s x * s y ∈ range c.target.compactsInclusion) ∧
    (∀ x y, s (x + y) - (s x + s y) ∈ range c.target.compactsInclusion) ∧
    (∀ (r : ℂ) x, s (r • x) - r • s x ∈ range c.target.compactsInclusion) ∧
    (∀ x, s (star x) - star (s x) ∈ range c.target.compactsInclusion) ∧
    (∀ a, s (scalarCoefficientSection circleGenerator a) - (c.operator - 1) * c.representation a ∈
      range c.target.compactsInclusion) ∧
    ∀ (f : C₀(openCube 1, ℂ)) (x : Susp 1 A.alg.carrier), Tendsto (fun t =>
      c.target.compactsInclusion (φ.map t (scalarCoefficientSection f x)) -
        cfc (extendZero cubeCoordinate f) (c.target.compactsInclusion (w.unit t)) * s x)
      atTop (𝓝 0)

theorem exists_isEta [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    [SecondCountableTopology G] : ∃ φ, c.IsEta φ := by
  have : SeparableSpace c.target.compacts.alg.carrier := c.target.compacts.admissible.2.2
  have : c.target.compacts.alg.action.StronglyContinuous := c.target.compacts.continuous
  have : A.alg.action.PreservesStar := A.admissible.1
  obtain ⟨s, w, φ, h⟩ := exists_evenAsymptoticMorphism_adjointable c.target.module.hilbert
    c.target.compacts.alg (multiplierAction c.target.module) c.target.compactsInclusion
    c.target.compactsInclusion_injective c.target.exists_compactsInclusion_mul
    c.target.compactsInclusion_equivariant A.alg.action c.representation
    c.representation_equivariant c.operator
    (fun a => (c.target.mem_range_compactsInclusion _).mpr (c.compact_isometry a))
    (fun a => (c.target.mem_range_compactsInclusion _).mpr (c.compact_coisometry a))
    (fun g a => (c.target.mem_range_compactsInclusion _).mpr (c.compact_translate g a))
    (fun a => (c.target.mem_range_compactsInclusion _).mpr (c.compact_commutator a))
    c.continuous_translate
  exact ⟨φ, s, w, h⟩

end EvenCycle

end Bost.Asymptotic
