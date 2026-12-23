module

public import Bost.Amenable.Asymptotic.EtaCycle
public import Bost.Amenable.Asymptotic.EtaUnit
public import Bost.Amenable.Asymptotic.EtaCentral

@[expose] public section

noncomputable section
open Set Filter Topology TopologicalSpace
open scoped ZeroAtInfty

namespace Bost.Asymptotic

open Analytic Statement KK Criterion.Universal

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G]

namespace OddCycle

variable {A B : Obj.{u} ℂ G} (c : OddCycle A B)

def IsEta (φ : AsymptoticMorphism (suspensionAction A.alg.action 1) c.target.compacts.alg.action) :
    Prop :=
  ∃ w : QuasicentralUnit c.target.compacts.alg.action c.target.compactsInclusion c.centralSet,
    ∀ (f : C₀(openCube 1, ℂ)) (a : A.alg.carrier), Tendsto (fun t =>
      c.target.compactsInclusion (φ.map t (scalarCoefficientSection f a)) -
        cfc (extendZero cubeCoordinate f) (c.target.compactsInclusion (w.unit t)) * c.product a)
      atTop (𝓝 0)

theorem exists_isEta [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    [SecondCountableTopology G] : ∃ φ, c.IsEta φ := by
  obtain ⟨w⟩ := c.target.exists_quasicentralUnit c.centralSet c.isSeparable_centralSet
    c.continuous_orbit_of_mem_centralSet
  obtain ⟨φ, hφ⟩ := c.target.exists_centralAsymptoticMorphism c.product
    c.continuous_orbit_product c.product_mul_sub_mem
    (fun a b => by
      have h : c.product (a + b) - (c.product a + c.product b) = 0 := by
        simp only [product, map_add, add_mul, sub_self]
      rw [h]
      exact ⟨0, map_zero _⟩)
    (fun r a => by
      have h : c.product (r • a) - r • c.product a = 0 := by
        simp only [product, map_smul, smul_mul_assoc, sub_self]
      rw [h]
      exact ⟨0, map_zero _⟩)
    c.product_star_sub_mem A.alg.action c.translate_product_sub_mem
    (w.restrict subset_union_right)
  exact ⟨φ, w, hφ⟩

end OddCycle

end Bost.Asymptotic
