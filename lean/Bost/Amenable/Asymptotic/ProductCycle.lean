module

public import Bost.Amenable.Asymptotic.ScalarCycle
public import Bost.Amenable.Asymptotic.ProductLift
public import Bost.Amenable.Asymptotic.CompactIdeal

@[expose] public section

noncomputable section
open Set Filter Topology TopologicalSpace ContinuousLinearMap Real
open scoped unitInterval

namespace Bost.Asymptotic

open Analytic Statement KK Criterion.Universal OAI.Pureness

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] {B : Obj.{u} ℂ G} (E : HilbertObj B)

local instance productCycleCoefficient : Fact (IsCStar ℂ B.alg.carrier) := ⟨B.admissible.2.1⟩

theorem exists_scalarCycle_eq_of_productData [IsTopologicalGroup G]
    {M N P Q : E.module.hilbert.adjointable}
    (h : ProductData (multiplierAction E.module)
      (fun x => x.val ∈ E.module.hilbert.compactOperators) M N P Q) :
    ∃ (h₀ : ScalarFredholm E
          ((cfc (fun w : ℂ => Complex.exp (2 * π * Complex.I * (1 - w))) M - 1) * P * Q + 1))
      (h₁ : ScalarFredholm E (M * (2 * P - 1) + Complex.I • (N * (2 * Q - 1)))),
      Quotient.mk (evenHomotopySetoid (Obj.unit (G := G)) B) (scalarCycle E _ h₀) =
        Quotient.mk (evenHomotopySetoid (Obj.unit (G := G)) B) (scalarCycle E _ h₁) := by
  obtain ⟨K, hKc, hKD, hKg⟩ := E.exists_compactIdeal
  obtain ⟨Γ, h0, h1, hD, hiso, hcoiso, htr⟩ :=
    exists_productOperatorPath (multiplierAction E.module) K hKD hKg hKc h
  have hred (s : I) : ScalarFredholm E (Γ s) :=
    { isometry := hiso s
      coisometry := hcoiso s
      translate := fun g => htr g s
      continuous := hD s }
  have h₀ := h0 ▸ hred 0
  have h₁ := h1 ▸ hred 1
  exact ⟨h₀, h₁, scalarCycle_mk_eq_of_path E _ _ h₀ h₁ Γ h0 h1 hiso hcoiso htr
    (continuous_action_of_mem_contElems (multiplierAction E.module) Γ hD)⟩

end Bost.Asymptotic
