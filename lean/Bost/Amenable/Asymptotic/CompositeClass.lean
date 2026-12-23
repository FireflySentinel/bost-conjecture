module

public import Bost.Amenable.Asymptotic.Morphism
public import Bost.Amenable.Asymptotic.EndpointClass
public import Bost.Amenable.Asymptotic.ProductCycle
public import Bost.Amenable.Asymptotic.ScalarCycle
public import Bost.Amenable.Asymptotic.EtaEvenClass
public import Bost.Amenable.Asymptotic.ConstantPath

@[expose] public section

noncomputable section
open Set Filter Topology
open scoped unitInterval ZeroAtInfty

namespace Bost.Asymptotic

open Analytic Statement KK Criterion.Universal

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] {B : Obj.{u} ℂ G}
  (E : HilbertObj B)

local instance compositeClassCoefficient : Fact (IsCStar ℂ B.alg.carrier) := ⟨B.admissible.2.1⟩

theorem mk_eq_evenEta_of_homotopy
    (χ φ₁ : AsymptoticMorphism (suspensionAction (suspensionAction
      (Obj.unit (G := G) : Obj.{u} ℂ G).alg.action 1) 1) E.compacts.alg.action)
    (H : Relation.EqvGen (fun x y => Nonempty (Homotopy x y)) χ φ₁)
    (F : E.module.hilbert.adjointable) (hF : ScalarFredholm E F)
    (hz : (scalarCycle E F hF).IsEta φ₁) :
    Quotient.mk (moduleHomotopySetoid (Obj.unit (G := G) : Obj.{u} ℂ G).susp.susp B) ⟨E, χ⟩ =
      evenEta (Obj.unit (G := G)) B
        (Quotient.mk (evenHomotopySetoid (Obj.unit (G := G)) B) (scalarCycle E F hF)) := by
  have h := E.classes_eq_of_eqvGen (A := (Obj.unit (G := G) : Obj.{u} ℂ G).susp.susp) H
  exact h.trans (evenEta_mk (scalarCycle E F hF) φ₁ hz).symm

theorem exists_mk_eq_evenEta_of_endpoint (m n P Q : E.module.hilbert.adjointable)
    (S : Set E.module.hilbert.adjointable)
    (hMN : ProductData (multiplierAction E.module)
      (fun x => x.val ∈ E.module.hilbert.compactOperators) m n P Q)
    (χ φ₁ : AsymptoticMorphism (suspensionAction (suspensionAction
      (Obj.unit (G := G) : Obj.{u} ℂ G).alg.action 1) 1) E.compacts.alg.action)
    (H : Relation.EqvGen (fun x y => Nonempty (Homotopy x y)) χ φ₁)
    (w : QuasicentralUnit E.compacts.alg.action E.compactsInclusion
      (S ∪ range (endpointSymbol (G := G) m P Q :
        Susp 1 (Obj.unit (G := G) : Obj.{u} ℂ G).alg.carrier → E.module.hilbert.adjointable)))
    (hφ : ∀ (f : C₀(openCube 1, ℂ)) (x : Susp 1 (Obj.unit (G := G) : Obj.{u} ℂ G).alg.carrier),
      Tendsto (fun t => E.compactsInclusion (φ₁.map t (scalarCoefficientSection f x)) -
        cfc (extendZero cubeCoordinate f) (E.compactsInclusion (w.unit t)) *
          endpointSymbol m P Q x) atTop (𝓝 0)) :
    ∃ hF : ScalarFredholm E (m * (2 * P - 1) + Complex.I • (n * (2 * Q - 1))),
      Quotient.mk (moduleHomotopySetoid (Obj.unit (G := G) : Obj.{u} ℂ G).susp.susp B) ⟨E, χ⟩ =
        evenEta (Obj.unit (G := G)) B
          (Quotient.mk (evenHomotopySetoid (Obj.unit (G := G)) B) (scalarCycle E _ hF)) := by
  obtain ⟨h₀, h₁, heq⟩ := exists_scalarCycle_eq_of_productData E hMN
  have hz := isEta_endpoint E m n hMN h₀ φ₁ (w.restrict subset_union_right) hφ
  exact ⟨h₁, (mk_eq_evenEta_of_homotopy E χ φ₁ H _ h₀ hz).trans
    (congrArg (evenEta (Obj.unit (G := G)) B) heq)⟩

end Bost.Asymptotic
