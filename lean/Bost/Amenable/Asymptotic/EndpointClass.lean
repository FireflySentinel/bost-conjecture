module

public import Bost.Amenable.Asymptotic.EndpointEven
public import Bost.Amenable.Asymptotic.CompositeGeneric
public import Bost.Amenable.Asymptotic.ProductCycle

@[expose] public section

noncomputable section
open Set Filter Topology TopologicalSpace
open scoped ZeroAtInfty

namespace Bost.Asymptotic

open Analytic Statement KK Criterion.Universal

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] {B : Obj.{u} ℂ G} (E : HilbertObj B)

local instance endpointClassCoefficient : Fact (IsCStar ℂ B.alg.carrier) := ⟨B.admissible.2.1⟩

theorem isEta_endpoint {P Q : E.module.hilbert.adjointable}
    (m n : E.module.hilbert.adjointable)
    (hMN : ProductData (multiplierAction E.module)
      (fun x => x.val ∈ E.module.hilbert.compactOperators) m n P Q)
    (h : ScalarFredholm E
      ((cfc (fun w : ℂ => Complex.exp (2 * Real.pi * Complex.I * (1 - w))) m - 1) * P * Q + 1))
    (φ : AsymptoticMorphism (suspensionAction (suspensionAction
      (Obj.unit (G := G) : Obj.{u} ℂ G).alg.action 1) 1) E.compacts.alg.action)
    (w : QuasicentralUnit E.compacts.alg.action E.compactsInclusion
      (range (endpointSymbol (G := G) m P Q :
        Susp 1 (Obj.unit (G := G) : Obj.{u} ℂ G).alg.carrier → E.module.hilbert.adjointable)))
    (hφ : ∀ (f : C₀(openCube 1, ℂ)) (x : Susp 1 (Obj.unit (G := G) : Obj.{u} ℂ G).alg.carrier),
      Tendsto (fun t => E.compactsInclusion (φ.map t (scalarCoefficientSection f x)) -
        cfc (extendZero cubeCoordinate f) (E.compactsInclusion (w.unit t)) *
          endpointSymbol m P Q x) atTop (𝓝 0)) :
    (scalarCycle E _ h).IsEta φ := by
  let : PartialOrder E.module.hilbert.adjointable := CStarAlgebra.spectralOrder _
  let : StarOrderedRing E.module.hilbert.adjointable := CStarAlgebra.spectralOrderedRing _
  obtain ⟨K, hK, -, -⟩ := E.exists_compactIdeal
  have hmem {x : E.module.hilbert.adjointable} (hx : x ∈ K.ideal) :
      x ∈ range E.compactsInclusion := (E.mem_range_compactsInclusion _).mpr ((hK _).mp hx)
  have hm0 : 0 ≤ m := by
    obtain ⟨b, hb⟩ := hMN.positive_left
    rw [hb]
    exact star_mul_self_nonneg _
  have msa : IsSelfAdjoint m := .of_nonneg hm0
  have hm1 : ‖m‖ ≤ 1 := by
    have h1 : ‖m * m‖ ≤ 1 := by
      refine (CStarAlgebra.norm_le_one_iff_of_nonneg _ msa.mul_self_nonneg).mpr ?_
      rw [← hMN.square]
      obtain ⟨b, hb⟩ := hMN.positive_right
      have nsa : IsSelfAdjoint n := hb ▸ IsSelfAdjoint.star_mul_self b
      exact le_add_of_nonneg_right nsa.mul_self_nonneg
    rw [msa.norm_mul_self] at h1
    nlinarith [norm_nonneg m]
  have hW : IsSelfAdjoint (1 - m) := (IsSelfAdjoint.one _).sub msa
  have H := projectionPair_of_productData K (fun x => hK x) hMN
  obtain ⟨hmul, hstar⟩ := endpointSymbol_mul_star_mem (G := G) K m P Q hW H
  refine isEta_scalarCycle E _ h (endpointSymbol m P Q) (fun x z => hmem (hmul x z))
    (fun x z => ?_) (fun c x => ?_) (fun x => hmem (hstar x)) (fun a => ?_) φ w hφ
  · rw [endpointSymbol_add, sub_self]
    exact ⟨0, map_zero _⟩
  · rw [endpointSymbol_smul, sub_self]
    exact ⟨0, map_zero _⟩
  · change endpointSymbol m P Q (scalarCoefficientSection circleGenerator a) -
      (((cfc (fun w : ℂ => Complex.exp (2 * Real.pi * Complex.I * (1 - w))) m - 1) * P * Q + 1)
        - 1) * ((Obj.unitDown.{u} (G := G) a : ℂ) • (1 : E.module.hilbert.adjointable)) ∈ _
    rw [endpointSymbol_circle m P Q hm0 hm1 a, sub_self]
    exact ⟨0, map_zero _⟩

end Bost.Asymptotic
