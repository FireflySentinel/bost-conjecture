module

public import Bost.Criterion.Gamma.CornerObject
public import Bost.Criterion.Gamma.CornerOperators
public import Bost.Criterion.Gamma.CornerSpace
public import Bost.Criterion.Gamma.CornerComplete
public import Bost.Criterion.Gamma.GenericCycle

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure TopologicalSpace ContinuousLinearMap
open scoped ENNReal InnerProductSpace

namespace Bost.Criterion.Gamma

open Analytic Statement LocallyCompact KK Haar Criterion.Universal OAI.WeakPureInfiniteness

universe u v

set_option backward.isDefEq.respectTransparency false

theorem linkCorner_second
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]
    (D : Obj.{max u v} ℂ G) {X : Obj.{max u v} ℂ G}
    (act : G → (Regular.coeffModule μ D).V ≃ₗᵢ[ℂ] (Regular.coeffModule μ D).V)
    (act_one : ∀ x, act 1 x = x) (act_mul : ∀ g h x, act (g*h) x = act g (act h x))
    (act_right : ∀ g x b, act g ((Regular.coeffModule μ D).right b x) =
      (Regular.coeffModule μ D).right (D.alg.action g b) (act g x))
    (act_inner : ∀ g x y, (Regular.coeffModule μ D).inner (act g x) (act g y) =
      D.alg.action g ((Regular.coeffModule μ D).inner x y))
    [(Regular.genericModule D (Regular.coeffModule μ D) act act_one act_mul act_right
      act_inner).StronglyContinuous]
    (hcg : (Regular.coeffModule μ D).CountablyGenerated)
    (φ : X.alg.carrier →⋆ₙₐ[ℂ] (Regular.genericModule D (Regular.coeffModule μ D) act act_one act_mul
      act_right act_inner).hilbert.adjointable)
    (hφ : ∀ a, ‖φ a‖ ≤ ‖a‖)
    (heφ : ∀ (g : G) a, (Regular.genericModule D (Regular.coeffModule μ D) act act_one act_mul
      act_right act_inner).translate g (φ a) = φ (X.alg.action g a))
    (hφC : ∀ a, (φ a).val ∈ (Regular.genericModule D (Regular.coeffModule μ D) act act_one act_mul
      act_right act_inner).hilbert.compactOperators)
    (d : D.alg.carrier) (z : essentialHilbert D) :
    cornerOperator.{u,v} μ D
        (((linkCorner (Regular.genericModule D (Regular.coeffModule μ D) act act_one act_mul
          act_right act_inner) hcg φ hφ heφ hφC).corner.toHom d).val)
        (cornerSecond.{u,v} μ D z) =
      cornerSecond.{u,v} μ D (essentialCoefficient D d z) :=
  corner_second μ D d
    (((linkCorner (Regular.genericModule D (Regular.coeffModule μ D) act act_one act_mul
      act_right act_inner) hcg φ hφ heφ hφC).corner.toHom d).val) (fun _ => rfl) z

theorem linkCorner_first
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]
    (D : Obj.{max u v} ℂ G) {X : Obj.{max u v} ℂ G}
    (act : G → (Regular.coeffModule μ D).V ≃ₗᵢ[ℂ] (Regular.coeffModule μ D).V)
    (act_one : ∀ x, act 1 x = x) (act_mul : ∀ g h x, act (g*h) x = act g (act h x))
    (act_right : ∀ g x b, act g ((Regular.coeffModule μ D).right b x) =
      (Regular.coeffModule μ D).right (D.alg.action g b) (act g x))
    (act_inner : ∀ g x y, (Regular.coeffModule μ D).inner (act g x) (act g y) =
      D.alg.action g ((Regular.coeffModule μ D).inner x y))
    [(Regular.genericModule D (Regular.coeffModule μ D) act act_one act_mul act_right
      act_inner).StronglyContinuous]
    (hcg : (Regular.coeffModule μ D).CountablyGenerated)
    (φ : X.alg.carrier →⋆ₙₐ[ℂ] (Regular.genericModule D (Regular.coeffModule μ D) act act_one act_mul
      act_right act_inner).hilbert.adjointable)
    (hφ : ∀ a, ‖φ a‖ ≤ ‖a‖)
    (heφ : ∀ (g : G) a, (Regular.genericModule D (Regular.coeffModule μ D) act act_one act_mul
      act_right act_inner).translate g (φ a) = φ (X.alg.action g a))
    (hφC : ∀ a, (φ a).val ∈ (Regular.genericModule D (Regular.coeffModule μ D) act act_one act_mul
      act_right act_inner).hilbert.compactOperators)
    (d : D.alg.carrier) (y : Lp (essentialHilbert D) 2 μ) :
    cornerOperator.{u,v} μ D
        (((linkCorner (Regular.genericModule D (Regular.coeffModule μ D) act act_one act_mul
          act_right act_inner) hcg φ hφ heφ hφC).corner.toHom d).val)
        (cornerFirst.{u,v} μ D y) = 0 :=
  corner_first μ D d
    (((linkCorner (Regular.genericModule D (Regular.coeffModule μ D) act act_one act_mul
      act_right act_inner) hcg φ hφ heφ hφC).corner.toHom d).val) (fun _ => rfl) y

end Bost.Criterion.Gamma
