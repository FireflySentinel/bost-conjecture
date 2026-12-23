module

public import Bost.Amenable.HigsonKasparovDiracRotationProduct

@[expose] public section

noncomputable section
open Set Filter Topology TopologicalSpace
open scoped CStarAlgebra ComplexOrder unitInterval

namespace Bost.Amenable.HigsonKasparov.ProperExtension

open Bost.Analytic Bost.Asymptotic Bost.KK Join

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {P : ProperSupportedObject.{u,v} G} {D : Bost.KK.Obj.{u} ℂ G} {H : HilbertObj D}
  (F : CrossedLift P H.module) (hD : ∀ (g : G) (b : D.alg.carrier), D.alg.action g b = b)
  (c : OddCycle P.obj D)
  (e : c.target.module.hilbert.V ≃ₗᵢ[ℂ] essential F hD)
  (τ : ExtensionLift P H.module)

local notation "A" => P.obj.alg.carrier

local instance rotationCompactOrderD : PartialOrder D.alg.carrier := CStarAlgebra.spectralOrder _
local instance rotationCompactStarOrderD : StarOrderedRing D.alg.carrier :=
  CStarAlgebra.spectralOrderedRing _
local instance rotationCompactPathOrder : PartialOrder D.path.alg.carrier :=
  CStarAlgebra.spectralOrder _
local instance rotationCompactPathStarOrder : StarOrderedRing D.path.alg.carrier :=
  CStarAlgebra.spectralOrderedRing _

theorem rotationDefect_compact (a b : A)
    (h11 : (liftOperator τ a).val.comp (liftOperator τ b).val - (liftOperator τ (a * b)).val ∈
      H.module.hilbert.compactOperators)
    (h11' : (targetMap F hD c.target.module.hilbert e a).comp
        (sourceMap F hD c.target.module.hilbert e b) - (liftOperator τ (a * b)).val ∈
      H.module.hilbert.compactOperators)
    (h12 : (liftOperator τ a).val.comp (targetMap F hD c.target.module.hilbert e b) -
        targetMap F hD c.target.module.hilbert e (a * b) ∈
      c.target.module.hilbert.mixedCompactOperators H.module.hilbert)
    (h12' : (targetMap F hD c.target.module.hilbert e a).comp (c.product b).val -
        targetMap F hD c.target.module.hilbert e (a * b) ∈
      c.target.module.hilbert.mixedCompactOperators H.module.hilbert)
    (h21 : (sourceMap F hD c.target.module.hilbert e a).comp (liftOperator τ b).val -
        sourceMap F hD c.target.module.hilbert e (a * b) ∈
      H.module.hilbert.mixedCompactOperators c.target.module.hilbert)
    (h21' : (c.product a).val.comp (sourceMap F hD c.target.module.hilbert e b) -
        sourceMap F hD c.target.module.hilbert e (a * b) ∈
      H.module.hilbert.mixedCompactOperators c.target.module.hilbert)
    (h22 : (sourceMap F hD c.target.module.hilbert e a).comp
        (targetMap F hD c.target.module.hilbert e b) - (c.product (a * b)).val ∈
      c.target.module.hilbert.compactOperators)
    (h22' : (c.product a).val.comp (c.product b).val - (c.product (a * b)).val ∈
      c.target.module.hilbert.compactOperators) :
    rotationDefect F hD c e τ a b ∈ (joinModule H c.target).hilbert.compactOperators := by
  have hcos2 : (cosProfile * cosProfile) 1 = 0 := cos4_zero
  have hsin2 : (sinProfile * sinProfile) 0 = 0 := sin4_zero
  refine add_mem (add_mem (add_mem (add_mem (add_mem (add_mem (add_mem ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_
  · exact block11_compact H c.target _ _ hcos2 hcos2 h11
  · exact block11_compact H c.target _ _ cosSin_one cosSin_one h11'
  · exact block12_compact H c.target _ _ hcos2 cosSin_zero mixed12_one h12
  · exact block12_compact H c.target _ _ cosSin_one hsin2 mixed12'_one h12'
  · exact block21_compact H c.target _ _ sinCos_zero hcos2 mixed21_zero h21
  · exact block21_compact H c.target _ _ hsin2 sinCos_one mixed21'_zero h21'
  · exact block22_compact H c.target _ _ sinCos_zero sinCos_zero h22
  · exact block22_compact H c.target _ _ hsin2 hsin2 h22'

end Bost.Amenable.HigsonKasparov.ProperExtension
