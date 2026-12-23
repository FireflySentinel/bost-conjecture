module

public import Bost.Criterion.Universal
public import Bost.Criterion.Universal.MeyerCompactValue

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace

namespace Bost.Criterion.Gamma

open KK KK.Group Analytic Statement KK.Factorization Universal

universe u v w w'

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  {C : Type w'} [Category.{w} C] [Preadditive C] (F : StarObj.{u} 𝕜 G ⥤ C)
  (hH : HomotopyInvariant F) (hS : Stable F) (hE : SplitExact F)
  {X Y : Obj.{u} 𝕜 G} (E : EquivariantHilbertModule.{u} Y.alg.action) [E.StronglyContinuous]
  (hcg : E.hilbert.CountablyGenerated) (φ : X.alg.carrier →⋆ₙₐ[𝕜] ↥(E.hilbert.adjointable))
  (hφ : ∀ a, ‖φ a‖ ≤ ‖a‖) (heφ : ∀ (g : G) a, E.translate g (φ a) = φ (X.alg.action g a))
  (hφC : ∀ a, (φ a).val ∈ E.hilbert.compactOperators)

local instance compactValueModule (c : X.Cycle Y) : c.E.StronglyContinuous := c.continuous_module

local instance compactValueSeparable (c : X.Cycle Y) : SeparableSpace c.E.hilbert.V := moduleSeparable c

local instance compactValueCoefficient : Fact (IsCStar 𝕜 Y.alg.carrier) := ⟨Y.admissible.2.1⟩

def compactCycle : X.Cycle Y := compactRepContinuous E hcg φ hφ heφ hφC

def compactStabilized : X.Cycle Y := addEvenStandard (compactCycle E hcg φ hφ heφ hφC)

def compactCorner : EquivHom Y (compactObj (compactStabilized E hcg φ hφ heφ hφC).E) :=
  (addedEvenStandard (compactCycle E hcg φ hφ heφ hφC)).cornerData.corner

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem compactStabilized_mem (a : X.alg.carrier) :
    (repHom (compactStabilized E hcg φ hφ heφ hφC) a).val ∈
      (compactStabilized E hcg φ hφ heφ hφC).E.hilbert.compactOperators := by
  have h0 : (selfCycle (EquivHom.zero X Y)).representation a = 0 := by
    refine ContinuousLinearMap.ext fun y => ?_
    change (0 : Y.alg.carrier) * (show Y.alg.carrier from y) = 0
    exact zero_mul _
  exact diagOp_mem_compact _ _ (hφC a) (by
    change (selfCycle (EquivHom.zero X Y)).representation a ∈ _
    rw [h0]
    exact zero_mem _)

theorem compactStabilized_value :
    (meyerLift F hH hS hE).map (cls (compactCycle E hcg φ hφ heφ hφC)) ≫
        F.map (X := Y) (Y := compactObj (compactStabilized E hcg φ hφ heφ hφC).E)
          (compactCorner E hcg φ hφ heφ hφC) =
      F.map (X := X) (Y := compactObj (compactStabilized E hcg φ hφ heφ hφC).E)
        (compactRepHom (compactStabilized E hcg φ hφ heφ hφC)
          (compactStabilized_mem E hcg φ hφ heφ hφC)) := by
  have hM := Universal.stable_moritaStable hH hS
  let e := MeyerExtension.ofHomNaturality F (fun {A B} x => Universal.classValue hH hM hE x)
    (fun f => Universal.classValue_ofHom hH hM hE f)
    (fun f x => Universal.classValue_left hH hM hE f x)
    (fun x f => Universal.classValue_right hH hM hE x f)
  have h : (meyerLift F hH hS hE).map (cls (compactCycle E hcg φ hφ heφ hφC)) =
      Universal.classValue hH hM hE (cls (compactCycle E hcg φ hφ heφ hφC)) :=
    MeyerExtension.map_eq (meyerExtension F hH hS hE) e _
  have hsa : Uniqueness.IsSA (compactCycle E hcg φ hφ heφ hφC) :=
    star_zero (compactCycle E hcg φ hφ heφ hφC).E.hilbert.adjointable
  have hg : (compactStabilized E hcg φ hφ heφ hφC).grading = 1 := by
    refine Subtype.ext (ContinuousLinearMap.ext fun x => ?_)
    exact SumSpace.ext rfl rfl
  have hv := cycleValue_compact hH hM hE (compactStabilized E hcg φ hφ heφ hφC)
    (addEvenStandard_SA _ hsa) (addedEvenStandard _)
    (compactStabilized_mem E hcg φ hφ heφ hφC) hg
  have hi : IsIso (F.map (X := Y) (Y := compactObj (compactStabilized E hcg φ hφ heφ hφC).E)
      (compactCorner E hcg φ hφ heφ hφC)) :=
    hM Y (addedEvenStandard (compactCycle E hcg φ hφ heφ hφC)).cornerData
  rw [h, Universal.classValue_cls, Universal.normalizedValue_of_SA hM hE _ hsa]
  erw [hv]
  exact (Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (@IsIso.inv_hom_id _ _ _ _ _ hi)).trans (Category.comp_id _))

end Bost.Criterion.Gamma
