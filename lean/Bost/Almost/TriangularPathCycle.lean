module

public import Bost.Almost.TriangularFiber

@[expose] public section

noncomputable section
open scoped unitInterval ENNReal
open Bost.Analytic Bost.Analytic.BanachPair Bost.LocallyCompact ContinuousLinearMap

namespace Bost.Lafforgue

set_option backward.isDefEq.respectTransparency false

variable {G : Type*} [Group G] [TopologicalSpace G] {L : ContinuousLength G}
    (E : BanachPair ℂ ℂ)
    (hL : ∀ a x, E.left a x = a • x) (hR : ∀ a x, E.right a x = a • x)
    (U : WeightedBanachPairAction L E (IsometricAction.trivial : IsometricAction ℂ G ℂ).toMonoidHom)
    (P : E.moduleOperatorAlgebra) (hP : P*P = P)
    (hA : ∀ g, (1-P)*actionPairHom E hL hR U g*P = 0)

local notation "pL" => pairTriangularLeftProjection E P
local notation "pR" => pairTriangularRightProjection E P
local notation "hLp" => pairTriangularLeftProjection_sq E P hP
local notation "hRp" => pairTriangularRightProjection_sq E P hP
local notation "hLi" => pairTriangularLeftInvariant E hL hR U P hA
local notation "hRi" => pairTriangularRightInvariant E hL hR U P hA
local notation "aL" => triangularPathHom U.leftAction pL hLp hLi
local notation "aR" => triangularPathHom U.rightAction pR hRp hRi
local notation "eL" => triangularRenormLeftEquiv E hL hR U P hP hA
local notation "eR" => triangularRenormRightEquiv E hL hR U P hP hA
local notation "𝓜" => triangularRenormPair E hL hR U P hP hA
local notation "𝓤" => triangularRenormGroup E hL hR U P hP hA
local notation "β" => sectionAction (J := I) (IsometricAction.trivial : IsometricAction ℂ G ℂ)

abbrev triangularPathCovariance : WeightedPairedCovariance (IsometricAction.trivial : IsometricAction ℂ G ℂ) β L 𝓜 :=
  scalarSourceCovariance β 𝓜 𝓤

local notation "𝓟" => triangularPathCovariance E hL hR U P hP hA

abbrev triangularPathOp : C(I,E.Operator) →L[ℂ] (𝓜).Operator :=
  (renormOperator E.pathPair eL eR (triangularRenormLeft_lower E hL hR U P hP hA)
    (triangularRenormRight_lower E hL hR U P hP hA)).comp (pathOp E)

abbrev triangularConstOp : E.Operator →L[ℂ] (𝓜).Operator :=
  (triangularPathOp E hL hR U P hP hA).comp (constSection (𝕜 := ℂ))

local notation "Ψ" => triangularConstOp E hL hR U P hP hA
local notation "Ψp" => triangularPathOp E hL hR U P hP hA

theorem triangularConstOp_id : Ψ (operatorId E) = operatorId 𝓜 := by
  apply Prod.ext <;> apply ContinuousLinearMap.ext
  · intro y
    exact (eL).apply_symm_apply y
  · intro x
    exact (eR).apply_symm_apply x

theorem triangularConstOp_compose (F J : E.Operator) : Ψ (composeOperator F J) = composeOperator (Ψ F) (Ψ J) := by
  have h : constOp E (composeOperator F J) = composeOperator (E := E.pathPair) (constOp E F) (constOp E J) := rfl
  exact (congrArg (renormOperator E.pathPair eL eR _ _) h).trans (renormOperator_compose E.pathPair eL eR _ _ _ _)

theorem triangularConstOp_module (F : E.Operator) (hF : E.IsModuleOperator F) : (𝓜).IsModuleOperator (Ψ F) :=
  renormOperator_module E.pathPair eL eR _ _ _ (pathOp_isModuleOperator E _ (fun _ => hF))

theorem triangularPathOp_compact (K : C(I,E.Operator)) (hK : ∀ t, K t ∈ E.compactOperators) : Ψp K ∈ (𝓜).compactOperators :=
  renormOperator_compact E.pathPair eL eR _ _ _ (pathOp_mem_compact E K hK)

variable (F : E.moduleOperatorAlgebra)
  (hPc : Continuous fun g => U.translate g (E.operatorComponents P)-E.operatorComponents P)
  (hFc : Continuous fun g => U.translate g (E.operatorComponents F)-E.operatorComponents F)

def complexCurveFamily {Z W : Type*} [TopologicalSpace Z] [TopologicalSpace W]
    (f : Z × ℂ → W) (h : Continuous f) (z : Z) : C(I,W) :=
  ⟨fun t => f (z,((t : ℝ) : ℂ)),h.comp (continuous_const.prodMk (Complex.continuous_ofReal.comp continuous_subtype_val))⟩

theorem complexCurveFamily_continuous {Z W : Type*} [TopologicalSpace Z] [TopologicalSpace W]
    (f : Z × ℂ → W) (h : Continuous f) : Continuous (complexCurveFamily f h) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact h.comp (continuous_fst.prodMk (Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_snd)))

def triangularConjugatePath (g : G) : C(I,E.Operator) :=
  complexCurveFamily (fun z : G × ℂ => triangularConjugate E hL hR U P F z.1 z.2)
    (triangularConjugate_continuous E hL hR U P F hPc hFc) g

theorem triangularConjugatePath_continuous : Continuous (triangularConjugatePath E hL hR U P F hPc hFc) :=
  complexCurveFamily_continuous (fun z : G × ℂ => triangularConjugate E hL hR U P F z.1 z.2)
    (triangularConjugate_continuous E hL hR U P F hPc hFc)

theorem triangularConstOp_translate (g : G) : (𝓤).translate g (Ψ (E.operatorComponents F)) =
    Ψp (triangularConjugatePath E hL hR U P F hPc hFc g) := by
  apply Prod.ext <;> apply ContinuousLinearMap.ext
  · intro y
    change (eL) (aL g ((eL).symm ((eL) ((constOp E (E.operatorComponents F)).1 ((eL).symm ((eL) (aL g⁻¹ ((eL).symm y)))))))) = _
    refine (conjugated_triple (eL) (aL g) (constOp E (E.operatorComponents F)).1 (aL g⁻¹) y).trans ?_
    apply congrArg (eL)
    apply ContinuousMap.ext
    intro t
    change triangularOp U.leftAction pL ((t : ℝ) : ℂ) g ((E.operatorComponents F).1
      (triangularOp U.leftAction pL ((t : ℝ) : ℂ) g⁻¹ ((eL).symm y t))) =
      (E.operatorComponents (deformedPair E hL hR U P g⁻¹ ((t : ℝ) : ℂ))).1
        ((E.operatorComponents F).1 ((E.operatorComponents (deformedPair E hL hR U P g ((t : ℝ) : ℂ))).1 ((eL).symm y t)))
    have hl := pairTriangular_left_component E hL hR U P ((t : ℝ) : ℂ) g
    have hr := pairTriangular_left_component E hL hR U P ((t : ℝ) : ℂ) g⁻¹
    rw [inv_inv] at hr
    change (E.operatorComponents (deformedPair E hL hR U P g⁻¹ ((t : ℝ) : ℂ))).1 = _ at hl
    change (E.operatorComponents (deformedPair E hL hR U P g ((t : ℝ) : ℂ))).1 = _ at hr
    rw [hl,hr]
  · intro x
    change (eR) (aR g ((eR).symm ((eR) ((constOp E (E.operatorComponents F)).2 ((eR).symm ((eR) (aR g⁻¹ ((eR).symm x)))))))) = _
    refine (conjugated_triple (eR) (aR g) (constOp E (E.operatorComponents F)).2 (aR g⁻¹) x).trans ?_
    apply congrArg (eR)
    exact ContinuousMap.ext fun t => rfl

include hPc hFc in
theorem triangularPath_defects
    (hP' : ∀ g, U.translate g (E.operatorComponents P)-E.operatorComponents P ∈ E.compactOperators)
    (hF' : ∀ g, U.translate g (E.operatorComponents F)-E.operatorComponents F ∈ E.compactOperators) :
    (𝓟).HasCompactDefects (Ψ (E.operatorComponents F)) := by
  apply scalarSourceCov_defects
  · intro g
    change (𝓤).translate g (Ψ (E.operatorComponents F))-Ψ (E.operatorComponents F) ∈ (𝓜).compactOperators
    rw [triangularConstOp_translate E hL hR U P hP hA F hPc hFc]
    change Ψp (triangularConjugatePath E hL hR U P F hPc hFc g)-Ψp (constSection (𝕜 := ℂ) (E.operatorComponents F)) ∈ (𝓜).compactOperators
    rw [← map_sub]
    exact triangularPathOp_compact E hL hR U P hP hA _ (fun t =>
      triangularConjugate_compact E hL hR U P F hP hP' hF' g ((t : ℝ) : ℂ))
  · have h := triangularConjugatePath_continuous E hL hR U P F hPc hFc
    refine (((Ψp).continuous.comp h).sub (continuous_const (y := Ψ (E.operatorComponents F)))).congr fun g => ?_
    change Ψp (triangularConjugatePath E hL hR U P F hPc hFc g)-Ψ (E.operatorComponents F) = _
    rw [triangularConstOp_translate E hL hR U P hP hA F hPc hFc]

end Bost.Lafforgue
