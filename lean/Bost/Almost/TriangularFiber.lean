module

public import Bost.Almost.TriangularRenorm
public import Bost.Almost.TriangularDefect

@[expose] public section

noncomputable section
open scoped unitInterval ENNReal
open Bost.Analytic Bost.Analytic.BanachPair Bost.LocallyCompact ContinuousLinearMap
open WeightedAction

namespace Bost.Lafforgue

set_option backward.isDefEq.respectTransparency false

variable {G : Type*} [Group G] [TopologicalSpace G] {L : ContinuousLength G}
    (E : BanachPair ℂ ℂ)
    (hL : ∀ a x, E.left a x = a • x) (hR : ∀ a x, E.right a x = a • x)
    (U : WeightedBanachPairAction L E (IsometricAction.trivial : IsometricAction ℂ G ℂ).toMonoidHom)
    (P : E.moduleOperatorAlgebra) (hP : P*P = P)
    (hA : ∀ g, (1-P)*actionPairHom E hL hR U g*P = 0)
    (t : I)

local notation "pL" => pairTriangularLeftProjection E P
local notation "pR" => pairTriangularRightProjection E P
local notation "cL" => (1+‖pL‖*‖1-pL‖)
local notation "cR" => (1+‖pR‖*‖1-pR‖)
local notation "hLp" => pairTriangularLeftProjection_sq E P hP
local notation "hRp" => pairTriangularRightProjection_sq E P hP
local notation "hLi" => pairTriangularLeftInvariant E hL hR U P hA
local notation "hRi" => pairTriangularRightInvariant E hL hR U P hA
local notation "aL" => triangularActionHom U.leftAction pL hLp hLi ((t : ℝ) : ℂ)
local notation "aR" => triangularActionHom U.rightAction pR hRp hRi ((t : ℝ) : ℂ)

theorem unitInterval_norm_sub_one (t : I) : ‖((t : ℝ) : ℂ)-1‖ ≤ 1 := by
  rw [← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr t.property.2)]
  linarith [t.property.1]

local notation "hLg" => triangularOp_bound U.leftAction pL ((t : ℝ) : ℂ) (unitInterval_norm_sub_one t)
local notation "hRg" => triangularOp_bound U.rightAction pR ((t : ℝ) : ℂ) (unitInterval_norm_sub_one t)

abbrev triangularFiberLeft := OrbitNormSpace L aL (cL_nonneg E P) hLg
abbrev triangularFiberRight := OrbitNormSpace L aR (cR_nonneg E P) hRg

def triangularFiberLeftEquiv : E.Left ≃L[ℂ] triangularFiberLeft E hL hR U P hP hA t :=
  orbitNormEquiv L aL (cL_nonneg E P) hLg

def triangularFiberRightEquiv : E.Right ≃L[ℂ] triangularFiberRight E hL hR U P hP hA t :=
  orbitNormEquiv L aR (cR_nonneg E P) hRg

local notation "eL" => triangularFiberLeftEquiv E hL hR U P hP hA t
local notation "eR" => triangularFiberRightEquiv E hL hR U P hP hA t

theorem triangularFiberLeft_lower (x : triangularFiberLeft E hL hR U P hP hA t) : ‖(eL).symm x‖ ≤ ‖x‖ :=
  (orbitNormEquiv_lower L aL (cL_nonneg E P) hLg ((eL).symm x)).trans_eq (congrArg norm ((eL).apply_symm_apply x))

theorem triangularFiberRight_lower (x : triangularFiberRight E hL hR U P hP hA t) : ‖(eR).symm x‖ ≤ ‖x‖ :=
  (orbitNormEquiv_lower L aR (cR_nonneg E P) hRg ((eR).symm x)).trans_eq (congrArg norm ((eR).apply_symm_apply x))

abbrev triangularFiberPair : BanachPair ℂ ℂ := by
  letI : CompleteSpace (triangularFiberLeft E hL hR U P hP hA t) :=
    (isClosed_orbitNormSpace L aL (cL_nonneg E P) hLg).completeSpace_coe
  letI : CompleteSpace (triangularFiberRight E hL hR U P hP hA t) :=
    (isClosed_orbitNormSpace L aR (cR_nonneg E P) hRg).completeSpace_coe
  exact renormPair E eL eR (triangularFiberLeft_lower E hL hR U P hP hA t) (triangularFiberRight_lower E hL hR U P hP hA t)

abbrev triangularFiberLeftAction : WeightedAction (𝕜 := ℂ) L (triangularFiberLeft E hL hR U P hP hA t) :=
  orbitNormAction L aL (cL_nonneg E P) hLg (triangularAction_continuous U.leftAction pL hLp hLi ((t : ℝ) : ℂ))

abbrev triangularFiberRightAction : WeightedAction (𝕜 := ℂ) L (triangularFiberRight E hL hR U P hP hA t) :=
  orbitNormAction L aR (cR_nonneg E P) hRg (triangularAction_continuous U.rightAction pR hRp hRi ((t : ℝ) : ℂ))

local notation "𝓜" => triangularFiberPair E hL hR U P hP hA t
local notation "UL" => triangularFiberLeftAction E hL hR U P hP hA t
local notation "UR" => triangularFiberRightAction E hL hR U P hP hA t

theorem triangularFiber_left_scalar (a : ℂ) (x : (𝓜).Left) : (𝓜).left a x = a • x := by
  change (eL) (E.left a ((eL).symm x)) = a • x
  rw [hL,map_smul,ContinuousLinearEquiv.apply_symm_apply]

theorem triangularFiber_right_scalar (a : ℂ) (x : (𝓜).Right) : (𝓜).right a x = a • x := by
  change (eR) (E.right a ((eR).symm x)) = a • x
  rw [hR,map_smul,ContinuousLinearEquiv.apply_symm_apply]

def triangularFiberCovariance : WeightedPairedCovariance (IsometricAction.trivial : IsometricAction ℂ G ℂ)
    (IsometricAction.trivial : IsometricAction ℂ G ℂ) L 𝓜 :=
  scalarCovariance 𝓜 (triangularFiber_left_scalar E hL hR U P hP hA t)
    (triangularFiber_right_scalar E hL hR U P hP hA t) UL UR
    (fun g y x => equiv_conjugated_pair (eL) (eR) (aL g) (aR g) (fun y x => E.pairing y x)
      (pairTriangular_invariant E hL hR U P hP hA ((t : ℝ) : ℂ) g) y x)

abbrev triangularFiberOp : E.Operator →L[ℂ] (𝓜).Operator :=
  renormOperator E eL eR (triangularFiberLeft_lower E hL hR U P hP hA t)
    (triangularFiberRight_lower E hL hR U P hP hA t)

theorem triangularFiberOp_id : triangularFiberOp E hL hR U P hP hA t (operatorId E) = operatorId 𝓜 := by
  apply Prod.ext <;> apply ContinuousLinearMap.ext
  · intro y
    exact (eL).apply_symm_apply y
  · intro x
    exact (eR).apply_symm_apply x

theorem conjugated_triple {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] (e : X ≃L[ℂ] Y) (A T B : X → X) (y : Y) :
    e (A (e.symm (e (T (e.symm (e (B (e.symm y)))))))) = e (A (T (B (e.symm y)))) := by
  rw [e.symm_apply_apply,e.symm_apply_apply]

local notation "𝓤" => triangularFiberCovariance E hL hR U P hP hA t
local notation "Ψ" => triangularFiberOp E hL hR U P hP hA t

theorem triangularFiberOp_translate (F : E.moduleOperatorAlgebra) (g : G) :
    (𝓤).group.translate g (Ψ (E.operatorComponents F)) = Ψ (triangularConjugate E hL hR U P F g ((t : ℝ) : ℂ)) := by
  apply Prod.ext <;> apply ContinuousLinearMap.ext
  · intro y
    change (eL) (aL g ((eL).symm ((eL) ((E.operatorComponents F).1 ((eL).symm ((eL) (aL g⁻¹ ((eL).symm y)))))))) = _
    have h := conjugated_triple (eL) (aL g) (E.operatorComponents F).1 (aL g⁻¹) y
    refine h.trans ?_
    apply congrArg (eL)
    change triangularOp U.leftAction pL ((t : ℝ) : ℂ) g ((E.operatorComponents F).1
      (triangularOp U.leftAction pL ((t : ℝ) : ℂ) g⁻¹ ((eL).symm y))) =
      (E.operatorComponents (deformedPair E hL hR U P g⁻¹ ((t : ℝ) : ℂ))).1
        ((E.operatorComponents F).1 ((E.operatorComponents (deformedPair E hL hR U P g ((t : ℝ) : ℂ))).1 ((eL).symm y)))
    have hl := pairTriangular_left_component E hL hR U P ((t : ℝ) : ℂ) g
    have hr := pairTriangular_left_component E hL hR U P ((t : ℝ) : ℂ) g⁻¹
    rw [inv_inv] at hr
    change (E.operatorComponents (deformedPair E hL hR U P g⁻¹ ((t : ℝ) : ℂ))).1 = _ at hl
    change (E.operatorComponents (deformedPair E hL hR U P g ((t : ℝ) : ℂ))).1 = _ at hr
    rw [hl,hr]
  · intro x
    change (eR) (aR g ((eR).symm ((eR) ((E.operatorComponents F).2 ((eR).symm ((eR) (aR g⁻¹ ((eR).symm x)))))))) = _
    exact conjugated_triple (eR) (aR g) (E.operatorComponents F).2 (aR g⁻¹) x

theorem triangularFiberOp_module (F : E.Operator) (hF : E.IsModuleOperator F) :
    (𝓜).IsModuleOperator (Ψ F) := renormOperator_module E eL eR _ _ F hF

theorem triangularFiberOp_compose (F J : E.Operator) : Ψ (composeOperator F J) = composeOperator (Ψ F) (Ψ J) :=
  renormOperator_compose E eL eR _ _ F J

theorem triangularFiber_defects (F : E.moduleOperatorAlgebra)
    (hP' : ∀ g, U.translate g (E.operatorComponents P)-E.operatorComponents P ∈ E.compactOperators)
    (hF' : ∀ g, U.translate g (E.operatorComponents F)-E.operatorComponents F ∈ E.compactOperators)
    (hPc : Continuous fun g => U.translate g (E.operatorComponents P)-E.operatorComponents P)
    (hFc : Continuous fun g => U.translate g (E.operatorComponents F)-E.operatorComponents F) :
    (𝓤).HasCompactDefects (Ψ (E.operatorComponents F)) := by
  apply scalarDefects 𝓜 (triangularFiber_left_scalar E hL hR U P hP hA t)
    (triangularFiber_right_scalar E hL hR U P hP hA t) UL UR _
  · intro g
    change (𝓤).group.translate g (Ψ (E.operatorComponents F))-Ψ (E.operatorComponents F) ∈ (𝓜).compactOperators
    rw [triangularFiberOp_translate,← map_sub]
    exact renormOperator_compact E eL eR _ _ _ (triangularConjugate_compact E hL hR U P F hP hP' hF' g ((t : ℝ) : ℂ))
  · have h := (triangularConjugate_continuous E hL hR U P F hPc hFc).comp (continuous_id.prodMk (continuous_const (y := ((t : ℝ) : ℂ))))
    refine ((Ψ).continuous.comp (h.sub (continuous_const (y := E.operatorComponents F)))).congr fun g => ?_
    change Ψ (triangularConjugate E hL hR U P F g ((t : ℝ) : ℂ)-E.operatorComponents F) =
      (𝓤).group.translate g (Ψ (E.operatorComponents F))-Ψ (E.operatorComponents F)
    rw [triangularFiberOp_translate,map_sub]

end Bost.Lafforgue
