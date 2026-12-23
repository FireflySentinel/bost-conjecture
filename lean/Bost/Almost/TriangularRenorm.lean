module

public import Bost.Almost.PairTriangular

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

local notation "pL" => pairTriangularLeftProjection E P
local notation "pR" => pairTriangularRightProjection E P
local notation "cL" => (1+‖pL‖*‖1-pL‖)
local notation "cR" => (1+‖pR‖*‖1-pR‖)
local notation "hLp" => pairTriangularLeftProjection_sq E P hP
local notation "hRp" => pairTriangularRightProjection_sq E P hP
local notation "hLi" => pairTriangularLeftInvariant E hL hR U P hA
local notation "hRi" => pairTriangularRightInvariant E hL hR U P hA
local notation "aL" => triangularPathHom U.leftAction pL hLp hLi
local notation "aR" => triangularPathHom U.rightAction pR hRp hRi
local notation "hLg" => triangularPath_growth U.leftAction pL hLp hLi
local notation "hRg" => triangularPath_growth U.rightAction pR hRp hRi

theorem cL_nonneg : 0 ≤ cL := by positivity
theorem cR_nonneg : 0 ≤ cR := by positivity

abbrev triangularRenormLeft := OrbitNormSpace L aL (cL_nonneg E P) hLg
abbrev triangularRenormRight := OrbitNormSpace L aR (cR_nonneg E P) hRg

def triangularRenormLeftEquiv : C(I,E.Left) ≃L[ℂ] triangularRenormLeft E hL hR U P hP hA :=
  orbitNormEquiv L aL (cL_nonneg E P) hLg

def triangularRenormRightEquiv : C(I,E.Right) ≃L[ℂ] triangularRenormRight E hL hR U P hP hA :=
  orbitNormEquiv L aR (cR_nonneg E P) hRg

local notation "eL" => triangularRenormLeftEquiv E hL hR U P hP hA
local notation "eR" => triangularRenormRightEquiv E hL hR U P hP hA

theorem triangularRenormLeft_lower (x : triangularRenormLeft E hL hR U P hP hA) : ‖(eL).symm x‖ ≤ ‖x‖ :=
  (orbitNormEquiv_lower L aL (cL_nonneg E P) hLg ((eL).symm x)).trans_eq
    (congrArg norm ((eL).apply_symm_apply x))

theorem triangularRenormRight_lower (x : triangularRenormRight E hL hR U P hP hA) : ‖(eR).symm x‖ ≤ ‖x‖ :=
  (orbitNormEquiv_lower L aR (cR_nonneg E P) hRg ((eR).symm x)).trans_eq
    (congrArg norm ((eR).apply_symm_apply x))

abbrev triangularRenormPair : BanachPair ℂ C(I,ℂ) :=
  renormPair E.pathPair eL eR (triangularRenormLeft_lower E hL hR U P hP hA) (triangularRenormRight_lower E hL hR U P hP hA)

abbrev triangularRenormLeftAction : WeightedAction (𝕜 := ℂ) L (triangularRenormLeft E hL hR U P hP hA) :=
  orbitNormAction L aL (cL_nonneg E P) hLg (triangularPath_continuous U.leftAction pL hLp hLi)

abbrev triangularRenormRightAction : WeightedAction (𝕜 := ℂ) L (triangularRenormRight E hL hR U P hP hA) :=
  orbitNormAction L aR (cR_nonneg E P) hRg (triangularPath_continuous U.rightAction pR hRp hRi)

local notation "M" => triangularRenormPair E hL hR U P hP hA
local notation "UL" => triangularRenormLeftAction E hL hR U P hP hA
local notation "UR" => triangularRenormRightAction E hL hR U P hP hA

theorem equiv_conjugated_comm {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] (e : X ≃L[ℂ] Y) (A B : X → X)
    (h : ∀ x, A (B x) = B (A x)) (y : Y) :
    e (A (e.symm (e (B (e.symm y))))) = e (B (e.symm (e (A (e.symm y))))) := by
  rw [e.symm_apply_apply,e.symm_apply_apply,h]

theorem triangularPath_scalar_comm {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (A : WeightedAction (𝕜 := ℂ) L X) (P : X →L[ℂ] X) (hp : P*P = P)
    (ha : ∀ g, (1-P)*(A.action g).toContinuousLinearMap*P = 0)
    (a : C(I,ℂ)) (g : G) (x : C(I,X)) :
    triangularPathHom A P hp ha g (scalarPath a x) = scalarPath a (triangularPathHom A P hp ha g x) := by
  apply ContinuousMap.ext
  intro t
  change triangularOp A P ((t : ℝ) : ℂ) g (a t • x t) = a t • triangularOp A P ((t : ℝ) : ℂ) g (x t)
  exact map_smul _ _ _

theorem triangularPath_left_compatible (a : C(I,ℂ)) (g : G) (x : C(I,E.Left)) :
    aL g (E.pathPair.left a x) = E.pathPair.left a (aL g x) := by
  have eq (v : C(I,E.Left)) : E.pathPair.left a v = scalarPath a v := ContinuousMap.ext fun t => hL (a t) (v t)
  rw [eq,eq]
  exact triangularPath_scalar_comm U.leftAction pL hLp hLi a g x

theorem triangularPath_right_compatible (a : C(I,ℂ)) (g : G) (x : C(I,E.Right)) :
    aR g (E.pathPair.right a x) = E.pathPair.right a (aR g x) := by
  have eq (v : C(I,E.Right)) : E.pathPair.right a v = scalarPath a v := ContinuousMap.ext fun t => hR (a t) (v t)
  rw [eq,eq]
  exact triangularPath_scalar_comm U.rightAction pR hRp hRi a g x

theorem equiv_conjugated_pair {X Y X' Y' : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedAddCommGroup X'] [NormedSpace ℂ X']
    [NormedAddCommGroup Y'] [NormedSpace ℂ Y'] {B : Type*}
    (l : X ≃L[ℂ] X') (r : Y ≃L[ℂ] Y') (A : X → X) (D : Y → Y) (P : X → Y → B)
    (h : ∀ x y, P (A x) (D y) = P x y) (x : X') (y : Y') :
    P (l.symm (l (A (l.symm x)))) (r.symm (r (D (r.symm y)))) = P (l.symm x) (r.symm y) := by
  rw [l.symm_apply_apply,r.symm_apply_apply,h]

def triangularRenormGroup : WeightedBanachPairAction L M (sectionAction (J := I) (IsometricAction.trivial : IsometricAction ℂ G ℂ)).toMonoidHom where
  leftAction := UL
  rightAction := UR
  left_compatible g a x := equiv_conjugated_comm (eL) (aL g) (E.pathPair.left a)
    (triangularPath_left_compatible E hL hR U P hP hA a g) x
  right_compatible g a x := equiv_conjugated_comm (eR) (aR g) (E.pathPair.right a)
    (triangularPath_right_compatible E hL hR U P hP hA a g) x
  pairing_compatible g y x := equiv_conjugated_pair (eL) (eR) (aL g) (aR g)
    (fun y x => E.pathPair.pairing y x)
    (fun y x => ContinuousMap.ext fun t =>
      pairTriangular_invariant E hL hR U P hP hA ((t : ℝ) : ℂ) g (y t) (x t)) y x

end Bost.Lafforgue
