module

public import Bost.Almost.InterpolationSide

@[expose] public section

noncomputable section
open Set Filter Topology ContinuousLinearMap Bost.Analytic Bost.Analytic.BanachPair
open scoped unitInterval

namespace Bost.Lafforgue

variable {X Y G : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
    [Group G] [TopologicalSpace G] {L : ContinuousLength G}
    (DL : InterpolationSide (E := X) L) (DR : InterpolationSide (E := Y) L)

structure InterpolationPair where
  pair : I → X →L[ℂ] Y →L[ℂ] ℂ
  pair_bound : ∀ t x y, ‖pair t x y‖ ≤ ‖x‖*‖y‖
  corePair : X → Y → ℂ
  core_pair : ∀ t x y, pair t (DL.emb t x) (DR.emb t y)=corePair x y
  pair_action : ∀ t g x y, pair t (DL.action t g x) (DR.action t g y)=pair t x y

namespace InterpolationPair

variable {DL DR} (P : InterpolationPair DL DR)

abbrev fieldPair : FieldPair I where
  L := DL.field
  R := DR.field
  pair t := (P.pair t).bilinearComp (DL.iso t).symm.toContinuousLinearMap (DR.iso t).symm.toContinuousLinearMap
  pair_le t x y := (P.pair_bound t _ _).trans
    (mul_le_mul (DL.iso_symm_norm t x) (DR.iso_symm_norm t y) (norm_nonneg _) (norm_nonneg _))
  corePair := P.corePair
  pair_emb t x y := by
    change P.pair t ((DL.iso t).symm (DL.iso t (DL.emb t x))) ((DR.iso t).symm (DR.iso t (DR.emb t y))) = P.corePair x y
    rw [(DL.iso t).symm_apply_apply,(DR.iso t).symm_apply_apply,P.core_pair]

def covariance : P.fieldPair.ActionData L where
  left := DL.covariance
  right := DR.covariance
  pairing t g x y := by
    change P.pair t ((DL.iso t).symm (DL.iso t (DL.action t g ((DL.iso t).symm x))))
      ((DR.iso t).symm (DR.iso t (DR.action t g ((DR.iso t).symm y)))) =
        P.pair t ((DL.iso t).symm x) ((DR.iso t).symm y)
    rw [(DL.iso t).symm_apply_apply,(DR.iso t).symm_apply_apply,P.pair_action]

def operatorAt (t : I) (S : X →L[ℂ] X) (T : Y →L[ℂ] Y) : (P.fieldPair.fiberPair t).Operator :=
  (DL.operatorAt t S,DR.operatorAt t T)

theorem operatorAt_module (t : I) (S : X →L[ℂ] X) (T : Y →L[ℂ] Y)
    (h : ∀ x y, P.pair t (S x) y=P.pair t x (T y)) : (P.fieldPair.fiberPair t).IsModuleOperator (P.operatorAt t S T) := by
  constructor
  · intro a x
    change DL.operatorAt t S (a • x)=a • DL.operatorAt t S x
    exact map_smul (DL.operatorAt t S) a x
  · intro a y
    change DR.operatorAt t T (a • y)=a • DR.operatorAt t T y
    exact map_smul (DR.operatorAt t T) a y
  · intro x y
    change P.pair t ((DL.iso t).symm (DL.iso t (S ((DL.iso t).symm x)))) ((DR.iso t).symm y) =
      P.pair t ((DL.iso t).symm x) ((DR.iso t).symm (DR.iso t (T ((DR.iso t).symm y))))
    rw [(DL.iso t).symm_apply_apply,(DR.iso t).symm_apply_apply,h]

variable (S : I → X →L[ℂ] X) (T : I → Y →L[ℂ] Y)
  (hS : ∀ x, Continuous fun z => S z x) (hT : ∀ y, Continuous fun z => T z y)
  {M N : ℝ} (hM : 0 ≤ M) (hN : 0 ≤ N) (hMS : ∀ t, ‖S t‖ ≤ M) (hNT : ∀ t, ‖T t‖ ≤ N)

def sectionOperator : P.fieldPair.toBanachPair.Operator :=
  (DL.sectionOperator S hS hM hMS,DR.sectionOperator T hT hN hNT)

theorem sectionOperator_evaluates : P.fieldPair.Evaluates (P.sectionOperator S T hS hT hM hN hMS hNT)
    (fun t => P.operatorAt t (S t) (T t)) := by
  constructor <;> intros <;> rfl

end InterpolationPair
end Bost.Lafforgue
