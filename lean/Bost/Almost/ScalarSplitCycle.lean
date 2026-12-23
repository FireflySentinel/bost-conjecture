module

public import Bost.Almost.ScalarSplitOperators
public import Bost.Almost.PairProjectionPerturb
public import Bost.Almost.TensorUnit
public import Bost.Lafforgue.Homotopy.Group

@[expose] public section

noncomputable section
open Bost.Analytic Bost.Analytic.BanachPair Bost.LocallyCompact ContinuousLinearMap

namespace Bost.Lafforgue

set_option Elab.async false

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {L : ContinuousLength G}
    (x y : BanachCycle.{0} (IsometricAction.trivial : IsometricAction ℂ G ℂ)
      (IsometricAction.trivial : IsometricAction ℂ G ℂ) L)
    (l : (ℂ × y.E.Left) ≃L[ℂ] x.E.Left) (r : (ℂ × y.E.Right) ≃L[ℂ] x.E.Right)
    (h : ∀ a b, x.E.pairing (l a) (r b) = (1/2 : ℂ)*(a.1*b.1+y.E.pairing a.2 b.2))
    (hxL : ∀ a v, x.E.left a v = a • v) (hxR : ∀ a v, x.E.right a v = a • v)
    (hyL : ∀ a v, y.E.left a v = a • v) (hyR : ∀ a v, y.E.right a v = a • v)
    (hxSL : ∀ (a:ℂ) v, x.cov.left a v = a • v) (hxSR : ∀ (a:ℂ) v, x.cov.right.representation a v = a • v)
    (hySL : ∀ (a:ℂ) v, y.cov.left a v = a • v) (hySR : ∀ (a:ℂ) v, y.cov.right.representation a v = a • v)
    (hLG : ∀ g a, l (a.1,y.cov.group.leftAction.action g a.2) = x.cov.group.leftAction.action g (l a))
    (hRG : ∀ g b, r (b.1,y.cov.group.rightAction.action g b.2) = x.cov.group.rightAction.action g (r b))
    (hLΓ : x.grading.1 (l (2,0)) = -l (2,0)) (hRΓ : x.grading.2 (r (1,0)) = -r (1,0))

local notation "T" => @scalarSplitRetract x.E y.E l r h
local notation "P" => @ScalarPairRetract.projection x.E y.E T
local notation "Γ" => x.grading
local notation "F" => x.op
local notation "U" => scalarBanachUnit L
local notation "S" => BanachCycle.sum (BanachCycle.neg U) y

def scalarScaleTwo (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] : X ≃L[ℂ] X :=
  ContinuousLinearEquiv.equivOfInverse ((2 : ℂ) • ContinuousLinearMap.id ℂ X) ((1/2 : ℂ) • ContinuousLinearMap.id ℂ X)
    (fun z => by change (1/2 : ℂ) • ((2:ℂ) • z) = z; rw [smul_smul,show (1/2:ℂ)*2 = 1 by norm_num,one_smul])
    (fun z => by change (2 : ℂ) • ((1/2 : ℂ) • z) = z; rw [smul_smul,show (2:ℂ)*(1/2) = 1 by norm_num,one_smul])

def scalarSplit_leftEquiv : WithLp 1 (ℂ × y.E.Left) ≃L[ℂ] x.E.Left :=
  (l1Equiv ℂ y.E.Left).trans (l.trans (scalarScaleTwo x.E.Left))

def scalarSplit_cycleIso
    (hΓy : y.grading = (@scalarSplitRetract x.E y.E l r h).compress x.grading)
    (hFy : y.op = (@scalarSplitRetract x.E y.E l r h).compress x.op)
    (hPΓ : composeOperator (E := x.E) (@scalarSplitRetract x.E y.E l r h).projection x.grading =
      composeOperator (E := x.E) x.grading (@scalarSplitRetract x.E y.E l r h).projection)
    (F' : x.E.Operator) (hm : x.E.IsModuleOperator F')
    (ho : composeOperator x.grading F' = -composeOperator F' x.grading)
    (hd : x.cov.HasCompactDefects F')
    (hs : ∀ a, composeOperator (composeOperator F' F' - operatorId x.E) (x.cov.sourceOperator a) ∈ x.E.compactOperators)
    (hF' : F' = composeOperator (E := x.E) (@scalarSplitRetract x.E y.E l r h).projection
      (composeOperator (E := x.E) x.op (@scalarSplitRetract x.E y.E l r h).projection)) :
    (S).Iso (x.withOp F' hm ho hd hs) where
  left := scalarSplit_leftEquiv x y l
  right := r
  left_coeff a v := by
    let w : ℂ × y.E.Left := (v.fst,v.snd)
    change (2:ℂ) • l (a • w.1,y.E.left a w.2) = x.E.left a ((2:ℂ) • l w)
    rw [hyL,hxL]
    change (2:ℂ) • l (a • w) = a • ((2:ℂ) • l w)
    rw [map_smul,smul_comm (2:ℂ) a]
  right_coeff a v := by
    let w : ℂ × y.E.Right := v
    change r (w.1*a,y.E.right a w.2) = x.E.right a (r w)
    rw [mul_comm w.1 a,hyR,hxR]
    exact map_smul r a w
  pairing a b := by
    let u : ℂ × y.E.Left := (a.fst,a.snd)
    let v : ℂ × y.E.Right := b
    change x.E.pairing ((2:ℂ) • l u) (r v) = u.1*v.1+y.E.pairing u.2 v.2
    rw [map_smul,smul_apply,h,smul_eq_mul]
    ring
  left_group g a := by
    change (2:ℂ) • l (a.fst,y.cov.group.leftAction.action g a.snd) = x.cov.group.leftAction.action g ((2:ℂ) • l (a.fst,a.snd))
    rw [map_smul]
    exact congrArg ((2:ℂ) • ·) (hLG g (a.fst,a.snd))
  right_group g b := hRG g b
  left_source a v := by
    let w : ℂ × y.E.Left := (v.fst,v.snd)
    change (2:ℂ) • l (w.1*a,y.cov.left a w.2) = x.cov.left a ((2:ℂ) • l w)
    rw [mul_comm w.1 a,hySL,hxSL]
    change (2:ℂ) • l (a • w) = a • ((2:ℂ) • l w)
    rw [map_smul,smul_comm (2:ℂ) a]
  right_source a v := by
    let w : ℂ × y.E.Right := v
    change r (a*w.1,y.cov.right.representation a w.2) = x.cov.right.representation a (r w)
    rw [hySR,hxSR]
    exact map_smul r a w
  left_grading a := by
    change (2:ℂ) • l (-a.fst,y.grading.1 a.snd) = (Γ).1 ((2:ℂ) • l (a.fst,a.snd))
    rw [hΓy]
    exact (@scalarSplit_grade_left x.E y.E l r h Γ hLΓ hPΓ (a.fst,a.snd)).symm
  right_grading b := by
    change r (-b.1,y.grading.2 b.2) = (Γ).2 (r b)
    rw [hΓy]
    exact (@scalarSplit_grade_right x.E y.E l r h Γ hRΓ hPΓ b).symm
  left_op a := by
    change (2:ℂ) • l (0,y.op.1 a.snd) = F'.1 ((2:ℂ) • l (a.fst,a.snd))
    rw [hFy,hF']
    exact (@scalarSplit_op_left x.E y.E l r h F (a.fst,a.snd)).symm
  right_op b := by
    change r (0,y.op.2 b.2) = F'.2 (r b)
    rw [hFy,hF']
    exact (@scalarSplit_op_right x.E y.E l r h F b).symm

end Bost.Lafforgue
