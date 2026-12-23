module

public import Bost.Almost.PairRetract

@[expose] public section

noncomputable section
open Bost.Analytic Bost.Analytic.BanachPair ContinuousLinearMap

namespace Bost.Lafforgue

variable {E M : BanachPair ℂ ℂ}
  (l : (ℂ × M.Left) ≃L[ℂ] E.Left) (r : (ℂ × M.Right) ≃L[ℂ] E.Right)
  (h : ∀ y x, E.pairing (l y) (r x) = (1/2 : ℂ)*(y.1*x.1+M.pairing y.2 x.2))

def scalarSplitRetract : ScalarPairRetract E M where
  leftIn := (2 : ℂ) • (l.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℂ ℂ M.Left))
  leftOut := (1/2 : ℂ) • ((ContinuousLinearMap.snd ℂ ℂ M.Left).comp l.symm.toContinuousLinearMap)
  rightIn := r.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℂ ℂ M.Right)
  rightOut := (ContinuousLinearMap.snd ℂ ℂ M.Right).comp r.symm.toContinuousLinearMap
  left_split y := by
    change (1/2 : ℂ) • (l.symm ((2 : ℂ) • l (0,y))).2 = y
    rw [map_smul,l.symm_apply_apply]
    change (1/2 : ℂ) • ((2 : ℂ) • y) = y
    rw [smul_smul,show (1/2 : ℂ)*2 = 1 by norm_num,one_smul]
  right_split x := by change (r.symm (r (0,x))).2 = x; rw [r.symm_apply_apply]
  left_pair y x := by
    obtain ⟨z,rfl⟩ := l.surjective y
    change M.pairing ((1/2 : ℂ) • (l.symm (l z)).2) x = E.pairing (l z) (r (0,x))
    rw [l.symm_apply_apply,h,map_smul,smul_apply,mul_zero,zero_add,smul_eq_mul]
  right_pair y x := by
    obtain ⟨z,rfl⟩ := r.surjective x
    change M.pairing y (r.symm (r z)).2 = E.pairing ((2 : ℂ) • l (0,y)) (r z)
    rw [r.symm_apply_apply,map_smul,smul_apply,h,zero_mul,zero_add,smul_eq_mul]
    ring

local notation "T" => scalarSplitRetract l r h

theorem scalarSplit_projection_left (y : ℂ × M.Left) : (T).projection.1 (l y) = l (0,y.2) := by
  change (2 : ℂ) • l (0,(1/2 : ℂ) • (l.symm (l y)).2) = _
  rw [l.symm_apply_apply,← map_smul]
  congr 1
  exact Prod.ext (smul_zero _) (by change (2:ℂ) • ((1/2:ℂ) • y.2) = y.2; rw [smul_smul,show (2 : ℂ)*(1/2) = 1 by norm_num,one_smul])

theorem scalarSplit_projection_right (x : ℂ × M.Right) : (T).projection.2 (r x) = r (0,x.2) := by
  change r (0,(r.symm (r x)).2) = _
  rw [r.symm_apply_apply]

variable (hL : ∀ a y, E.left a y = a • y) (hR : ∀ a y, E.right a y = a • y)

include hL hR in
theorem scalarSplit_complement : operatorId E-(T).projection = E.rankOne (r (1,0)) (l (2,0)) := by
  apply Prod.ext <;> apply ContinuousLinearMap.ext
  · intro y
    obtain ⟨z,rfl⟩ := l.surjective y
    change l z-(T).projection.1 (l z) = E.left (E.pairing (l z) (r (1,0))) (l (2,0))
    rw [hL,scalarSplit_projection_left,h,map_zero,mul_one,add_zero,← map_sub,← map_smul]
    congr 1
    apply Prod.ext
    · change z.1-0 = ((1/2 : ℂ)*z.1)*2; ring
    · simp
  · intro x
    obtain ⟨z,rfl⟩ := r.surjective x
    change r z-(T).projection.2 (r z) = E.right (E.pairing (l (2,0)) (r z)) (r (1,0))
    rw [hR,scalarSplit_projection_right,h,map_zero,zero_apply,add_zero,← map_sub,← map_smul]
    congr 1
    apply Prod.ext
    · change z.1-0 = ((1/2 : ℂ)*(2*z.1))*1; ring
    · simp


theorem scalarSplit_leftIn_intertwine (A : E.Left →L[ℂ] E.Left) (B : M.Left →L[ℂ] M.Left)
    (hA : ∀ y : ℂ × M.Left, l (y.1,B y.2) = A (l y)) (y : M.Left) :
    (T).leftIn (B y) = A ((T).leftIn y) := by
  change (2 : ℂ) • l (0,B y) = A ((2 : ℂ) • l (0,y))
  rw [map_smul,hA (0,y)]

theorem scalarSplit_rightIn_intertwine (A : E.Right →L[ℂ] E.Right) (B : M.Right →L[ℂ] M.Right)
    (hA : ∀ x : ℂ × M.Right, r (x.1,B x.2) = A (r x)) (x : M.Right) :
    (T).rightIn (B x) = A ((T).rightIn x) := hA (0,x)

theorem scalarSplit_leftOut_intertwine (A : E.Left →L[ℂ] E.Left) (B : M.Left →L[ℂ] M.Left)
    (hA : ∀ y : ℂ × M.Left, l (y.1,B y.2) = A (l y)) (y : E.Left) :
    (T).leftOut (A y) = B ((T).leftOut y) := by
  obtain ⟨z,rfl⟩ := l.surjective y
  change (1/2 : ℂ) • (l.symm (A (l z))).2 = B ((1/2 : ℂ) • (l.symm (l z)).2)
  rw [← hA z,l.symm_apply_apply,l.symm_apply_apply,map_smul]

theorem scalarSplit_rightOut_intertwine (A : E.Right →L[ℂ] E.Right) (B : M.Right →L[ℂ] M.Right)
    (hA : ∀ x : ℂ × M.Right, r (x.1,B x.2) = A (r x)) (x : E.Right) :
    (T).rightOut (A x) = B ((T).rightOut x) := by
  obtain ⟨z,rfl⟩ := r.surjective x
  change (r.symm (A (r z))).2 = B (r.symm (r z)).2
  rw [← hA z,r.symm_apply_apply,r.symm_apply_apply]


include hL hR in
theorem scalarSplit_projection_commute (Γ : E.Operator) (hΓ : E.IsModuleOperator Γ)
    (hleft : Γ.1 (l (2,0)) = -l (2,0)) (hright : Γ.2 (r (1,0)) = -r (1,0)) :
    composeOperator (T).projection Γ = composeOperator Γ (T).projection := by
  have hneg : E.rankOne (r (1,0)) (-l (2,0)) = E.rankOne (-r (1,0)) (l (2,0)) := by
    apply Prod.ext <;> apply ContinuousLinearMap.ext <;> intro x
    · rw [E.rankOne_left,E.rankOne_left,hL,hL,map_neg,smul_neg,neg_smul]
    · rw [E.rankOne_right,E.rankOne_right,hR,hR,map_neg,_root_.neg_apply,smul_neg,neg_smul]
  have h : composeOperator (operatorId E-(T).projection) Γ = composeOperator Γ (operatorId E-(T).projection) := by
    rw [scalarSplit_complement l r h hL hR,compose_rankOne_left hΓ,compose_rankOne_right hΓ,hleft,hright,hneg]
  rw [compose_sub_left,compose_sub_right,compose_id_left,compose_id_right] at h
  exact sub_right_inj.mp h

end Bost.Lafforgue
