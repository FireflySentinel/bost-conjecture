module

public import Bost.Amenable.HigsonKasparovStageCenter
public import Bost.Amenable.HigsonKasparovSplit
public import Bost.Amenable.HigsonKasparovProjection

@[expose] public noncomputable section

open scoped ZeroAtInfty InnerProductSpace

namespace Bost.Amenable.HigsonKasparov

variable {m n : ℕ}

theorem norm_sq_realSplit (v : RealVec (m+n)) :
    ‖v‖^2 = ‖(realSplit (m:=m) (n:=n) v).1‖^2 + ‖(realSplit (m:=m) (n:=n) v).2‖^2 := by
  simp only [EuclideanSpace.real_norm_sq_eq]
  calc
    _ = ∑ i : Fin m ⊕ Fin n, (v (finSumFinEquiv i))^2 :=
      (Fintype.sum_equiv finSumFinEquiv (fun i => (v (finSumFinEquiv i))^2) (fun i => (v i)^2) (fun _ => rfl)).symm
    _ = _ := Fintype.sum_sum_type _

def leftCoordinateIncl (m n : ℕ) : RealVec m →ₗᵢ[ℝ] RealVec (m+n) where
  toFun x := realJoin (x,0)
  map_add' x y := by
    ext k
    obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective k
    rcases i with i | j <;> simp [realJoin]
  map_smul' c x := by
    ext k
    obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective k
    rcases i with i | j <;> simp [realJoin]
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change ‖realJoin (n:=n) (x,0)‖^2 = ‖x‖^2
    rw [norm_sq_realSplit (m:=m) (n:=n),realSplit_realJoin]
    simp

def leftCoordinateRetract (m n : ℕ) : RealVec (m+n) →L[ℝ] RealVec m :=
  LinearMap.toContinuousLinearMap
    {toFun := fun x => (realSplit (m:=m) (n:=n) x).1
     map_add' _ _ := rfl
     map_smul' _ _ := rfl}

theorem leftCoordinateRetract_apply (x : RealVec (m+n)) :
    leftCoordinateRetract m n x = (realSplit x).1 := rfl

theorem leftCoordinateRetract_inclusion (x : RealVec m) :
    leftCoordinateRetract m n (leftCoordinateIncl m n x) = x :=
  congrArg Prod.fst (realSplit_realJoin (n:=n) (x,0))

theorem norm_leftCoordinateRetract (m n : ℕ) : ‖leftCoordinateRetract m n‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [one_mul,leftCoordinateRetract_apply]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  exact (le_add_of_nonneg_right (sq_nonneg ‖(realSplit (m:=m) (n:=n) x).2‖)).trans_eq
    (norm_sq_realSplit x).symm

theorem surjective_centerProjection_leftCoordinateIncl (m n : ℕ) :
    Function.Surjective (centerProjection (leftCoordinateIncl m n)) :=
  surjective_centerProjection (leftCoordinateIncl m n) (leftCoordinateRetract m n)
    leftCoordinateRetract_inclusion (norm_leftCoordinateRetract m n)

theorem inner_leftCoordinateIncl (x : RealVec (m+n)) (y : RealVec m) :
    ⟪x,leftCoordinateIncl m n y⟫_ℝ = ⟪(realSplit x).1,y⟫_ℝ := by
  rw [PiLp.inner_apply,PiLp.inner_apply]
  let G := fun i : Fin (m+n) => inner ℝ (x i) (leftCoordinateIncl m n y i)
  change ∑ i, G i = _
  rw [← Fintype.sum_equiv finSumFinEquiv (fun i => G (finSumFinEquiv i)) G (fun _ => rfl),Fintype.sum_sum_type]
  simp [G,leftCoordinateIncl,realJoin,realSplit]

theorem pullVector_leftCoordinateIncl (v : RealVec (m+n)) :
    pullVector (leftCoordinateIncl m n) (weakVector (RealVec (m+n)) v) =
      weakVector (RealVec m) (realSplit v).1 := by
  apply WeakDual.toStrongDual.injective
  ext x
  exact inner_leftCoordinateIncl v x

theorem centerProjection_splitStageCoordinates (x : StageSpace (m+n)) :
    centerProjection (leftCoordinateIncl m n) (stageCenterPoint x) =
      stageCenterPoint (splitPositive (splitStageCoordinates m n x)) := by
  apply Subtype.ext
  apply Prod.ext
  · exact Prod.ext (pullVector_leftCoordinateIncl x.2.1) (pullVector_leftCoordinateIncl x.2.2)
  · change (bottRadius x)^2 = (bottRadius (splitPositive (splitStageCoordinates m n x)))^2
    rw [bottRadius_sq,bottRadius_sq]
    change x.1^2+‖x.2.1‖^2+‖x.2.2‖^2 =
      (bottRadius (x.1,(realSplit x.2.1).2,(realSplit x.2.2).2))^2 +
      ‖(realSplit x.2.1).1‖^2+‖(realSplit x.2.2).1‖^2
    rw [bottRadius_sq,norm_sq_realSplit (m:=m) (n:=n) x.2.1,norm_sq_realSplit (m:=m) (n:=n) x.2.2]
    ring

theorem stageTransition_center (f : C₀(Center (RealVec m),ℂ)) :
    stageTransition m n (stageCenterFunction f) =
      stageCenterFunction (pullCenterFunction (leftCoordinateIncl m n) f) := by
  apply ZeroAtInftyContinuousMap.ext
  intro x
  change splitStageFunction (transitionFunction (n:=n) (stageCenterFunction f)) x = _
  rw [splitStageFunction_apply,transition_stageCenterFunction,stageCenterFunction_apply,
    pullCenterFunction_apply,centerProjection_splitStageCoordinates]
  exact (splitSpinHom m n).commutes _

end Bost.Amenable.HigsonKasparov
