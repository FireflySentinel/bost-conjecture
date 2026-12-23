module

public import Bost.Amenable.HigsonKasparovBlockCoordinates
public import Bost.Amenable.HigsonKasparovAffineFunctor

@[expose] public noncomputable section

open scoped InnerProductSpace

namespace Bost.Amenable.HigsonKasparov

variable {m n : ℕ}

theorem realSplit_add (x y : RealVec (m+n)) : realSplit (m:=m) (n:=n) (x+y) = realSplit x + realSplit y :=
  (realSplitLinearEquiv m n).map_add x y

theorem realSplit_smul (c : ℝ) (x : RealVec (m+n)) : realSplit (m:=m) (n:=n) (c • x) = c • realSplit x :=
  (realSplitLinearEquiv m n).map_smul c x

def rightCoordinateIncl (m n : ℕ) : RealVec n →ₗᵢ[ℝ] RealVec (m+n) where
  toFun x := realJoin (m:=m) (n:=n) (0,x)
  map_add' x y := by
    apply (realSplitLinearEquiv m n).injective
    change realSplit (realJoin (0,x+y)) = realSplit (realJoin (0,x)+realJoin (0,y))
    rw [realSplit_add (m:=m) (n:=n)]
    simp [realSplit_realJoin]
  map_smul' c x := by
    apply (realSplitLinearEquiv m n).injective
    change realSplit (realJoin (0,c • x)) = realSplit (c • realJoin (0,x))
    rw [realSplit_smul (m:=m) (n:=n)]
    simp [realSplit_realJoin]
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change ‖realJoin (m:=m) (0,x)‖^2 = ‖x‖^2
    rw [norm_sq_realSplit (m:=m) (n:=n),realSplit_realJoin]
    simp

theorem rightCoordinateIncl_split (x : RealVec n) : realSplit (rightCoordinateIncl m n x) = (0,x) :=
  realSplit_realJoin _

theorem leftCoordinateIncl_split (x : RealVec m) : realSplit (leftCoordinateIncl m n x) = (x,0) :=
  realSplit_realJoin _

theorem coordinates_sum (x : RealVec (m+n)) :
    leftCoordinateIncl m n (realSplit x).1 + rightCoordinateIncl m n (realSplit x).2 = x := by
  apply (realSplitLinearEquiv m n).injective
  change realSplit (leftCoordinateIncl m n (realSplit x).1 + rightCoordinateIncl m n (realSplit x).2) = _
  rw [realSplit_add,leftCoordinateIncl_split,rightCoordinateIncl_split]
  simp
  rfl

theorem inner_left_right (x : RealVec m) (y : RealVec n) :
    ⟪rightCoordinateIncl m n y,leftCoordinateIncl m n x⟫_ℝ = 0 := by
  rw [inner_leftCoordinateIncl,rightCoordinateIncl_split,inner_zero_left]

theorem realSplit_left_zero_iff (x : RealVec (m+n)) :
    (realSplit (m:=m) (n:=n) x).1 = 0 ↔ ∀ y : RealVec m, ⟪x,leftCoordinateIncl m n y⟫_ℝ = 0 := by
  simp only [inner_leftCoordinateIncl]
  exact ⟨fun h y => by rw [h,inner_zero_left],fun h => inner_self_eq_zero.mp (h _)⟩

theorem preserves_right_of_left (e : RealVec (m+n) ≃ₗᵢ[ℝ] RealVec (m+n)) (u : RealVec m ≃ₗᵢ[ℝ] RealVec m)
    (he : ∀ x, e (leftCoordinateIncl m n x) = leftCoordinateIncl m n (u x)) (y : RealVec n) :
    (realSplit (m:=m) (n:=n) (e (rightCoordinateIncl m n y))).1 = 0 := by
  rw [realSplit_left_zero_iff]
  intro x
  obtain ⟨x,rfl⟩ := u.surjective x
  rw [← he,e.inner_map_map,inner_left_right]

def rightCoordinateAction (e : RealVec (m+n) ≃ₗᵢ[ℝ] RealVec (m+n)) (u : RealVec m ≃ₗᵢ[ℝ] RealVec m)
    (he : ∀ x, e (leftCoordinateIncl m n x) = leftCoordinateIncl m n (u x)) : RealVec n →ₗᵢ[ℝ] RealVec n where
  toFun x := (realSplit (m:=m) (n:=n) (e (rightCoordinateIncl m n x))).2
  map_add' x y := by rw [map_add,map_add,realSplit_add]; rfl
  map_smul' r x := by rw [map_smul,map_smul,realSplit_smul]; rfl
  norm_map' x := by
    have h := norm_sq_realSplit (m:=m) (n:=n) (e (rightCoordinateIncl m n x))
    rw [preserves_right_of_left e u he,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),zero_add,
      e.norm_map,(rightCoordinateIncl m n).norm_map] at h
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h.symm

theorem rightCoordinateAction_surjective (e : RealVec (m+n) ≃ₗᵢ[ℝ] RealVec (m+n))
    (u : RealVec m ≃ₗᵢ[ℝ] RealVec m)
    (he : ∀ x, e (leftCoordinateIncl m n x) = leftCoordinateIncl m n (u x)) :
    Function.Surjective (rightCoordinateAction e u he) :=
  ((rightCoordinateAction e u he).toLinearMap.injective_iff_surjective).mp
    (rightCoordinateAction e u he).injective

def rightCoordinateEquiv (e : RealVec (m+n) ≃ₗᵢ[ℝ] RealVec (m+n))
    (u : RealVec m ≃ₗᵢ[ℝ] RealVec m)
    (he : ∀ x, e (leftCoordinateIncl m n x) = leftCoordinateIncl m n (u x)) : RealVec n ≃ₗᵢ[ℝ] RealVec n :=
  LinearIsometryEquiv.ofSurjective (rightCoordinateAction e u he) (rightCoordinateAction_surjective e u he)

theorem realBlock_recognize (e : RealVec (m+n) ≃ₗᵢ[ℝ] RealVec (m+n))
    (u : RealVec m ≃ₗᵢ[ℝ] RealVec m)
    (he : ∀ x, e (leftCoordinateIncl m n x) = leftCoordinateIncl m n (u x)) :
    e = realBlock u (rightCoordinateEquiv e u he) := by
  apply LinearIsometryEquiv.ext
  intro x
  apply (realSplitLinearEquiv m n).injective
  change realSplit (e x) = realSplit (realBlock u (rightCoordinateEquiv e u he) x)
  rw [realSplit_realBlock]
  conv_lhs => rw [← coordinates_sum (m:=m) (n:=n) x]
  rw [map_add,he,realSplit_add,leftCoordinateIncl_split]
  have hr : realSplit (e (rightCoordinateIncl m n (realSplit x).2)) =
      (0,rightCoordinateEquiv e u he (realSplit x).2) :=
    Prod.ext (preserves_right_of_left e u he _) rfl
  rw [hr]
  simp

theorem affineBlock_recognize (e : RealVec (m+n) ≃ᵃⁱ[ℝ] RealVec (m+n))
    (p : RealVec m ≃ᵃⁱ[ℝ] RealVec m)
    (he : ∀ x, e (leftCoordinateIncl m n x) = leftCoordinateIncl m n (p x)) :
    ∃ v : RealVec n ≃ₗᵢ[ℝ] RealVec n, e.linearIsometryEquiv = realBlock p.linearIsometryEquiv v ∧
      e 0 = leftCoordinateIncl m n (p 0) := by
  have hb : e 0 = leftCoordinateIncl m n (p 0) := by
    simpa only [map_zero] using he 0
  have hl (x : RealVec m) : e.linearIsometryEquiv (leftCoordinateIncl m n x) =
      leftCoordinateIncl m n (p.linearIsometryEquiv x) := by
    have h := he x
    rw [realAffineIso_apply e,realAffineIso_apply p,map_add,hb] at h
    exact add_right_cancel h
  exact ⟨rightCoordinateEquiv e.linearIsometryEquiv p.linearIsometryEquiv hl,
    realBlock_recognize e.linearIsometryEquiv p.linearIsometryEquiv hl,hb⟩

end Bost.Amenable.HigsonKasparov
