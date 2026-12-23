module

public import Bost.Amenable.HigsonKasparovTripleOperators
public import Bost.Amenable.HigsonKasparovBlockRecognize

@[expose] public noncomputable section

namespace Bost.Amenable.HigsonKasparov

variable {m n k : ℕ}

def realCast {a b : ℕ} (h : a = b) : RealVec a ≃ₗᵢ[ℝ] RealVec b := by
  subst b
  exact LinearIsometryEquiv.refl ℝ _

theorem realCast_apply {a b : ℕ} (h : a = b) (x : RealVec a) (i : Fin b) :
    realCast h x i = x ((finCongr h).symm i) := by
  subst b
  rfl

def stageSpaceCast {a b : ℕ} (h : a = b) : StageSpace a ≃ StageSpace b :=
  Equiv.prodCongr (Equiv.refl ℝ) (Equiv.prodCongr (realCast h).toEquiv (realCast h).toEquiv)

theorem stageCast_eval {a b : ℕ} (h : a = b) (f : Stage a) (x : StageSpace a) :
    stageCast h f (stageSpaceCast h x) = spinCast h (f x) := by
  subst b
  rfl

theorem stageOfAffineIso_coordinateCast {a b : ℕ} (h : a = b) :
    stageOfAffineIso (coordinateCast h) = stageCast h := by
  subst b
  exact stageOfAffineIso_refl a

theorem realSplit_assoc (x : RealVec ((m+n)+k)) :
    realSplit (m:=m) (n:=n+k) (realCast (Nat.add_assoc m n k) x) =
      ((realSplit (m:=m) (n:=n) (realSplit (m:=m+n) (n:=k) x).1).1,
        realJoin ((realSplit (m:=m) (n:=n) (realSplit (m:=m+n) (n:=k) x).1).2,
          (realSplit (m:=m+n) (n:=k) x).2)) := by
  apply Prod.ext
  · ext i
    change realCast (Nat.add_assoc m n k) x (i.castAdd (n+k)) = x ((i.castAdd n).castAdd k)
    rw [realCast_apply]
    rfl
  · ext i
    obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective i
    rcases j with j | j
    · rw [finSumFinEquiv_apply_left]
      change realCast (Nat.add_assoc m n k) x ((j.castAdd k).natAdd m) =
        Sum.elim (fun i : Fin n => x ((i.natAdd m).castAdd k)) (fun i : Fin k => x (i.natAdd (m+n)))
          (finSumFinEquiv.symm (j.castAdd k))
      rw [realCast_apply,finSumFinEquiv_symm_apply_castAdd]
      rfl
    · rw [finSumFinEquiv_apply_right]
      change realCast (Nat.add_assoc m n k) x ((j.natAdd n).natAdd m) =
        Sum.elim (fun i : Fin n => x ((i.natAdd m).castAdd k)) (fun i : Fin k => x (i.natAdd (m+n)))
          (finSumFinEquiv.symm (j.natAdd n))
      rw [realCast_apply,finSumFinEquiv_symm_apply_natAdd]
      apply congrArg x
      apply Fin.ext
      change m+(n+j.val) = m+n+j.val
      omega

theorem realCast_assoc_leftCoordinateIncl (x : RealVec m) :
    realCast (Nat.add_assoc m n k) (leftCoordinateIncl (m+n) k (leftCoordinateIncl m n x)) =
      leftCoordinateIncl m (n+k) x := by
  apply (realSplitLinearEquiv m (n+k)).injective
  change realSplit (realCast (Nat.add_assoc m n k) (leftCoordinateIncl (m+n) k (leftCoordinateIncl m n x))) =
    realSplit (leftCoordinateIncl m (n+k) x)
  rw [realSplit_assoc,leftCoordinateIncl_split,leftCoordinateIncl_split,leftCoordinateIncl_split]
  have hz : realJoin (m:=n) (n:=k) (0,0) = 0 := by
    ext i
    obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective i
    rcases j <;> simp [realJoin]
  rw [hz]

end Bost.Amenable.HigsonKasparov
