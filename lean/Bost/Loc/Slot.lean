module

public import Bost.MatTrans
public import Bost.Loc.Lift

@[expose] public section

open scoped Matrix.Norms.Operator unitInterval
noncomputable section
namespace Bost.Loc

variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜] {G : Type*} [Group G] {ι : Type}
    [Fintype ι] [DecidableEq ι] {m n : ℕ} {C B δ e : ℝ}
    {X : Type*} [TopologicalSpace X] [MulAction G X]
    {V W : Type*} [TopologicalSpace V] [TopologicalSpace W]

variable {S : Type} [Fintype S] [DecidableEq S] (pt : S) (ref : S → Prop)

def splitSlot : ι ⊕ ({s : S // s ≠ pt} × ι) ≃ S × ι where
  toFun := Sum.elim (fun i => (pt,i)) (fun i => (i.1.1,i.2))
  invFun x := if h : x.1 = pt then Sum.inl x.2 else Sum.inr (⟨x.1,h⟩,x.2)
  left_inv := by
    rintro (i|⟨⟨j,hj⟩,i⟩) <;> simp_all
  right_inv := by
    rintro ⟨j,i⟩
    by_cases h : j = pt <;> simp [h]

open Classical in
def restMat : Mat 𝕜 G ({s : S // s ≠ pt} × ι) :=
  Matrix.diagonal (fun i => if ref i.1.1 then 1 else 0)

omit [BottData 𝕜] in
theorem rest_idem : (restMat (ι := ι) (G := G) (𝕜 := 𝕜) pt ref) * restMat pt ref =
    restMat pt ref := by
  classical
  rw [restMat, Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  split <;> simp

omit [BottData 𝕜] [Fintype ι] [TopologicalSpace X] [Fintype S] in
theorem rest_ctrl (u : ι → X) : Ctrl (fun i => u i.2) (restMat (𝕜 := 𝕜) (G := G) pt ref) := by
  classical
  intro i j g h
  by_cases he : i = j
  · subst j
    rw [restMat, Matrix.diagonal_apply_eq] at h
    split at h
    · rw [Ell1.one_apply] at h
      by_cases hg : g = 1
      · rw [hg, one_smul]
      · exact (h (ite_eq_right hg)).elim
    · exact (h rfl).elim
  · rw [restMat, Matrix.diagonal_apply_ne _ he] at h
    exact (h rfl).elim

def restFam (c : Fam 𝕜 G X V ι) : Fam 𝕜 G X V ({s : S // s ≠ pt} × ι) where
  lab i := c.lab i.2
  cont_lab i := c.cont_lab i.2
  p _ := restMat pt ref
  cont_p := continuous_const
  idem_p _ := rest_idem _ _
  ctrl_p z := rest_ctrl pt ref (fun i => c.lab i z)
  q _ := restMat pt ref
  cont_q := continuous_const
  idem_q _ := rest_idem _ _
  ctrl_q z := rest_ctrl pt ref (fun i => c.lab i z)
  agree := ⟨∅,isCompact_empty,fun _ _ => rfl⟩

omit [BottData 𝕜] [Fintype ι] [Fintype S] in
theorem slot_blocks (p : Mat 𝕜 G ι) (x y : ι ⊕ ({s : S // s ≠ pt} × ι)) :
    Matrix.fromBlocks p 0 0 (restMat pt ref) x y =
      slotMat pt ref p (splitSlot pt x) (splitSlot pt y) := by
  classical
  rcases x with i | ⟨⟨s,hs⟩,i⟩ <;> rcases y with j | ⟨⟨t,ht⟩,j⟩
  · simp [slotMat, splitSlot]
  · simp [slotMat, splitSlot, Ne.symm ht]
  · simp [slotMat, splitSlot, hs]
  · by_cases h : s = t <;> by_cases h' : i = j <;>
      simp [slotMat, splitSlot, restMat, Matrix.one_apply, h, h', ht]

omit [BottData 𝕜] in
theorem slot_idem (p : Mat 𝕜 G ι) (hp : p * p = p) :
    slotMat pt ref p * slotMat pt ref p = slotMat pt ref p := by
  let f := splitSlot (ι := ι) pt
  have he : (slotMat pt ref p).submatrix f f = Matrix.fromBlocks p 0 0 (restMat pt ref) :=
    Matrix.ext fun x y => (slot_blocks pt ref p x y).symm
  have hi : (slotMat pt ref p * slotMat pt ref p).submatrix f f = (slotMat pt ref p).submatrix f f := by
    rw [← Matrix.submatrix_mul_equiv _ _ _ f, he, Matrix.fromBlocks_multiply, rest_idem, hp]
    simp
  apply Matrix.ext
  intro i j
  obtain ⟨x,rfl⟩ := f.surjective i
  obtain ⟨y,rfl⟩ := f.surjective j
  exact congrFun (congrFun hi x) y

end Bost.Loc
