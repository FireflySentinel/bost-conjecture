module

public import Bost.KTheory.ComplexClutchExponential

@[expose] public noncomputable section
open Matrix Bost.TopK Bost.Spec Bost.Telescope GenLoop
open scoped Classical Matrix.Norms.Operator unitInterval

namespace Bost.KTheory

variable {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]
variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "M" => Matrix (ι⊕ι) (ι⊕ι) R
local notation "E" => base ι R


theorem clutchConjugation_idem {D : Type*} [Ring D] (u : Dˣ) {p : D} (hp : p*p=p) :
    clutchConjugation u p * clutchConjugation u p = clutchConjugation u p := by
  unfold clutchConjugation
  rw [← mul_assoc,← mul_assoc,mul_assoc (u.val*p),Units.inv_mul,mul_one,mul_assoc u.val p p,hp]

omit [CompleteSpace R] in
theorem rotationUnit_fixed_base (s : I) (v : Mˣ) (hL : v.val*E=E) (hR : E*v.val=E) :
    clutchConjugation (rotationUnit s v v⁻¹) (fromBlocks E 0 0 (0:M))=fromBlocks E 0 0 0 := by
  let e := fromBlocks E 0 0 E
  let d := fromBlocks E 0 0 (0:M)
  let T := clutchTurnUnit (scalarAt ℂ R (ι⊕ι) s)
  let U := clutchDiagUnit v (1:Mˣ)
  have hInvL : v⁻¹.val*E=E := by
    calc
      v⁻¹.val*E=v⁻¹.val*(v.val*E) := by rw [hL]
      _=E := by rw [← mul_assoc,Units.inv_mul,one_mul]
  have hInvR : E*v⁻¹.val=E := by
    calc
      E*v⁻¹.val=(E*v.val)*v⁻¹.val := by rw [hR]
      _=E := by rw [mul_assoc,Units.mul_inv,mul_one]
  have hUE : U.val*e=e := by change fromBlocks v.val 0 0 (1:M)*e=e; simp [e,fromBlocks_multiply,hL]
  have hUiE : U⁻¹.val*e=e := by change fromBlocks v⁻¹.val 0 0 (1:M)*e=e; simp only [e,fromBlocks_multiply,Matrix.mul_zero,Matrix.zero_mul,Matrix.one_mul,add_zero,zero_add,hInvL]
  have hEU : e*U.val=e := by change e*fromBlocks v.val 0 0 (1:M)=e; simp [e,fromBlocks_multiply,hR]
  have hEUi : e*U⁻¹.val=e := by change e*fromBlocks v⁻¹.val 0 0 (1:M)=e; simp only [e,fromBlocks_multiply,Matrix.mul_zero,Matrix.zero_mul,Matrix.mul_one,add_zero,zero_add,hInvR]
  have hTE : T.val*e=e*T.val := clutchConjugation_fixed T e (swung_self (scalarAt_comm ℂ s E))
  have hTiE : T⁻¹.val*e=e*T⁻¹.val := by
    have h := congrArg (fun m=>T⁻¹.val*m*T⁻¹.val) hTE
    simpa [mul_assoc] using h.symm
  have hRot : rotationUnit s v v⁻¹=U*T*U⁻¹*T⁻¹ := by rw [rotationUnit,clutch_diagUnit_inv,inv_one]
  have hRe : (rotationUnit s v v⁻¹).val*e=e := by
    rw [hRot]
    change U.val*T.val*U⁻¹.val*T⁻¹.val*e=e
    rw [mul_assoc _ T⁻¹.val e,hTiE,← mul_assoc, mul_assoc _ U⁻¹.val e,hUiE,mul_assoc U.val T.val e,hTE,← mul_assoc,hUE,mul_assoc,Units.mul_inv,mul_one]
  have hER : e*(rotationUnit s v v⁻¹).val=e := by
    rw [hRot]
    change e*(U.val*T.val*U⁻¹.val*T⁻¹.val)=e
    rw [← mul_assoc,← mul_assoc,← mul_assoc,hEU,← hTE,mul_assoc T.val e U⁻¹.val,hEUi,hTE,mul_assoc,Units.mul_inv,mul_one]
  have hERi : e*(rotationUnit s v v⁻¹)⁻¹.val=e := by
    calc
      e*(rotationUnit s v v⁻¹)⁻¹.val=(e*(rotationUnit s v v⁻¹).val)*(rotationUnit s v v⁻¹)⁻¹.val := by rw [hER]
      _=e := by rw [mul_assoc,Units.mul_inv,mul_one]
  have hed : e*d=d := by simp [e,d,fromBlocks_multiply,base_idem]
  have hde : d*e=d := by simp [e,d,fromBlocks_multiply,base_idem]
  change (rotationUnit s v v⁻¹).val*d*(rotationUnit s v v⁻¹)⁻¹.val=d
  calc
    _=(rotationUnit s v v⁻¹).val*(e*d*e)*(rotationUnit s v v⁻¹)⁻¹.val := by rw [hed,hde]
    _=e*d*e := by rw [← mul_assoc,← mul_assoc,mul_assoc _ e d,← mul_assoc _ e d,hRe,mul_assoc _ e _,hERi]
    _=d := by rw [hed,hde]

def comparisonIndices (ι : Type) :
    ((ι⊕(ι⊕ι))⊕(ι⊕(ι⊕ι))) ≃ (((ι⊕ι)⊕(ι⊕ι))⊕(ι⊕ι)) where
  toFun := Sum.elim (Sum.elim (fun i=>.inl (.inl (.inl i))) Sum.inr)
    (Sum.elim (fun i=>.inl (.inl (.inr i))) (fun i=>.inl (.inr i)))
  invFun := Sum.elim (Sum.elim (Sum.elim (fun i=>.inl (.inl i)) (fun i=>.inr (.inl i)))
    (fun i=>.inr (.inr i))) (fun i=>.inl (.inr i))
  left_inv := by rintro ((i|i)|(i|i)) <;> rfl
  right_inv := by rintro (((i|i)|i)|i) <;> rfl

def conjugacyPad (w : Matrix ((ι⊕ι)⊕(ι⊕ι)) ((ι⊕ι)⊕(ι⊕ι)) R) (hw : w*w=w) : Proj R (ι⊕(ι⊕ι)) :=
  ⟨(fromBlocks w 0 0 (1:M)).submatrix (comparisonIndices ι) (comparisonIndices ι),by
    rw [submatrix_mul_equiv]; simp [fromBlocks_multiply,hw]⟩

omit [NormedAlgebra ℂ R] [CompleteSpace R] in
theorem conjugacyPad_block (p : Proj R ι) :
    conjugacyPad (fromBlocks p.val 0 0 (0:M)) (by simp [fromBlocks_multiply,p.property])=blockSum p (reference R (ι⊕ι)) := by
  apply Subtype.ext
  ext ((i|i)|(i|i)) ((j|j)|(j|j)) <;> rfl

omit [NormedAlgebra ℂ R] [CompleteSpace R] in
theorem continuous_conjugacyPad {Z : Type*} [TopologicalSpace Z]
    (w : Z→Matrix ((ι⊕ι)⊕(ι⊕ι)) ((ι⊕ι)⊕(ι⊕ι)) R) (hw : ∀ z,w z*w z=w z) (hc : Continuous w) :
    Continuous fun z=>conjugacyPad (w z) (hw z) :=
  ((hc.matrix_fromBlocks continuous_const continuous_const continuous_const).matrix_submatrix _ _).subtype_mk _

theorem homotopic_right_of_conjugacy {N : Type} (p q : Cubes R ι N)
    (v : C((N→I),Mˣ)) (hv : ∀ x,(v x).val * (q x).val=(p x).val*(v x).val)
    (hb : ∀ x ∈ Cube.boundary N,(v x).val*E=E ∧ E*(v x).val=E) :
    GenLoop.Homotopic (Cubes.right (ι⊕ι) q) (Cubes.right (ι⊕ι) p) := by
  let h (w : I×(N→I)) : I×Mˣ×Mˣ := (w.1,v w.2,(v w.2)⁻¹)
  have hh : Continuous h := continuous_fst.prodMk ((v.continuous.comp continuous_snd).prodMk (v.continuous.comp continuous_snd).inv)
  let U (w : I×(N→I)) := rotationUnit (h w).1 (h w).2.1 (h w).2.2
  have hU : Continuous U := (continuous_rotationUnit (A:=R) (ι:=ι)).comp hh
  let F (w : I×(N→I)) := clutchConjugation (U w) (fromBlocks (q w.2).val 0 0 (0:M))
  have hF : Continuous F := ((Units.continuous_val.comp hU).mul
    ((q.val.continuous.subtype_val.comp continuous_snd).matrix_fromBlocks continuous_const continuous_const continuous_const)).mul
      (Units.continuous_val.comp hU.inv)
  have hId (w) : F w*F w=F w := clutchConjugation_idem _ (by simp [fromBlocks_multiply,(q w.2).property])
  refine post_hom (p:=Cubes.right (ι⊕ι) q) (q:=Cubes.right (ι⊕ι) p) (fun w=>conjugacyPad (F w) (hId w))
    (continuous_conjugacyPad F hId hF) ?_ ?_ ?_
  · intro x
    have he : F (0,x)=fromBlocks (q x).val 0 0 (0:M) := by
      change clutchConjugation (rotationUnit 0 (v x) (v x)⁻¹) _=_
      rw [rotationUnit_zero,mul_inv_cancel]
      have h : clutchDiagUnit (1:Mˣ) (1:Mˣ)=1 := by apply Units.ext; exact fromBlocks_one
      simp [h,clutchConjugation]
    change conjugacyPad (F (0,x)) _ = blockSum (q x) (reference R (ι⊕ι))
    simpa only [he] using conjugacyPad_block (q x)
  · intro x
    have he : F (1,x)=fromBlocks (p x).val 0 0 (0:M) := by
      change clutchConjugation (rotationUnit 1 (v x) (v x)⁻¹) _=_
      rw [rotationUnit_one,clutchConjugation_diagUnit]
      have h : clutchConjugation (v x) (q x).val=(p x).val := by rw [clutchConjugation,hv,mul_assoc,Units.mul_inv,mul_one]
      rw [h]; simp [clutchConjugation]
    change conjugacyPad (F (1,x)) _ = blockSum (p x) (reference R (ι⊕ι))
    simpa only [he] using conjugacyPad_block (p x)
  · intro s x hx
    have hq : q x=reference R ι := q.property x hx
    have he : F (s,x)=fromBlocks E 0 0 (0:M) := by
      change clutchConjugation (rotationUnit s (v x) (v x)⁻¹) (fromBlocks (q x).val 0 0 _)=_
      rw [hq]
      exact rotationUnit_fixed_base s (v x) (hb x hx).1 (hb x hx).2
    have H : conjugacyPad (fromBlocks E 0 0 (0:M)) (by simp [fromBlocks_multiply,base_idem]) = reference R (ι⊕(ι⊕ι)) := (conjugacyPad_block (reference R ι)).trans blockSum_ref
    simpa only [he] using H

end Bost.KTheory
