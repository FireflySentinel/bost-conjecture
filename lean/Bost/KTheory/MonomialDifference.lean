module

public import Bost.KTheory.ComplexClutchExponential

@[expose] public noncomputable section
open Matrix Bost.TopK Bost.Spec
open scoped Classical Matrix.Norms.Operator unitInterval

namespace Bost.KTheory

variable {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]
variable {κ : Type} [Fintype κ] [DecidableEq κ]
local notation "M" => Matrix κ κ R


def matrixMonomial (p : {p : M // p*p=p}) (z : ℂˣ) : Mˣ where
  val := z.val•p.val+(1-p.val)
  inv := z⁻¹.val•p.val+(1-p.val)
  val_inv := by
    have h₁ : p.val*(1-p.val)=0 := by rw [mul_sub,mul_one,p.property,sub_self]
    have h₂ : (1-p.val)*p.val=0 := by rw [sub_mul,one_mul,p.property,sub_self]
    simp only [mul_add,add_mul,smul_mul_assoc,mul_smul_comm,p.property,comp_idem p.property,h₁,h₂,smul_zero,add_zero,zero_add]
    rw [← mul_smul,Units.inv_mul,one_smul,add_sub_cancel]
  inv_val := by
    have h₁ : p.val*(1-p.val)=0 := by rw [mul_sub,mul_one,p.property,sub_self]
    have h₂ : (1-p.val)*p.val=0 := by rw [sub_mul,one_mul,p.property,sub_self]
    simp only [mul_add,add_mul,smul_mul_assoc,mul_smul_comm,p.property,comp_idem p.property,h₁,h₂,smul_zero,add_zero,zero_add]
    rw [← mul_smul,Units.mul_inv,one_smul,add_sub_cancel]

omit [CompleteSpace R] in
theorem matrixMonomial_one (p : {p : M // p*p=p}) : matrixMonomial p 1=1 := by
  apply Units.ext
  change (1:ℂ)•p.val+(1-p.val)=1
  simp

theorem continuous_matrixMonomial :
    Continuous fun w : ({p : M // p*p=p}) × (ℂˣ) => matrixMonomial w.1 w.2 := by
  apply Units.isOpenEmbedding_val.isEmbedding.continuous_iff.mpr
  change Continuous fun w : ({p : M // p*p=p}) × (ℂˣ) => w.2.val•w.1.val+(1-w.1.val)
  have hp := continuous_subtype_val.comp (continuous_fst : Continuous fun w : ({p : M // p*p=p}) × (ℂˣ) => w.1)
  exact ((Units.continuous_val.comp continuous_snd).smul hp).add (continuous_const.sub hp)

def differenceProj (p q : {p : M // p*p=p}) : Proj R κ :=
  ⟨difference p.val q.val,difference_idem p.property q.property⟩

omit [NormedAlgebra ℂ R] [CompleteSpace R] in
theorem differenceProj_self (p : {p : M // p*p=p}) : differenceProj p p=reference R κ :=
  Subtype.ext (difference_self p.property)

omit [NormedAlgebra ℂ R] [CompleteSpace R] in
theorem continuous_differenceProj : Continuous fun w : ({p : M // p*p=p}) × ({p : M // p*p=p}) => differenceProj w.1 w.2 :=
  (continuous_difference continuous_fst.subtype_val continuous_snd.subtype_val).subtype_mk _

omit [CompleteSpace R] in
theorem matrixMonomial_difference (p q : {p : M // p*p=p}) (z : ℂˣ) :
    projectionLoopUnit (differenceProj p q) z =
      clutchTurnUnit (1-q.val)*clutchDiagUnit (matrixMonomial p z) (matrixMonomial ⟨1-q.val,comp_idem q.property⟩ z)*(clutchTurnUnit (1-q.val))⁻¹ := by
  let T := clutchTurnUnit (1-q.val)
  let d := fromBlocks p.val 0 0 (1-q.val)
  have hd : (differenceProj p q).val=clutchConjugation T d := rfl
  apply Units.ext
  change z.val•(differenceProj p q).val+(1-(differenceProj p q).val)=
    clutchConjugation T (fromBlocks (matrixMonomial p z).val 0 0 (matrixMonomial ⟨1-q.val,comp_idem q.property⟩ z).val)
  have he : fromBlocks (matrixMonomial p z).val 0 0 (matrixMonomial ⟨1-q.val,comp_idem q.property⟩ z).val=z.val•d+(1-d) := by
    ext (i|i) (j|j) <;> simp [d,matrixMonomial,Matrix.one_apply]
  rw [hd,he]
  simp only [clutchConjugation]
  rw [mul_add,add_mul,mul_smul_comm,smul_mul_assoc,mul_sub,sub_mul,mul_one,Units.mul_inv]

omit [CompleteSpace R] in
theorem matrixMonomial_difference_relative (p q : {p : M // p*p=p}) (z : ℂˣ) :
    projectionLoopUnit (differenceProj p q) z*(projectionLoopUnit (reference R κ) z)⁻¹ =
      clutchTurnUnit (1-q.val)*clutchDiagUnit (matrixMonomial p z*(matrixMonomial q z)⁻¹) 1*(clutchTurnUnit (1-q.val))⁻¹ := by
  rw [← differenceProj_self q,matrixMonomial_difference p q,matrixMonomial_difference q q]
  let T := clutchTurnUnit (1-q.val)
  let u := matrixMonomial p z
  let v := matrixMonomial q z
  let w := matrixMonomial ⟨1-q.val,comp_idem q.property⟩ z
  change (T*clutchDiagUnit u w*T⁻¹)*(T*clutchDiagUnit v w*T⁻¹)⁻¹=_
  calc
    _=T*(clutchDiagUnit u w*(clutchDiagUnit v w)⁻¹)*T⁻¹ := by group
    _=_ := by rw [clutch_diagUnit_inv,clutch_diagUnit_mul,mul_inv_cancel]

end Bost.KTheory
