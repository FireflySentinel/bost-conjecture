module

public import Bost.KTheory.WoodReal
public import Bost.KTheory.WoodScalarClutch
public import Bost.TopK.MatrixMap
public import Bost.TopK.MatrixFlatten
public import Bost.Analytic.RelativeRepresentatives

@[expose] public section
noncomputable section
open scoped Classical unitInterval Matrix.Norms.Operator
open Matrix Bost.TopK Bost.Spec Bost.Analytic Bost.KTheory.WoodReal Bost.KTheory.WoodScalarClutch

namespace Bost.KTheory.WoodProjection

set_option backward.isDefEq.respectTransparency false

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
  {ι : Type} [Fintype ι] [DecidableEq ι]

def inclAlg : A →ₐ[ℝ] Cplx A where
  toFun := Cplx.incl
  map_one' := rfl
  map_zero' := map_zero Cplx.incl
  map_add' := map_add Cplx.incl
  map_mul' := map_mul Cplx.incl
  commutes' r := by rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]; exact map_smul (Cplx.incl (E:=A)) r 1

def inclUnit : A →A[ℝ] Cplx A :=
  { inclAlg with cont := Cplx.continuous_incl }

def conjugateAlg : Cplx A →ₐ[ℝ] Cplx A where
  toFun := WoodReal.conjugate
  map_one' := by ext <;> simp [WoodReal.conjugate]
  map_zero' := map_zero WoodReal.conjugate
  map_add' := map_add WoodReal.conjugate
  map_mul' := map_mul WoodReal.conjugate
  commutes' r := by
    rw [Algebra.algebraMap_eq_smul_one]
    have h : WoodReal.conjugate (1 : Cplx A) = 1 := by ext <;> simp [WoodReal.conjugate]
    simpa only [h] using map_smul (WoodReal.conjugate (X:=A)) r 1

def conjugateUnit : Cplx A →A[ℝ] Cplx A :=
  { conjugateAlg with cont := continuous_conjugate }

@[simp] theorem conjugate_inclUnit (a : A) : conjugateUnit (inclUnit a) = inclUnit a := conjugate_incl a

def matrixRe {κ : Type} (p : Matrix κ κ (Cplx A)) : Matrix κ κ A := p.map Cplx.re

def matrixIm {κ : Type} (p : Matrix κ κ (Cplx A)) : Matrix κ κ A := p.map Cplx.im

@[simp] theorem matrixRe_incl (p : Matrix ι ι A) : matrixRe (onMatrix inclUnit p) = p := rfl
@[simp] theorem matrixIm_incl (p : Matrix ι ι A) : matrixIm (onMatrix inclUnit p) = 0 := rfl

@[simp] theorem matrixRe_conjugate (p : Matrix ι ι (Cplx A)) : matrixRe (onMatrix conjugateUnit p) = matrixRe p := rfl
@[simp] theorem matrixIm_conjugate (p : Matrix ι ι (Cplx A)) : matrixIm (onMatrix conjugateUnit p) = -matrixIm p := rfl

omit [DecidableEq ι] in
theorem matrixRe_mul (p q : Matrix ι ι (Cplx A)) :
    matrixRe (p*q) = matrixRe p*matrixRe q - matrixIm p*matrixIm q := by
  ext i j
  change (∑ k, p i k*q k j).re = _
  rw [show (∑ k, p i k * q k j).re = ∑ k, (p i k*q k j).re from map_sum Cplx.reL _ _]
  simp [matrixRe,matrixIm,Matrix.mul_apply,Finset.sum_sub_distrib]

omit [DecidableEq ι] in
theorem matrixIm_mul (p q : Matrix ι ι (Cplx A)) :
    matrixIm (p*q) = matrixRe p*matrixIm q + matrixIm p*matrixRe q := by
  ext i j
  change (∑ k, p i k*q k j).im = _
  rw [show (∑ k, p i k * q k j).im = ∑ k, (p i k*q k j).im from map_sum Cplx.imL _ _]
  simp [matrixRe,matrixIm,Matrix.mul_apply,Finset.sum_add_distrib]

omit [Fintype ι] [DecidableEq ι] in
theorem continuous_matrixRe : Continuous (matrixRe (A := A) (κ := ι)) := by
  apply continuous_matrix
  intro i j
  exact Cplx.continuous_re.comp (continuous_id.matrix_elem i j)

omit [Fintype ι] [DecidableEq ι] in
theorem continuous_matrixIm : Continuous (matrixIm (A := A) (κ := ι)) := by
  apply continuous_matrix
  intro i j
  exact Cplx.continuous_im.comp (continuous_id.matrix_elem i j)

variable {𝕜 : Type} [RCLike 𝕜]
  {D : Type*} [NormedRing D] [NormedAlgebra 𝕜 D]
  {κ : Type} [Fintype κ] [DecidableEq κ]

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem skron_add_right (p : Matrix ι ι D) (q q' : Matrix κ κ 𝕜) :
    skron p (q+q') = skron p q + skron p q' := by ext x y; simp [skron_apply,add_smul]

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem skron_neg_right (p : Matrix ι ι D) (q : Matrix κ κ 𝕜) :
    skron p (-q) = -skron p q := by ext x y; simp [skron_apply]

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem skron_neg_left (p : Matrix ι ι D) (q : Matrix κ κ 𝕜) :
    skron (-p) q = -skron p q := by ext x y; simp [skron_apply]

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
@[simp] theorem skron_zero_right (p : Matrix ι ι D) : skron p (0 : Matrix κ κ 𝕜) = 0 := by ext x y; simp [skron_apply]

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem continuous_skron {Z : Type*} [TopologicalSpace Z]
  {p : Z → Matrix ι ι D} {e : Z → Matrix κ κ 𝕜} (hp : Continuous p) (he : Continuous e) :
    Continuous fun z => skron (p z) (e z) := by
  apply continuous_matrix
  intro i j
  exact (he.matrix_elem i.2 j.2).smul (hp.matrix_elem i.1 j.1)

abbrev width (ι : Type) := ι × Fin 3

def shuffle : ((ι ⊕ ι) × Fin 3) ≃ (width ι ⊕ width ι) := Equiv.sumProdDistrib _ _ _

def realProjRaw (t : I) (p : Proj (Cplx A) ι) : Matrix ((ι⊕ι)×Fin 3) ((ι⊕ι)×Fin 3) A :=
  skron (matrixRe p.val) (frameP t) + skron (matrixIm p.val) (frameJ t) +
    skron (base ι A) (1-frameP t)

theorem realProjRaw_idem (t : I) (p : Proj (Cplx A) ι) : realProjRaw t p * realProjRaw t p = realProjRaw t p := by
  have he := frameP_sq t
  have ha : frameP t*(1-frameP t)=0 := by rw [mul_sub,mul_one,he,sub_self]
  have hb : (1-frameP t)*frameP t=0 := by rw [sub_mul,one_mul,he,sub_self]
  have hc : frameJ t*(1-frameP t)=0 := by rw [mul_sub,mul_one,frameJ_mul_frameP,sub_self]
  have hd : (1-frameP t)*frameJ t=0 := by rw [sub_mul,one_mul,frameP_mul_frameJ,sub_self]
  have hm := congrArg matrixRe p.property
  have hn := congrArg matrixIm p.property
  rw [matrixRe_mul] at hm
  rw [matrixIm_mul] at hn
  simp only [realProjRaw,mul_add,add_mul,skron_mul,frameP_sq,frameJ_sq,frameP_mul_frameJ,frameJ_mul_frameP,
    ha,hb,hc,hd,skron_zero_right,add_zero,zero_add,skron_neg_right,comp_idem he,base_idem]
  calc
    _ = (skron (matrixRe p.val * matrixRe p.val) (frameP t) - skron (matrixIm p.val * matrixIm p.val) (frameP t)) +
      (skron (matrixRe p.val * matrixIm p.val) (frameJ t) + skron (matrixIm p.val * matrixRe p.val) (frameJ t)) +
      skron (base ι A) (1-frameP t) := by abel
    _ = _ := by rw [←skron_sub,←skron_add,hm,hn]

def realProj (t : I) (p : Proj (Cplx A) ι) : Proj A (width ι) :=
  ⟨Matrix.reindexRingEquiv A shuffle (realProjRaw t p), by rw [←map_mul,realProjRaw_idem]⟩

theorem continuous_realProj : Continuous fun w : I × Proj (Cplx A) ι => realProj w.1 w.2 := by
  apply Continuous.subtype_mk
  apply continuous_matrix
  intro i j
  exact (((continuous_skron ((continuous_matrixRe.comp continuous_subtype_val).comp continuous_snd)
      (continuous_frameP.comp continuous_fst)).add
    (continuous_skron ((continuous_matrixIm.comp continuous_subtype_val).comp continuous_snd)
      (continuous_frameJ.comp continuous_fst))).add
    (continuous_skron continuous_const (continuous_const.sub (continuous_frameP.comp continuous_fst)))).matrix_elem
    (shuffle.symm i) (shuffle.symm j)

set_option backward.isDefEq.respectTransparency true in
theorem continuous_realProj_of {T : Type*} [TopologicalSpace T]
    {t : T→I} {p : T→Proj (Cplx A) ι} (ht : Continuous t) (hp : Continuous p) :
    Continuous fun w => realProj (t w) (p w) := by
  let arg : T → I×Proj (Cplx A) ι := fun w => (t w,p w)
  have ha : Continuous arg := ht.prodMk hp
  change Continuous ((fun w : I×Proj (Cplx A) ι => realProj w.1 w.2) ∘ arg)
  exact (continuous_realProj (A:=A) (ι:=ι)).comp ha

theorem realProjRaw_ref (t : I) : realProjRaw t (reference (Cplx A) ι) = skron (base ι A) (1:Matrix (Fin 3) (Fin 3) ℝ) := by
  rw [← onProj_ref inclUnit,realProjRaw]
  change skron (matrixRe (onMatrix inclUnit (base ι A))) (frameP t) +
    skron (matrixIm (onMatrix inclUnit (base ι A))) (frameJ t) + _ = _
  rw [matrixRe_incl,matrixIm_incl,skron_zero,add_zero,←skron_add_right]
  congr 1
  abel

theorem reindex_skron_reference : Matrix.reindexRingEquiv A (shuffle (ι := ι))
    (skron (base ι A) (1:Matrix (Fin 3) (Fin 3) ℝ)) = base (width ι) A := by
  ext (⟨i,r⟩ | ⟨i,r⟩) (⟨j,s⟩ | ⟨j,s⟩) <;>
    by_cases hi : i=j <;> by_cases hr : r=s <;> simp [shuffle,width,skron_apply,base,hi,hr]

theorem realProj_ref (t : I) : realProj t (reference (Cplx A) ι) = reference A (width ι) :=
  Subtype.ext (by change Matrix.reindexRingEquiv A shuffle (realProjRaw t _) = _; rw [realProjRaw_ref,reindex_skron_reference]; rfl)

theorem realProj_end (p : Proj (Cplx A) ι) :
    realProj (A := A) (ι := ι) 1 (onProj (𝕜 := ℝ) (ι := ι) (conjugateUnit (A := A)) p) =
      realProj (A := A) (ι := ι) 0 p := by
  apply Subtype.ext
  change Matrix.reindexRingEquiv A shuffle (realProjRaw 1 (onProj conjugateUnit p)) = Matrix.reindexRingEquiv A shuffle (realProjRaw 0 p)
  apply congrArg (Matrix.reindexRingEquiv A shuffle)
  change skron (matrixRe (onMatrix conjugateUnit p.val)) (frameP 1) + skron (matrixIm (onMatrix conjugateUnit p.val)) (frameJ 1) + skron (base ι A) (1-frameP 1) = _
  rw [matrixRe_conjugate,matrixIm_conjugate,frameP_end,frameJ_end,skron_neg_left,skron_neg_right,neg_neg]
  rfl

def inclProj (p : Proj A ι) : Proj (Cplx A) ι := onProj (𝕜:=ℝ) (ι:=ι) (inclUnit (A:=A)) p

theorem continuous_inclProj : Continuous (inclProj (A:=A) (ι:=ι)) := onProj_continuous (inclUnit (A:=A))

def realProjIncl (t : I) (p : Proj A ι) : Proj A (width ι) :=
  realProj (A:=A) (ι:=ι) t (inclProj p)

end Bost.KTheory.WoodProjection
