module

public import Bost.KTheory.WoodNormalized

@[expose] public section
noncomputable section
open scoped Classical unitInterval Matrix.Norms.Operator
open Matrix Bost.TopK Bost.Spec Bost.Analytic WithLp
open Bost.KTheory.WoodProjection Bost.KTheory.WoodReal Bost.KTheory.WoodScalarClutch Bost.KTheory.WoodNormalized

namespace Bost.KTheory.WoodClutchProjection

set_option backward.isDefEq.respectTransparency false

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
  {ι : Type} [Fintype ι] [DecidableEq ι]

theorem frameP_entries (t : I) : frameP t =
    !![1,0,0;0,realC t^2,realC t * realS t;0,realS t*realC t,realS t^2] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [frameP,frame,realC,realS,Matrix.mul_apply,Fin.sum_univ_two,pow_two]

theorem clutchP_phase_one (t : I) : clutchP 1 t = (frameP t).map Complex.ofReal := by
  rw [clutchP_entries,frameP_entries,cosPart_phase_one]
  apply Matrix.ext; intro i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.map_apply,pow_two,star_real]

theorem clutchP_phase_zero (t : I) : clutchP 0 t = (frameP (fold t)).map Complex.ofReal := by
  rw [clutchP_entries,frameP_entries,cosPart_phase_zero]
  apply Matrix.ext; intro i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.map_apply,pow_two,star_real,realS_fold]

section Complex
variable {D : Type*} [NormedRing D] [NormedAlgebra ℂ D]

def clutchRaw (z t : I) (p : Proj D ι) : Matrix ((ι⊕ι)×Fin 3) ((ι⊕ι)×Fin 3) D :=
  skron p.val (clutchP z t) + skron (base ι D) (1-clutchP z t)

theorem clutchRaw_idem (z t : I) (p : Proj D ι) : clutchRaw z t p * clutchRaw z t p = clutchRaw z t p := by
  have he := clutchP_idem z t
  have h₁ : clutchP z t * (1-clutchP z t)=0 := by rw [mul_sub,mul_one,he,sub_self]
  have h₂ : (1-clutchP z t)*clutchP z t=0 := by rw [sub_mul,one_mul,he,sub_self]
  simp only [clutchRaw,mul_add,add_mul,skron_mul,p.property,base_idem,he,h₁,h₂,skron_zero_right,comp_idem he,add_zero,zero_add]

def clutchProj (z t : I) (p : Proj D ι) : Proj D (width ι) :=
  ⟨Matrix.reindexRingEquiv D WoodProjection.shuffle (clutchRaw z t p), by rw [←map_mul,clutchRaw_idem]⟩

theorem continuous_clutchProj_of {T : Type*} [TopologicalSpace T]
    {z t : T→I} {p : T→Proj D ι} (hz : Continuous z) (ht : Continuous t) (hp : Continuous p) :
    Continuous fun w => clutchProj (z w) (t w) (p w) := by
  apply Continuous.subtype_mk
  apply continuous_matrix
  intro i j
  have hP := continuous_clutchP.comp (hz.prodMk ht)
  let a := (WoodProjection.shuffle (ι:=ι)).symm i
  let b := (WoodProjection.shuffle (ι:=ι)).symm j
  change Continuous fun w : T => clutchP (z w) (t w) a.2 b.2 • ((p w).val a.1 b.1) + (1-clutchP (z w) (t w)) a.2 b.2 • base ι D a.1 b.1
  exact ((hP.matrix_elem a.2 b.2).smul (hp.subtype_val.matrix_elem a.1 b.1)).add (((continuous_const.sub hP).matrix_elem a.2 b.2).smul continuous_const)

theorem clutchRaw_ref (z t : I) : clutchRaw z t (reference D ι) = skron (base ι D) (1:Matrix (Fin 3) (Fin 3) ℂ) := by
  change skron (base ι D) (clutchP z t) + skron (base ι D) (1-clutchP z t) = _
  apply Matrix.ext
  intro a b
  simp only [Matrix.add_apply,skron_apply]
  rw [←add_smul]
  congr 1
  simp [Matrix.sub_apply]

theorem clutchProj_ref (z t : I) : clutchProj z t (reference D ι) = reference D (width ι) := by
  apply Subtype.ext
  change Matrix.reindexRingEquiv D WoodProjection.shuffle (clutchRaw z t _) = _
  rw [clutchRaw_ref]
  change Matrix.reindexRingEquiv D WoodProjection.shuffle (skron (base ι D) (1:Matrix (Fin 3) (Fin 3) ℂ)) = base (width ι) D
  ext (⟨i,r⟩ | ⟨i,r⟩) (⟨j,s⟩ | ⟨j,s⟩) <;>
    by_cases hi : i=j <;> by_cases hr : r=s <;> simp [WoodProjection.shuffle,width,skron_apply,base,hi,hr]

theorem clutchProj_tzero (z : I) (p : Proj D ι) : clutchProj z 0 p = clutchProj 0 0 p := by
  apply Subtype.ext
  change Matrix.reindexRingEquiv D WoodProjection.shuffle (clutchRaw z 0 p) = Matrix.reindexRingEquiv D WoodProjection.shuffle (clutchRaw 0 0 p)
  simp [clutchRaw]

theorem clutchProj_tone (z : I) (p : Proj D ι) : clutchProj z 1 p = clutchProj z 0 p := by
  apply Subtype.ext
  change Matrix.reindexRingEquiv D WoodProjection.shuffle (clutchRaw z 1 p) = Matrix.reindexRingEquiv D WoodProjection.shuffle (clutchRaw z 0 p)
  simp [clutchRaw]

end Complex

theorem clutchProj_real {z t v : I} (h : clutchP z t = (frameP v).map Complex.ofReal) (p : Proj A ι) :
    clutchProj z t (onProj inclUnit p) = onProj inclUnit (realProj v (onProj inclUnit p)) := by
  apply Subtype.ext
  apply Matrix.ext
  intro i j
  let a := (WoodProjection.shuffle (ι:=ι)).symm i
  let b := (WoodProjection.shuffle (ι:=ι)).symm j
  change clutchRaw z t (onProj inclUnit p) a b = inclUnit (realProjRaw v (onProj inclUnit p) a b)
  have hre : matrixRe (onProj inclUnit p).val = p.val := matrixRe_incl p.val
  have him : matrixIm (onProj inclUnit p).val = 0 := matrixIm_incl p.val
  rw [clutchRaw,realProjRaw,hre,him,h,skron_zero,add_zero]
  change _ = inclUnit (skron p.val (frameP v) a b + skron (base ι A) (1-frameP v) a b)
  rw [map_add]
  simp only [Matrix.add_apply, skron_apply, Matrix.map_apply,Matrix.sub_apply]
  have hbase : base ι (Cplx A) a.1 b.1 = inclUnit (base ι A a.1 b.1) := by
    exact (congrFun (congrFun (onBase (ι:=ι) (inclUnit (A:=A))) a.1) b.1).symm
  rw [hbase]
  have hscalar : ((1 : Matrix (Fin 3) (Fin 3) ℂ) a.2 b.2) = ((1 : Matrix (Fin 3) (Fin 3) ℝ) a.2 b.2 : ℂ) := by
    by_cases he : a.2=b.2 <;> simp [Matrix.one_apply,he]
  rw [hscalar, ←Complex.ofReal_sub]
  have he : (onProj inclUnit p).val a.1 b.1 = inclUnit (p.val a.1 b.1) := rfl
  rw [he]
  apply Cplx.ext <;> simp [inclUnit,inclAlg,Cplx.incl,Cplx.smul_re,Cplx.smul_im]

theorem clutchProj_zone (t : I) (p : Proj A ι) : clutchProj 1 t (onProj inclUnit p) =
    onProj inclUnit (realProj t (onProj inclUnit p)) := clutchProj_real (clutchP_phase_one t) p

theorem clutchProj_zzero (t : I) (p : Proj A ι) : clutchProj 0 t (onProj inclUnit p) =
    onProj inclUnit (realProj (fold t) (onProj inclUnit p)) := clutchProj_real (clutchP_phase_zero t) p

def clutchProjIncl (z t : I) (p : Proj A ι) : Proj (Cplx A) (width ι) := clutchProj z t (inclProj p)

theorem continuous_clutchProjIncl_of {T : Type*} [TopologicalSpace T]
    {z t : T→I} {p : T→Proj A ι} (hz : Continuous z) (ht : Continuous t) (hp : Continuous p) :
    Continuous fun w => clutchProjIncl (z w) (t w) (p w) :=
  continuous_clutchProj_of hz ht (continuous_inclProj.comp hp)

def projectionDifference {κ : Type} [Fintype κ] [DecidableEq κ] {D : Type*} [Ring D]
    (p q : Proj D κ) : Proj D (κ⊕κ) := ⟨difference p.val q.val, difference_idem p.property q.property⟩

theorem projectionDifference_self {κ : Type} [Fintype κ] [DecidableEq κ] {D : Type*} [Ring D]
    (p : Proj D κ) : projectionDifference p p=reference D (κ⊕κ) := Subtype.ext (difference_self p.property)

theorem continuous_projectionDifference {κ : Type} [Fintype κ] [DecidableEq κ] {D : Type*} [NormedRing D]
    {Z : Type*} [TopologicalSpace Z] {p q : Z→Proj D κ} (hp : Continuous p) (hq : Continuous q) :
    Continuous fun z => projectionDifference (p z) (q z) :=
  (continuous_difference hp.subtype_val hq.subtype_val).subtype_mk _

theorem onProjectionDifference {𝕜 : Type} [RCLike 𝕜] {D R : Type*} [NormedRing D] [NormedAlgebra 𝕜 D]
    [NormedRing R] [NormedAlgebra 𝕜 R] (f : D→A[𝕜] R) {κ : Type} [Fintype κ] [DecidableEq κ]
    (p q : Proj D κ) : onProj f (projectionDifference p q) = projectionDifference (onProj f p) (onProj f q) :=
  Subtype.ext (onDifference f p.val q.val)

def clutchDifference (z t : I) (p : Proj A ι) : Proj (Cplx A) (width ι ⊕ width ι) :=
  projectionDifference (clutchProj z t (onProj inclUnit p)) (clutchProj z 0 (onProj inclUnit p))

section Norm
variable {D : Type*} [NormedRing D] [NormedAlgebra ℂ D]
variable (qC : D →A[ℂ] ℂ)

theorem clutchProj_normalized (z t : I) (p : Proj D ι) (hp : onProj qC p = reference ℂ ι) :
    onProj qC (clutchProj z t p) = reference ℂ (width ι) := by
  rw [←clutchProj_ref (D:=ℂ) (ι:=ι) z t]
  apply Subtype.ext
  apply Matrix.ext
  intro i j
  let a := (WoodProjection.shuffle (ι:=ι)).symm i
  let b := (WoodProjection.shuffle (ι:=ι)).symm j
  change qC (clutchRaw z t p a b) = clutchRaw z t (reference ℂ ι) a b
  have hq := congrFun (congrFun (congrArg Subtype.val hp) a.1) b.1
  have hbase := congrFun (congrFun (onBase (ι:=ι) qC) a.1) b.1
  change qC (p.val a.1 b.1)=base ι ℂ a.1 b.1 at hq
  change qC (base ι D a.1 b.1)=base ι ℂ a.1 b.1 at hbase
  simp only [clutchRaw,Matrix.add_apply,skron_apply,map_add,map_smul,hq,hbase]
  rfl

end Norm
end Bost.KTheory.WoodClutchProjection
