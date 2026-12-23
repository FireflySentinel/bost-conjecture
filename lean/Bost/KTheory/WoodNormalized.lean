module

public import Bost.KTheory.WoodTwistPaths
public import Bost.KTheory.ComplexUnitization

@[expose] public section
noncomputable section
open scoped Classical unitInterval Matrix.Norms.Operator
open Matrix Bost.TopK Bost.Spec Bost.Analytic WithLp GenLoop
open Bost.KTheory.WoodProjection Bost.KTheory.WoodTwistPaths Bost.KTheory.WoodReal

namespace Bost.KTheory.WoodNormalized

set_option backward.isDefEq.respectTransparency false

variable {X : Type*} [NonUnitalNormedRing X] [NormedSpace ℝ X]
    [IsScalarTower ℝ X X] [SMulCommClass ℝ X X]
    {ι N : Type} [Fintype ι] [DecidableEq ι]

local notation "A" => BanachUnitization ℝ X
local notation "E" => ComplexifiedUnitization X
local notation "qR" => scalarQuotient ℝ («I» := X)
local notation "qC" => complexifiedAugmentation (X := X)

@[simp] theorem augmentation_incl (a : A) : qC (inclUnit a) = (qR a : ℂ) := by
  rw [complexifiedAugmentation_apply]
  rfl

@[simp] theorem augmentation_conjugate (a : E) : qC (conjugateUnit a) = star (qC a) := by
  rw [complexifiedAugmentation_apply,complexifiedAugmentation_apply]
  apply Complex.ext
  · rfl
  · change (ofLp (-a.im)).fst = - (ofLp a.im).fst
    rfl

theorem augmentation_re (a : E) : qR a.re = (qC a).re := by rw [complexifiedAugmentation_apply]; rfl

theorem augmentation_im (a : E) : qR a.im = (qC a).im := by rw [complexifiedAugmentation_apply]; rfl

theorem normalized_incl_proj (p : Proj A ι) (hp : onProj qR p = reference ℝ ι) :
    onProj qC (onProj inclUnit p) = reference ℂ ι := by
  apply Subtype.ext
  ext i j
  change qC (inclUnit (p.val i j)) = (base ι ℂ) i j
  rw [augmentation_incl]
  have he := congrFun (congrFun (congrArg Subtype.val hp) i) j
  change qR (p.val i j) = (base ι ℝ) i j at he
  rw [he]
  rcases i with (i|i) <;> rcases j with (j|j) <;> by_cases h : i=j <;> simp [base,h]

theorem normalized_conjugate_proj (p : Proj E ι) (hp : onProj qC p = reference ℂ ι) :
    onProj qC (onProj conjugateUnit p) = reference ℂ ι := by
  apply Subtype.ext
  ext i j
  change qC (conjugateUnit (p.val i j)) = (base ι ℂ) i j
  rw [augmentation_conjugate]
  have he := congrFun (congrFun (congrArg Subtype.val hp) i) j
  change qC (p.val i j) = (base ι ℂ) i j at he
  rw [he]
  rcases i with (i|i) <;> rcases j with (j|j) <;> by_cases h : i=j <;> simp [base,h]

theorem matrixRe_normalized (p : Proj E ι) (hp : onProj qC p=reference ℂ ι) :
    onMatrix qR (matrixRe p.val) = base ι ℝ := by
  ext i j
  change qR (p.val i j).re = base ι ℝ i j
  rw [augmentation_re]
  have he := congrFun (congrFun (congrArg Subtype.val hp) i) j
  change qC (p.val i j) = base ι ℂ i j at he
  rw [he]
  rcases i with (i|i) <;> rcases j with (j|j) <;> by_cases h : i=j <;> simp [base,h]

theorem matrixIm_normalized (p : Proj E ι) (hp : onProj qC p=reference ℂ ι) :
    onMatrix qR (matrixIm p.val) = 0 := by
  ext i j
  change qR (p.val i j).im = 0
  rw [augmentation_im]
  have he := congrFun (congrFun (congrArg Subtype.val hp) i) j
  change qC (p.val i j) = base ι ℂ i j at he
  rw [he]
  rcases i with (i|i) <;> rcases j with (j|j) <;> by_cases h : i=j <;> simp [base,h]

theorem realProj_normalized (t : I) (p : Proj E ι) (hp : onProj qC p=reference ℂ ι) :
    onProj qR (realProj t p) = reference ℝ (width ι) := by
  apply Subtype.ext
  change onMatrix qR (realProj t p).val = base (width ι) ℝ
  rw [←reindex_skron_reference]
  ext i j
  let a := (WoodProjection.shuffle (ι:=ι)).symm i
  let b := (WoodProjection.shuffle (ι:=ι)).symm j
  change qR (realProjRaw t p a b) = skron (base ι ℝ) (1:Matrix (Fin 3) (Fin 3) ℝ) a b
  have hre := congrFun (congrFun (matrixRe_normalized p hp) a.1) b.1
  have him := congrFun (congrFun (matrixIm_normalized p hp) a.1) b.1
  have hbase := congrFun (congrFun (onBase (ι:=ι) qR) a.1) b.1
  change qR (matrixRe p.val a.1 b.1) = base ι ℝ a.1 b.1 at hre
  change qR (matrixIm p.val a.1 b.1) = 0 at him
  change qR (base ι A a.1 b.1) = base ι ℝ a.1 b.1 at hbase
  simp only [realProjRaw,Matrix.add_apply,skron_apply,map_add,map_smul,hre,him,hbase,smul_zero,add_zero]
  rw [←add_smul]
  congr 1
  change frameP t a.2 b.2 + (1-frameP t) a.2 b.2 = (1:Matrix (Fin 3) (Fin 3) ℝ) a.2 b.2
  simp [Matrix.sub_apply]

end Bost.KTheory.WoodNormalized
