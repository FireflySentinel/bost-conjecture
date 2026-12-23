module

public import Bost.Amenable.HigsonKasparovExteriorSplit

@[expose] public noncomputable section

open scoped TensorProduct

namespace Bost.Amenable.HigsonKasparov

variable {m n : ℕ}

theorem clOp_coordinate_sum (v : Vec m) :
    clOp v = ∑ i, (v i • createOp i + (starRingEnd ℂ) (v i) • annihilateOp i) := by
  unfold clOp cl
  rw [crv_apply,anv,map_add,map_sum,map_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,map_smul]
  rfl

def complexSplit (v : Vec (m+n)) : Vec m × Vec n :=
  (WithLp.toLp 2 (fun i => v (i.castAdd n)),WithLp.toLp 2 (fun j => v (j.natAdd m)))

def createVectorOp (v : Vec m) : SpinOps m := LinearMap.toContinuousLinearMap (crv v)

theorem createVectorOp_coordinate_sum (v : Vec m) : createVectorOp v = ∑ i, v i • createOp i := by
  rw [createVectorOp,crv_apply,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul]
  rfl

theorem createVectorOp_zero (m : ℕ) : createVectorOp (0 : Vec m) = 0 := by
  rw [createVectorOp,map_zero,map_zero]

theorem splitSpinHom_createVector (v : Vec (m+n)) :
    splitSpinHom m n (firstTensor (Fock m) (Fock n) (createVectorOp (complexSplit v).1) +
      firstTensor (Fock m) (Fock n) (spinParity m) *
        secondTensor (Fock m) (Fock n) (createVectorOp (complexSplit v).2)) = createVectorOp v := by
  rw [createVectorOp_coordinate_sum,createVectorOp_coordinate_sum,createVectorOp_coordinate_sum,Fin.sum_univ_add]
  simp only [map_add,map_sum,Finset.mul_sum]
  apply congrArg₂ (· + ·)
  · apply Finset.sum_congr rfl
    intro i _
    simp only [complexSplit,PiLp.toLp_apply,map_smul,splitSpinHom_create_left]
  · apply Finset.sum_congr rfl
    intro j _
    simp only [complexSplit,PiLp.toLp_apply,map_smul,mul_smul_comm,splitSpinHom_create_right]

theorem fockJoin_createVector_left (v : Vec (m+n)) (h : (complexSplit (m:=m) (n:=n) v).2 = 0)
    (x : Fock m) (y : Fock n) :
    createVectorOp v (fockJoin m n (x ⊗ₜ[ℂ] y)) =
      fockJoin m n (createVectorOp (complexSplit v).1 x ⊗ₜ[ℂ] y) := by
  have hv := splitSpinHom_createVector (m:=m) (n:=n) v
  rw [h,createVectorOp_zero,map_zero,mul_zero,add_zero] at hv
  have he := congrArg (fun T : SpinOps (m+n) => T (fockJoin m n (x ⊗ₜ[ℂ] y))) hv
  change (fockJoin m n).conjStarAlgEquiv (firstTensor (Fock m) (Fock n)
    (createVectorOp (complexSplit v).1)) (fockJoin m n (x ⊗ₜ[ℂ] y)) = _ at he
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,LinearIsometryEquiv.symm_apply_apply,firstTensor_apply] at he
  exact he.symm

theorem fockJoin_createVector_right (v : Vec (m+n)) (h : (complexSplit (m:=m) (n:=n) v).1 = 0)
    (x : Fock m) (y : Fock n) :
    createVectorOp v (fockJoin m n (x ⊗ₜ[ℂ] y)) =
      fockJoin m n (spinParity m x ⊗ₜ[ℂ] createVectorOp (complexSplit v).2 y) := by
  have hv := splitSpinHom_createVector (m:=m) (n:=n) v
  rw [h,createVectorOp_zero,map_zero,zero_add] at hv
  have he := congrArg (fun T : SpinOps (m+n) => T (fockJoin m n (x ⊗ₜ[ℂ] y))) hv
  change (fockJoin m n).conjStarAlgEquiv (firstTensor (Fock m) (Fock n) (spinParity m) *
    secondTensor (Fock m) (Fock n) (createVectorOp (complexSplit v).2)) (fockJoin m n (x ⊗ₜ[ℂ] y)) = _ at he
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,LinearIsometryEquiv.symm_apply_apply,
    mul_apply_eq_comp,secondTensor_apply,firstTensor_apply] at he
  exact he.symm

theorem splitSpinHom_clOp (v : Vec (m+n)) :
    splitSpinHom m n (firstTensor (Fock m) (Fock n) (clOp (complexSplit v).1) +
      firstTensor (Fock m) (Fock n) (spinParity m) * secondTensor (Fock m) (Fock n) (clOp (complexSplit v).2)) =
        clOp v := by
  rw [clOp_coordinate_sum,clOp_coordinate_sum,clOp_coordinate_sum,Fin.sum_univ_add]
  simp only [map_add,map_sum,Finset.mul_sum]
  apply congrArg₂ (· + ·)
  · apply Finset.sum_congr rfl
    intro i _
    simp only [complexSplit,PiLp.toLp_apply,map_smul,splitSpinHom_create_left,splitSpinHom_annihilate_left]
  · apply Finset.sum_congr rfl
    intro j _
    simp only [complexSplit,PiLp.toLp_apply,map_add,map_smul,mul_add,mul_smul_comm,
      splitSpinHom_create_right,splitSpinHom_annihilate_right]

theorem complexPosition_split (v w : RealVec (m+n)) :
    complexSplit (complexPosition v w) =
      (complexPosition (realSplit v).1 (realSplit w).1,complexPosition (realSplit v).2 (realSplit w).2) := rfl

theorem splitSpinHom_bottOp (x : StageSpace (m+n)) :
    splitSpinHom m n (firstTensor (Fock m) (Fock n) (clOp
        (complexPosition (realSplit x.2.1).1 (realSplit x.2.2).1)) +
      firstTensor (Fock m) (Fock n) (spinParity m) *
        secondTensor (Fock m) (Fock n) (bottOp (splitStageCoordinates m n x).1)) = bottOp x := by
  let A := firstTensor (Fock m) (Fock n)
  let B := secondTensor (Fock m) (Fock n)
  let C := splitSpinHom m n
  have h1 : C (A (spinParity m) * B (spinParity n)) = spinParity (m+n) := splitSpinHom_parity m n
  have h2 := splitSpinHom_clOp (m:=m) (n:=n) (complexPosition x.2.1 x.2.2)
  rw [complexPosition_split,map_add] at h2
  change C (A (clOp (complexPosition (realSplit x.2.1).1 (realSplit x.2.2).1)) +
    A (spinParity m) * B ((x.1 : ℂ) • spinParity n +
      clOp (complexPosition (realSplit x.2.1).2 (realSplit x.2.2).2))) =
    (x.1 : ℂ) • spinParity (m+n) + clOp (complexPosition x.2.1 x.2.2)
  rw [map_add B,map_smul,mul_add,mul_smul_comm,map_add C,map_add C,map_smul,h1,← h2]
  abel

end Bost.Amenable.HigsonKasparov
