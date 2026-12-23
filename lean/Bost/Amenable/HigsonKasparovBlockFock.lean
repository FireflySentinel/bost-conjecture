module

public import Bost.Amenable.HigsonKasparovBlockCoordinates
public import Bost.Amenable.HigsonKasparovAmbientCoordinates
public import Bost.Amenable.HigsonKasparovCliffordSplit

@[expose] public noncomputable section

open scoped TensorProduct

namespace Bost.Amenable.HigsonKasparov

variable {m n : ℕ}

theorem realSplit_single_left (i : Fin m) :
    realSplit (n:=n) (EuclideanSpace.single (i.castAdd n) (1:ℝ)) =
      (EuclideanSpace.single i 1,0) := by
  rw [← leftCoordinateIncl_single]
  exact realSplit_realJoin _

theorem realSplit_single_right (j : Fin n) :
    realSplit (m:=m) (EuclideanSpace.single (j.natAdd m) (1:ℝ)) =
      (0,EuclideanSpace.single j 1) := by
  apply Prod.ext <;> ext i
  · change EuclideanSpace.single (j.natAdd m) (1:ℝ) (i.castAdd n) = 0
    have h : i.castAdd n ≠ j.natAdd m := by
      intro h
      have hv := congrArg Fin.val h
      change i.val = m+j.val at hv
      have hi := i.isLt
      omega
    simp [EuclideanSpace.single,h]
  · change EuclideanSpace.single (j.natAdd m) (1:ℝ) (i.natAdd m) = EuclideanSpace.single j 1 i
    simp [EuclideanSpace.single,PiLp.single_apply,Fin.natAdd_inj]

theorem complexSplit_realVectorEmbed (x : RealVec (m+n)) :
    complexSplit (realVectorEmbed (m+n) x) =
      (realVectorEmbed m (realSplit x).1,realVectorEmbed n (realSplit x).2) := rfl

theorem complexify_realBlock_left_col (u : RealVec m ≃ₗᵢ[ℝ] RealVec m) (v : RealVec n ≃ₗᵢ[ℝ] RealVec n)
    (i : Fin m) :
    complexSplit (col (complexifyCoordinates (realBlock u v)).toLinearEquiv.toLinearMap (i.castAdd n)) =
      (col (complexifyCoordinates u).toLinearEquiv.toLinearMap i,0) := by
  simp only [col]
  change complexSplit (complexifyCoordinates (realBlock u v) (EuclideanSpace.single (i.castAdd n) 1)) =
    (complexifyCoordinates u (EuclideanSpace.single i 1),0)
  rw [show complexifyCoordinates (realBlock u v) (EuclideanSpace.single (i.castAdd n) 1) = _ from
    complexifyLinear_single (realBlock u v).toLinearEquiv.toLinearMap (i.castAdd n)]
  rw [complexSplit_realVectorEmbed]
  change (realVectorEmbed m (realSplit (realBlock u v (EuclideanSpace.single (i.castAdd n) 1))).1,
    realVectorEmbed n (realSplit (realBlock u v (EuclideanSpace.single (i.castAdd n) 1))).2) = _
  rw [realSplit_realBlock,realSplit_single_left,map_zero,map_zero]
  exact congrArg (fun z : Vec m => (z,(0:Vec n)))
    (complexifyLinear_single u.toLinearEquiv.toLinearMap i).symm

theorem complexify_realBlock_right_col (u : RealVec m ≃ₗᵢ[ℝ] RealVec m) (v : RealVec n ≃ₗᵢ[ℝ] RealVec n)
    (j : Fin n) :
    complexSplit (col (complexifyCoordinates (realBlock u v)).toLinearEquiv.toLinearMap (j.natAdd m)) =
      (0,col (complexifyCoordinates v).toLinearEquiv.toLinearMap j) := by
  simp only [col]
  change complexSplit (complexifyCoordinates (realBlock u v) (EuclideanSpace.single (j.natAdd m) 1)) =
    (0,complexifyCoordinates v (EuclideanSpace.single j 1))
  rw [show complexifyCoordinates (realBlock u v) (EuclideanSpace.single (j.natAdd m) 1) = _ from
    complexifyLinear_single (realBlock u v).toLinearEquiv.toLinearMap (j.natAdd m)]
  rw [complexSplit_realVectorEmbed]
  change (realVectorEmbed m (realSplit (realBlock u v (EuclideanSpace.single (j.natAdd m) 1))).1,
    realVectorEmbed n (realSplit (realBlock u v (EuclideanSpace.single (j.natAdd m) 1))).2) = _
  rw [realSplit_realBlock,realSplit_single_right,map_zero,map_zero]
  exact congrArg (fun z : Vec n => ((0:Vec m),z))
    (complexifyLinear_single v.toLinearEquiv.toLinearMap j).symm

theorem fockIndexJoin_empty (m n : ℕ) : fockIndexJoin m n (∅,∅) = ∅ := by
  ext j
  obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective j
  rcases i with i | i
  · rw [finSumFinEquiv_apply_left,fockIndexJoin_mem_left]; simp
  · rw [finSumFinEquiv_apply_right,fockIndexJoin_mem_right]; simp

theorem lamV_realBlock_basis (u : RealVec m ≃ₗᵢ[ℝ] RealVec m) (v : RealVec n ≃ₗᵢ[ℝ] RealVec n)
    (I : Finset (Fin m)) (J : Finset (Fin n)) :
    lamV (complexifyCoordinates (realBlock u v)).toLinearEquiv.toLinearMap (fockIndexJoin m n (I,J)) =
      fockJoin m n (lamV (complexifyCoordinates u).toLinearEquiv.toLinearMap I ⊗ₜ[ℂ]
        lamV (complexifyCoordinates v).toLinearEquiv.toLinearMap J) := by
  let a := (complexifyCoordinates u).toLinearEquiv.toLinearMap
  let b := (complexifyCoordinates v).toLinearEquiv.toLinearMap
  let c := (complexifyCoordinates (realBlock u v)).toLinearEquiv.toLinearMap
  change lamV c (fockIndexJoin m n (I,J)) = fockJoin m n (lamV a I ⊗ₜ[ℂ] lamV b J)
  induction I using Finset.induction_on_min with
  | empty =>
    induction J using Finset.induction_on_min with
    | empty =>
      rw [lamV_empty,lamV_empty,fockIndexJoin_empty,lamV_empty,fockJoin_apply,fockIndexJoin_empty]
    | insert j J hj ih =>
      have hmin : ∀ k ∈ fockIndexJoin m n (∅,J), j.natAdd m < k := by
        intro k hk
        obtain ⟨k,rfl⟩ := finSumFinEquiv.surjective k
        rcases k with k | k
        · rw [finSumFinEquiv_apply_left,fockIndexJoin_mem_left] at hk
          exact (Finset.notMem_empty _ hk).elim
        · rw [finSumFinEquiv_apply_right,fockIndexJoin_mem_right] at hk
          rw [finSumFinEquiv_apply_right,Fin.natAdd_lt_natAdd_iff]
          exact hj k hk
      rw [fockIndexJoin_insert_right,lamV_insert _ hmin,lamV_insert _ hj,ih]
      have hcol := complexify_realBlock_right_col u v j
      change complexSplit (col c (j.natAdd m)) = (0,col b j) at hcol
      change createVectorOp (col c (j.natAdd m)) (fockJoin m n (lamV a ∅ ⊗ₜ[ℂ] lamV b J)) = _
      rw [fockJoin_createVector_right _ (congrArg Prod.fst hcol),congrArg Prod.snd hcol,lamV_empty]
      change fockJoin m n (par m (eK ∅) ⊗ₜ[ℂ] createVectorOp (col b j) (lamV b J)) =
        fockJoin m n (eK ∅ ⊗ₜ[ℂ] crv (col b j) (lamV b J))
      rw [par_eK,Finset.card_empty,pow_zero,one_smul]
      rfl
  | insert i I hi ih =>
    have hmin : ∀ k ∈ fockIndexJoin m n (I,J), i.castAdd n < k := by
      intro k hk
      obtain ⟨k,rfl⟩ := finSumFinEquiv.surjective k
      rcases k with k | k
      · rw [finSumFinEquiv_apply_left,fockIndexJoin_mem_left] at hk
        rw [finSumFinEquiv_apply_left]
        exact hi k hk
      · rw [finSumFinEquiv_apply_right]
        change i.val < m+k.val
        have ht := i.isLt
        omega
    rw [fockIndexJoin_insert_left,lamV_insert _ hmin,lamV_insert _ hi,ih]
    have hcol := complexify_realBlock_left_col u v i
    change complexSplit (col c (i.castAdd n)) = (col a i,0) at hcol
    change createVectorOp (col c (i.castAdd n)) (fockJoin m n (lamV a I ⊗ₜ[ℂ] lamV b J)) = _
    rw [fockJoin_createVector_left _ (congrArg Prod.snd hcol),congrArg Prod.fst hcol]
    rfl

theorem fockAction_realBlock (u : RealVec m ≃ₗᵢ[ℝ] RealVec m) (v : RealVec n ≃ₗᵢ[ℝ] RealVec n) :
    (fockJoin m n).trans (fockAction (complexifyCoordinates (realBlock u v))) =
      (TensorProduct.congrIsometry (fockAction (complexifyCoordinates u)) (fockAction (complexifyCoordinates v))).trans
        (fockJoin m n) := by
  let S := ((fockJoin m n).trans (fockAction (complexifyCoordinates (realBlock u v)))).toContinuousLinearMap
  let T := ((TensorProduct.congrIsometry (fockAction (complexifyCoordinates u)) (fockAction (complexifyCoordinates v))).trans
    (fockJoin m n)).toContinuousLinearMap
  suffices S = T from LinearIsometryEquiv.ext fun x =>
    congrArg (fun L : (Fock m ⊗[ℂ] Fock n) →L[ℂ] Fock (m+n) => L x) this
  apply fockTensor_ext
  intro I J
  change fockAction (complexifyCoordinates (realBlock u v)) (fockJoin m n (eK I ⊗ₜ[ℂ] eK J)) =
    fockJoin m n ((fockAction (complexifyCoordinates u) (eK I)) ⊗ₜ[ℂ]
      (fockAction (complexifyCoordinates v) (eK J)))
  simp only [fockJoin_apply,fockAction_apply,lam_eK]
  exact lamV_realBlock_basis u v I J

end Bost.Amenable.HigsonKasparov
