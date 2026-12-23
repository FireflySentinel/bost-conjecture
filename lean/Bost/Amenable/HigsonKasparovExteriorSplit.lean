module

public import Bost.Amenable.HigsonKasparovSplit

@[expose] public noncomputable section

open scoped TensorProduct InnerProductSpace

namespace Bost.Amenable.HigsonKasparov

variable {m n : ℕ} (U : Finset (Fin m)) (V : Finset (Fin n))

theorem fockIndexJoin_mem_left (i : Fin m) : i.castAdd n ∈ fockIndexJoin m n (U,V) ↔ i ∈ U := by
  simp [fockIndexJoin,Equiv.finsetCongr_apply,Finset.mem_map_equiv]

theorem fockIndexJoin_mem_right (j : Fin n) : j.natAdd m ∈ fockIndexJoin m n (U,V) ↔ j ∈ V := by
  simp [fockIndexJoin,Equiv.finsetCongr_apply,Finset.mem_map_equiv]

theorem fockIndexJoin_card : (fockIndexJoin m n (U,V)).card = U.card+V.card := by
  simp [fockIndexJoin,Equiv.finsetCongr_apply,Finset.card_disjSum]

theorem fockIndexJoin_insert_left (i : Fin m) :
    fockIndexJoin m n (insert i U,V) = insert (i.castAdd n) (fockIndexJoin m n (U,V)) := by
  ext k
  obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective k
  rcases j with j | j
  · simp only [finSumFinEquiv_apply_left,fockIndexJoin_mem_left,Finset.mem_insert]
    exact or_congr (Fin.castAdd_injective m n).eq_iff.symm Iff.rfl
  · rw [finSumFinEquiv_apply_right,fockIndexJoin_mem_right,Finset.mem_insert,fockIndexJoin_mem_right]
    have h : j.natAdd m ≠ i.castAdd n := by
      intro he
      have hv := congrArg Fin.val he
      change m+j.val = i.val at hv
      have hlt := i.isLt
      omega
    simp [h]

theorem fockIndexJoin_insert_right (i : Fin n) :
    fockIndexJoin m n (U,insert i V) = insert (i.natAdd m) (fockIndexJoin m n (U,V)) := by
  ext k
  obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective k
  rcases j with j | j
  · rw [finSumFinEquiv_apply_left,fockIndexJoin_mem_left,Finset.mem_insert,fockIndexJoin_mem_left]
    have h : j.castAdd n ≠ i.natAdd m := by
      intro he
      have hv := congrArg Fin.val he
      change j.val = m+i.val at hv
      have hlt := j.isLt
      omega
    simp [h]
  · simp only [finSumFinEquiv_apply_right,fockIndexJoin_mem_right,Finset.mem_insert]
    exact or_congr (Fin.natAdd_inj m).symm Iff.rfl

theorem sgn_fockIndexJoin_left (i : Fin m) : sgn (fockIndexJoin m n (U,V)) (i.castAdd n) = sgn U i := by
  have h : ((fockIndexJoin m n (U,V)).filter (· < i.castAdd n)) =
      fockIndexJoin m n (U.filter (· < i),∅) := by
    ext k
    obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective k
    rcases j with j | j
    · rw [finSumFinEquiv_apply_left,Finset.mem_filter,fockIndexJoin_mem_left,fockIndexJoin_mem_left,Finset.mem_filter]
      rfl
    · rw [finSumFinEquiv_apply_right,Finset.mem_filter,fockIndexJoin_mem_right,fockIndexJoin_mem_right]
      have hn : ¬ j.natAdd m < i.castAdd n := by
        change ¬ m+j.val < i.val
        have hi := i.isLt
        omega
      simp [hn]
  rw [sgn,sgn,h,fockIndexJoin_card,Finset.card_empty,add_zero]

theorem sgn_fockIndexJoin_right (i : Fin n) :
    sgn (fockIndexJoin m n (U,V)) (i.natAdd m) = (-1:ℂ)^U.card * sgn V i := by
  have h : ((fockIndexJoin m n (U,V)).filter (· < i.natAdd m)) =
      fockIndexJoin m n (U,V.filter (· < i)) := by
    ext k
    obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective k
    rcases j with j | j
    · rw [finSumFinEquiv_apply_left,Finset.mem_filter,fockIndexJoin_mem_left,fockIndexJoin_mem_left]
      have hj : j.castAdd n < i.natAdd m := by
        change j.val < m+i.val
        have hlt := j.isLt
        omega
      simp [hj]
    · rw [finSumFinEquiv_apply_right,Finset.mem_filter,fockIndexJoin_mem_right,fockIndexJoin_mem_right,Finset.mem_filter]
      exact and_congr_right (fun _ => by change (m+j.val < m+i.val) ↔ j.val < i.val; omega)
  rw [sgn,sgn,h,fockIndexJoin_card,pow_add]

theorem fockJoin_cr_basis_left (i : Fin m) :
    cr (i.castAdd n) (fockJoin m n (eK U ⊗ₜ[ℂ] eK V)) =
    fockJoin m n (cr i (eK U) ⊗ₜ[ℂ] eK V) := by
  simp only [fockJoin_apply,cr_eK,fockIndexJoin_mem_left,sgn_fockIndexJoin_left]
  split_ifs
  · rw [TensorProduct.zero_tmul,map_zero]
  · rw [← fockIndexJoin_insert_left,← TensorProduct.smul_tmul',map_smul,fockJoin_apply]

theorem fockJoin_cr_basis_right (i : Fin n) :
    cr (i.natAdd m) (fockJoin m n (eK U ⊗ₜ[ℂ] eK V)) =
    fockJoin m n (par m (eK U) ⊗ₜ[ℂ] cr i (eK V)) := by
  simp only [fockJoin_apply,cr_eK,fockIndexJoin_mem_right,sgn_fockIndexJoin_right,par_eK]
  split_ifs
  · rw [TensorProduct.tmul_zero,map_zero]
  · rw [← fockIndexJoin_insert_right,TensorProduct.smul_tmul_smul,map_smul,fockJoin_apply]

theorem fockJoin_par_basis :
    par (m+n) (fockJoin m n (eK U ⊗ₜ[ℂ] eK V)) =
    fockJoin m n (par m (eK U) ⊗ₜ[ℂ] par n (eK V)) := by
  simp only [fockJoin_apply,par_eK,fockIndexJoin_card,pow_add,TensorProduct.smul_tmul_smul,map_smul]

theorem fockTensor_ext {r : ℕ} {S T : (Fock m ⊗[ℂ] Fock n) →L[ℂ] Fock r}
    (h : ∀ (I : Finset (Fin m)) (J : Finset (Fin n)), S (eK I ⊗ₜ[ℂ] eK J) = T (eK I ⊗ₜ[ℂ] eK J)) :
    S = T := by
  apply ContinuousLinearMap.coe_injective
  apply ((EuclideanSpace.basisFun _ ℂ).tensorProduct (EuclideanSpace.basisFun _ ℂ)).toBasis.ext
  rintro ⟨I,J⟩
  simp only [OrthonormalBasis.coe_toBasis,OrthonormalBasis.tensorProduct_apply,EuclideanSpace.basisFun_apply]
  change S (eK I ⊗ₜ[ℂ] eK J) = T (eK I ⊗ₜ[ℂ] eK J)
  exact h I J

def createOp (i : Fin m) : SpinOps m := LinearMap.toContinuousLinearMap (cr i)

def annihilateOp (i : Fin m) : SpinOps m := LinearMap.toContinuousLinearMap (an i)

theorem adjoint_createOp (i : Fin m) : star (createOp i) = annihilateOp i := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_right ℂ
  intro y
  rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_left]
  change _ = ⟪an i x,y⟫_ℂ
  rw [an_eq_adjoint, LinearMap.adjoint_inner_left]
  rfl

theorem spinConjugate_eq {A : SplitSpinOps m n} {B : SpinOps (m+n)}
    (h : B.comp (fockJoin m n).toContinuousLinearMap = (fockJoin m n).toContinuousLinearMap.comp A) :
    splitSpinHom m n A = B := by
  apply ContinuousLinearMap.ext
  intro x
  obtain ⟨y,rfl⟩ := (fockJoin m n).surjective x
  change ((fockJoin m n).conjStarAlgEquiv A) (fockJoin m n y) = B (fockJoin m n y)
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,LinearIsometryEquiv.symm_apply_apply]
  exact (congrArg (fun T : (Fock m ⊗[ℂ] Fock n) →L[ℂ] Fock (m+n) => T y) h).symm

theorem splitSpinHom_create_left (i : Fin m) :
    splitSpinHom m n (firstTensor (Fock m) (Fock n) (createOp i)) = createOp (i.castAdd n) := by
  apply spinConjugate_eq
  apply fockTensor_ext
  exact fun I J => fockJoin_cr_basis_left I J i

theorem splitSpinHom_create_right (j : Fin n) :
    splitSpinHom m n (firstTensor (Fock m) (Fock n) (spinParity m) *
      secondTensor (Fock m) (Fock n) (createOp j)) = createOp (j.natAdd m) := by
  apply spinConjugate_eq
  apply fockTensor_ext
  exact fun I J => fockJoin_cr_basis_right I J j

theorem splitSpinHom_annihilate_left (i : Fin m) :
    splitSpinHom m n (firstTensor (Fock m) (Fock n) (annihilateOp i)) = annihilateOp (i.castAdd n) := by
  rw [← adjoint_createOp i,map_star,map_star,splitSpinHom_create_left,adjoint_createOp]

theorem splitSpinHom_annihilate_right (j : Fin n) :
    splitSpinHom m n (firstTensor (Fock m) (Fock n) (spinParity m) *
      secondTensor (Fock m) (Fock n) (annihilateOp j)) = annihilateOp (j.natAdd m) := by
  have h := congrArg star (splitSpinHom_create_right (m:=m) j)
  rw [← map_star,star_mul,← map_star,← map_star,star_spinParity,adjoint_createOp,
    (tensorHoms_commute (Fock m) (Fock n) (spinParity m) (annihilateOp j)).eq,adjoint_createOp] at h
  exact h

theorem splitSpinHom_parity (m n : ℕ) :
    splitSpinHom m n (firstTensor (Fock m) (Fock n) (spinParity m) *
      secondTensor (Fock m) (Fock n) (spinParity n)) = spinParity (m+n) := by
  apply spinConjugate_eq
  apply fockTensor_ext
  exact fun I J => fockJoin_par_basis I J

end Bost.Amenable.HigsonKasparov
