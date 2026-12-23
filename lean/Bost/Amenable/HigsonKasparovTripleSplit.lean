module

public import Bost.Amenable.HigsonKasparovBlockFock
public import Bost.Amenable.HigsonKasparovAffineFunctor

@[expose] public noncomputable section

open scoped TensorProduct

namespace Bost.Amenable.HigsonKasparov

variable {m n k : ℕ}

def fockCast {a b : ℕ} (h : a = b) : Fock a ≃ₗᵢ[ℂ] Fock b := by
  subst b
  exact LinearIsometryEquiv.refl ℂ _

theorem fockCast_basis {a b : ℕ} (h : a = b) (I : Finset (Fin a)) :
    fockCast h (eK I) = eK (I.map (finCongr h).toEmbedding) := by
  subst b
  simp [fockCast]

theorem fockIndexJoin_assoc (U : Finset (Fin m)) (V : Finset (Fin n)) (W : Finset (Fin k)) :
    (fockIndexJoin (m+n) k (fockIndexJoin m n (U,V),W)).map (finCongr (Nat.add_assoc m n k)).toEmbedding =
      fockIndexJoin m (n+k) (U,fockIndexJoin n k (V,W)) := by
  ext i
  obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective i
  rcases j with j | j
  · have h : (finCongr (Nat.add_assoc m n k)).symm (j.castAdd (n+k)) = (j.castAdd n).castAdd k :=
      Fin.ext rfl
    rw [finSumFinEquiv_apply_left,Finset.mem_map_equiv,h,fockIndexJoin_mem_left,fockIndexJoin_mem_left,
      fockIndexJoin_mem_left]
  · obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective j
    rcases j with j | j
    · have h : (finCongr (Nat.add_assoc m n k)).symm ((j.castAdd k).natAdd m) = (j.natAdd m).castAdd k :=
        Fin.ext rfl
      rw [finSumFinEquiv_apply_right,finSumFinEquiv_apply_left,Finset.mem_map_equiv,h,fockIndexJoin_mem_left,
        fockIndexJoin_mem_right,fockIndexJoin_mem_right,fockIndexJoin_mem_left]
    · have h : (finCongr (Nat.add_assoc m n k)).symm ((j.natAdd n).natAdd m) = j.natAdd (m+n) := by
        apply Fin.ext
        change m+(n+j.val) = m+n+j.val
        omega
      rw [finSumFinEquiv_apply_right,finSumFinEquiv_apply_right,Finset.mem_map_equiv,h,fockIndexJoin_mem_right,
        fockIndexJoin_mem_right,fockIndexJoin_mem_right]

theorem fockJoin_assoc_basis (U : Finset (Fin m)) (V : Finset (Fin n)) (W : Finset (Fin k)) :
    fockCast (Nat.add_assoc m n k) (fockJoin (m+n) k (fockJoin m n (eK U ⊗ₜ[ℂ] eK V) ⊗ₜ[ℂ] eK W)) =
      fockJoin m (n+k) (eK U ⊗ₜ[ℂ] fockJoin n k (eK V ⊗ₜ[ℂ] eK W)) := by
  simp only [fockJoin_apply,fockCast_basis,fockIndexJoin_assoc]

theorem fockJoin_assoc (m n k : ℕ) :
    ((TensorProduct.congr (fockJoin m n).toLinearEquiv (LinearEquiv.refl ℂ (Fock k))).trans
      (fockJoin (m+n) k).toLinearEquiv).trans (fockCast (Nat.add_assoc m n k)).toLinearEquiv =
      ((TensorProduct.assoc ℂ (Fock m) (Fock n) (Fock k)).trans
        (TensorProduct.congr (LinearEquiv.refl ℂ (Fock m)) (fockJoin n k).toLinearEquiv)).trans (fockJoin m (n+k)).toLinearEquiv := by
  apply LinearEquiv.toLinearMap_injective
  apply (((EuclideanSpace.basisFun (Finset (Fin m)) ℂ).toBasis.tensorProduct
    (EuclideanSpace.basisFun (Finset (Fin n)) ℂ).toBasis).tensorProduct
    (EuclideanSpace.basisFun (Finset (Fin k)) ℂ).toBasis).ext
  rintro ⟨⟨U,V⟩,W⟩
  simp only [Module.Basis.tensorProduct_apply,OrthonormalBasis.coe_toBasis,EuclideanSpace.basisFun_apply]
  change fockCast (Nat.add_assoc m n k) (fockJoin (m+n) k (fockJoin m n (eK U ⊗ₜ[ℂ] eK V) ⊗ₜ[ℂ] eK W)) =
    fockJoin m (n+k) (eK U ⊗ₜ[ℂ] fockJoin n k (eK V ⊗ₜ[ℂ] eK W))
  exact fockJoin_assoc_basis U V W

theorem fockJoin_assoc_apply (x : Fock m) (y : Fock n) (z : Fock k) :
    fockCast (Nat.add_assoc m n k) (fockJoin (m+n) k (fockJoin m n (x ⊗ₜ[ℂ] y) ⊗ₜ[ℂ] z)) =
      fockJoin m (n+k) (x ⊗ₜ[ℂ] fockJoin n k (y ⊗ₜ[ℂ] z)) :=
  congrArg (fun e : ((Fock m ⊗[ℂ] Fock n) ⊗[ℂ] Fock k) ≃ₗ[ℂ] Fock (m+(n+k)) =>
    e ((x ⊗ₜ[ℂ] y) ⊗ₜ[ℂ] z)) (fockJoin_assoc m n k)

end Bost.Amenable.HigsonKasparov
