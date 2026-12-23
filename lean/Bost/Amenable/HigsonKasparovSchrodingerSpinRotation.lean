module

public import Bost.Amenable.HigsonKasparovSchrodingerFermion

@[expose] public noncomputable section

open Set Filter
open scoped InnerProductSpace ContDiff

namespace Bost.Amenable.HigsonKasparov.Schrodinger

open FockSpace (drop)

variable {m : ℕ}

variable (U : RealVec m ≃ₗᵢ[ℝ] RealVec m)

def cplxReal (m : ℕ) : RealVec m →ₗ[ℝ] Vec m where
  toFun := cplx
  map_add' := cplx_add
  map_smul' c a := by rw [cplx_smul,RingHom.id_apply,Complex.coe_smul]

def complexLinear : Vec m →ₗ[ℂ] Vec m :=
  (EuclideanSpace.basisFun (Fin m) ℂ).toBasis.constr ℂ fun a => cplx (U (unit a))

theorem complexLinear_cplx (w : RealVec m) : complexLinear U (cplx w)=cplx (U w) := by
  have h : (complexLinear U).restrictScalars ℝ ∘ₗ cplxReal m=
      cplxReal m ∘ₗ U.toLinearEquiv.toLinearMap := by
    refine (EuclideanSpace.basisFun (Fin m) ℝ).toBasis.ext fun a => ?_
    have hb : (EuclideanSpace.basisFun (Fin m) ℝ).toBasis a=unit a := by
      rw [OrthonormalBasis.coe_toBasis,EuclideanSpace.basisFun_apply]
      rfl
    have hc : cplx (unit a)=(EuclideanSpace.basisFun (Fin m) ℂ).toBasis a := by
      rw [cplx_unit,OrthonormalBasis.coe_toBasis,EuclideanSpace.basisFun_apply]
    rw [hb]
    change complexLinear U (cplx (unit a))=cplx (U (unit a))
    rw [hc,complexLinear,Module.Basis.constr_basis]
  exact LinearMap.congr_fun h w

theorem fermionVector_rotate : ∀ {l : ℕ} (v : Fin l → RealVec m),
    fermionVector (U ∘ v)=lam (complexLinear U) (fermionVector v)
  | 0,_ => by
    rw [fermionVector,fermionVector,lam_eK,lamV_empty]
  | l+1,v => by
    have ht : Fin.tail (U ∘ v)=U ∘ Fin.tail v := rfl
    rw [fermionVector_succ,ht,fermionVector_rotate (Fin.tail v),fermionVector_succ v]
    have h := congrArg (fun T : Module.End ℂ (Bost.Amenable.Fock m) =>
      T (fermionVector (Fin.tail v))) (lam_crv (complexLinear U) (cplx (v 0)))
    rw [complexLinear_cplx] at h
    exact h.symm

end Bost.Amenable.HigsonKasparov.Schrodinger
