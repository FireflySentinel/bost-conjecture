module

public import Bost.Amenable.HigsonKasparovSpinor

@[expose] public noncomputable section

open scoped InnerProductSpace

namespace Bost.Amenable.HigsonKasparov

variable {m : ℕ}

theorem unitary_column_inner (g : Vec m ≃ₗᵢ[ℂ] Vec m) (j k : Fin m) :
    ⟪col g.toLinearEquiv.toLinearMap j,col g.toLinearEquiv.toLinearMap k⟫_ℂ =
      if j=k then 1 else 0 := by
  change ⟪g (EuclideanSpace.single j 1),g (EuclideanSpace.single k 1)⟫_ℂ = _
  rw [g.inner_map_map]
  exact orthonormal_iff_ite.mp EuclideanSpace.orthonormal_single j k

def fockLinearEquiv (g : Vec m ≃ₗᵢ[ℂ] Vec m) : Fock m ≃ₗ[ℂ] Fock m where
  toLinearMap := lam g.toLinearEquiv.toLinearMap
  invFun := lam g.symm.toLinearEquiv.toLinearMap
  left_inv v := by
    change (lam g.symm.toLinearEquiv.toLinearMap * lam g.toLinearEquiv.toLinearMap) v = v
    rw [← lam_mul]
    have h : g.symm.toLinearEquiv.toLinearMap ∘ₗ g.toLinearEquiv.toLinearMap = LinearMap.id :=
      LinearMap.ext g.symm_apply_apply
    rw [h,lam_id,Module.End.one_apply]
  right_inv v := by
    change (lam g.toLinearEquiv.toLinearMap * lam g.symm.toLinearEquiv.toLinearMap) v = v
    rw [← lam_mul]
    have h : g.toLinearEquiv.toLinearMap ∘ₗ g.symm.toLinearEquiv.toLinearMap = LinearMap.id :=
      LinearMap.ext g.apply_symm_apply
    rw [h,lam_id,Module.End.one_apply]

def fockAction (g : Vec m ≃ₗᵢ[ℂ] Vec m) : Fock m ≃ₗᵢ[ℂ] Fock m :=
  (fockLinearEquiv g).isometryOfInner (inner_lam _ (unitary_column_inner g))

theorem fockAction_apply (g : Vec m ≃ₗᵢ[ℂ] Vec m) (v : Fock m) :
    fockAction g v = lam g.toLinearEquiv.toLinearMap v := rfl

theorem fockAction_clOp (g : Vec m ≃ₗᵢ[ℂ] Vec m) (v : Vec m) (x : Fock m) :
    fockAction g (clOp v x) = clOp (g v) (fockAction g x) :=
  congrArg (fun S : Module.End ℂ (Fock m) => S x) (lam_cl _ (unitary_column_inner g) v)

theorem fockAction_parity (g : Vec m ≃ₗᵢ[ℂ] Vec m) (x : Fock m) :
    fockAction g (spinParity m x) = spinParity m (fockAction g x) :=
  congrArg (fun S : Module.End ℂ (Fock m) => S x) (lam_par g.toLinearEquiv.toLinearMap)

theorem conj_fockAction_clOp (g : Vec m ≃ₗᵢ[ℂ] Vec m) (v : Vec m) :
    (fockAction g).conjStarAlgEquiv (clOp v) = clOp (g v) := by
  apply ContinuousLinearMap.ext
  intro x
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,fockAction_clOp,
    LinearIsometryEquiv.apply_symm_apply]

theorem conj_fockAction_parity (g : Vec m ≃ₗᵢ[ℂ] Vec m) :
    (fockAction g).conjStarAlgEquiv (spinParity m) = spinParity m := by
  apply ContinuousLinearMap.ext
  intro x
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,fockAction_parity,
    LinearIsometryEquiv.apply_symm_apply]

theorem fockAction_one (m : ℕ) : fockAction (1 : Vec m ≃ₗᵢ[ℂ] Vec m) = 1 := by
  apply LinearIsometryEquiv.ext
  intro x
  change lam (LinearMap.id : Vec m →ₗ[ℂ] Vec m) x = x
  rw [lam_id,Module.End.one_apply]

theorem fockAction_mul (g h : Vec m ≃ₗᵢ[ℂ] Vec m) : fockAction (g*h) = fockAction g * fockAction h := by
  apply LinearIsometryEquiv.ext
  intro x
  change lam (g.toLinearEquiv.toLinearMap ∘ₗ h.toLinearEquiv.toLinearMap) x =
    (lam g.toLinearEquiv.toLinearMap * lam h.toLinearEquiv.toLinearMap) x
  rw [lam_mul]

def fockRepresentation (m : ℕ) : (Vec m ≃ₗᵢ[ℂ] Vec m) →* (Fock m ≃ₗᵢ[ℂ] Fock m) where
  toFun := fockAction
  map_one' := fockAction_one m
  map_mul' := fockAction_mul

end Bost.Amenable.HigsonKasparov
