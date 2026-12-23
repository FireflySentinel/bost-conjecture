module

public import Bost.Amenable.HigsonKasparovCovariance

@[expose] public noncomputable section

open scoped InnerProductSpace

namespace Bost.Amenable.HigsonKasparov

variable {m : ℕ}

def realVectorEmbed (m : ℕ) : RealVec m →ₗ[ℝ] Vec m where
  toFun x := WithLp.toLp 2 (fun i => (x i : ℂ))
  map_add' x y := by
    ext j
    exact Complex.ofReal_add (x j) (y j)
  map_smul' r x := by
    ext j
    change ((r*x j : ℝ):ℂ) = r • (x j : ℂ)
    exact (Complex.ofReal_mul r (x j)).trans (RCLike.real_smul_ofReal (K:=ℂ) r (x j)).symm

theorem realVectorEmbed_apply (x : RealVec m) (i : Fin m) : realVectorEmbed m x i = (x i : ℂ) := rfl

theorem realVectorEmbed_single (i : Fin m) :
    realVectorEmbed m (EuclideanSpace.single i (1:ℝ)) = EuclideanSpace.single i (1:ℂ) := by
  ext j
  rw [realVectorEmbed_apply]
  simp only [EuclideanSpace.single,PiLp.single_apply]
  split_ifs <;> simp

theorem inner_realVectorEmbed (x y : RealVec m) :
    ⟪realVectorEmbed m x,realVectorEmbed m y⟫_ℂ = (⟪x,y⟫_ℝ : ℂ) := by
  simp only [PiLp.inner_apply,RCLike.inner_apply,realVectorEmbed_apply,Complex.conj_ofReal,
    ← Complex.ofReal_mul,Complex.ofReal_sum]
  rfl

def complexifyLinear (g : RealVec m →ₗ[ℝ] RealVec m) : Vec m →ₗ[ℂ] Vec m :=
  (EuclideanSpace.basisFun (Fin m) ℂ).toBasis.constr ℂ
    (fun j => realVectorEmbed m (g (EuclideanSpace.single j (1:ℝ))))

theorem coordinateBasis_single (i : Fin m) :
    (EuclideanSpace.basisFun (Fin m) ℂ).toBasis i = EuclideanSpace.single i (1:ℂ) :=
  EuclideanSpace.basisFun_apply (Fin m) ℂ i

theorem complexifyLinear_single (g : RealVec m →ₗ[ℝ] RealVec m) (i : Fin m) :
    complexifyLinear g (EuclideanSpace.single i (1:ℂ)) =
      realVectorEmbed m (g (EuclideanSpace.single i (1:ℝ))) := by
  rw [← coordinateBasis_single i,complexifyLinear,Module.Basis.constr_basis]

theorem complexifyLinear_realVectorEmbed (g : RealVec m →ₗ[ℝ] RealVec m) (x : RealVec m) :
    complexifyLinear g (realVectorEmbed m x) = realVectorEmbed m (g x) := by
  have hx : ∑ i : Fin m, x i • EuclideanSpace.single i (1:ℝ) = x := by
    simpa only [EuclideanSpace.basisFun_repr,EuclideanSpace.basisFun_apply] using
      (EuclideanSpace.basisFun (Fin m) ℝ).sum_repr x
  conv_lhs => rw [← hx]
  conv_rhs => rw [← hx]
  simp only [map_sum,map_smul,realVectorEmbed_single,RCLike.real_smul_eq_coe_smul (K:=ℂ),
    complexifyLinear_single]

theorem complexPosition_eq_embed (v w : RealVec m) :
    complexPosition v w = realVectorEmbed m w + Complex.I • realVectorEmbed m v := by
  ext j
  change Complex.mk (w j) (v j) = (w j : ℂ) + Complex.I * (v j : ℂ)
  apply Complex.ext <;> simp

theorem complexifyLinear_position (g : RealVec m →ₗ[ℝ] RealVec m) (v w : RealVec m) :
    complexifyLinear g (complexPosition v w) = complexPosition (g v) (g w) := by
  rw [complexPosition_eq_embed,complexPosition_eq_embed,map_add,map_smul,
    complexifyLinear_realVectorEmbed,complexifyLinear_realVectorEmbed]

theorem complexifyLinear_comp (g h : RealVec m →ₗ[ℝ] RealVec m) :
    complexifyLinear (g ∘ₗ h) = complexifyLinear g ∘ₗ complexifyLinear h := by
  apply (EuclideanSpace.basisFun (Fin m) ℂ).toBasis.ext
  intro i
  rw [coordinateBasis_single,LinearMap.comp_apply,complexifyLinear_single,complexifyLinear_single,
    complexifyLinear_realVectorEmbed]
  rfl

theorem complexifyLinear_id (m : ℕ) : complexifyLinear (LinearMap.id : RealVec m →ₗ[ℝ] RealVec m) =
    LinearMap.id := by
  apply (EuclideanSpace.basisFun (Fin m) ℂ).toBasis.ext
  intro i
  rw [coordinateBasis_single,complexifyLinear_single,LinearMap.id_apply,LinearMap.id_apply,realVectorEmbed_single]

def complexifyLinearEquiv (g : RealVec m ≃ₗᵢ[ℝ] RealVec m) : Vec m ≃ₗ[ℂ] Vec m where
  toLinearMap := complexifyLinear g.toLinearEquiv.toLinearMap
  invFun := complexifyLinear g.symm.toLinearEquiv.toLinearMap
  left_inv x := by
    change (complexifyLinear g.symm.toLinearEquiv.toLinearMap ∘ₗ complexifyLinear g.toLinearEquiv.toLinearMap) x = x
    rw [← complexifyLinear_comp,show g.symm.toLinearEquiv.toLinearMap ∘ₗ g.toLinearEquiv.toLinearMap =
      LinearMap.id from LinearMap.ext g.symm_apply_apply,complexifyLinear_id,LinearMap.id_apply]
  right_inv x := by
    change (complexifyLinear g.toLinearEquiv.toLinearMap ∘ₗ complexifyLinear g.symm.toLinearEquiv.toLinearMap) x = x
    rw [← complexifyLinear_comp,show g.toLinearEquiv.toLinearMap ∘ₗ g.symm.toLinearEquiv.toLinearMap =
      LinearMap.id from LinearMap.ext g.apply_symm_apply,complexifyLinear_id,LinearMap.id_apply]

theorem complexifyLinearEquiv_orthonormal (g : RealVec m ≃ₗᵢ[ℝ] RealVec m) :
    Orthonormal ℂ ((complexifyLinear g.toLinearEquiv.toLinearMap) ∘ (EuclideanSpace.basisFun (Fin m) ℂ).toBasis) := by
  apply orthonormal_iff_ite.mpr
  intro i j
  simp only [Function.comp_apply,coordinateBasis_single,complexifyLinear_single,inner_realVectorEmbed]
  change (⟪g (EuclideanSpace.single i (1:ℝ)),g (EuclideanSpace.single j (1:ℝ))⟫_ℝ : ℂ) = _
  rw [g.inner_map_map,orthonormal_iff_ite.mp EuclideanSpace.orthonormal_single i j]
  split_ifs <;> simp

def complexifyCoordinates (g : RealVec m ≃ₗᵢ[ℝ] RealVec m) : Vec m ≃ₗᵢ[ℂ] Vec m where
  toLinearEquiv := complexifyLinearEquiv g
  norm_map' :=
    ((complexifyLinear g.toLinearEquiv.toLinearMap).isometryOfOrthonormal
      (v:=(EuclideanSpace.basisFun (Fin m) ℂ).toBasis) (EuclideanSpace.basisFun (Fin m) ℂ).orthonormal
      (complexifyLinearEquiv_orthonormal g)).norm_map

theorem complexifyCoordinates_position (g : RealVec m ≃ₗᵢ[ℝ] RealVec m) (v w : RealVec m) :
    complexifyCoordinates g (complexPosition v w) = complexPosition (g v) (g w) :=
  complexifyLinear_position g.toLinearEquiv.toLinearMap v w

theorem complexifyCoordinates_one (m : ℕ) : complexifyCoordinates (1 : RealVec m ≃ₗᵢ[ℝ] RealVec m) = 1 := by
  apply LinearIsometryEquiv.ext
  intro x
  change complexifyLinear (LinearMap.id : RealVec m →ₗ[ℝ] RealVec m) x = x
  rw [complexifyLinear_id,LinearMap.id_apply]

theorem complexifyCoordinates_mul (g h : RealVec m ≃ₗᵢ[ℝ] RealVec m) :
    complexifyCoordinates (g*h) = complexifyCoordinates g * complexifyCoordinates h := by
  apply LinearIsometryEquiv.ext
  intro x
  change complexifyLinear (g.toLinearEquiv.toLinearMap ∘ₗ h.toLinearEquiv.toLinearMap) x =
    (complexifyLinear g.toLinearEquiv.toLinearMap ∘ₗ complexifyLinear h.toLinearEquiv.toLinearMap) x
  rw [complexifyLinear_comp]

theorem bottOp_coordinates_covariance (g : RealVec m ≃ₗᵢ[ℝ] RealVec m) (x : StageSpace m) :
    (fockAction (complexifyCoordinates g)).conjStarAlgEquiv (bottOp x) =
    bottOp (x.1,g x.2.1,g x.2.2) := by
  rw [bottOp,map_add,map_smul,conj_fockAction_parity,conj_fockAction_clOp,complexifyCoordinates_position]
  rfl

end Bost.Amenable.HigsonKasparov
