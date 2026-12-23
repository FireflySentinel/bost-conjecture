module

public import Bost.LieQuotient.Cartan.Bracket
public import Bost.LieQuotient.Defs
public import Mathlib.Algebra.Lie.Killing
public import Mathlib.LinearAlgebra.Matrix.BilinearForm

@[expose] public section

open Matrix

namespace Bost.LieQuotient.Cartan

variable {𝔰 : Type*} [LieRing 𝔰] [LieAlgebra ℝ 𝔰] {n : ℕ}

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable def brOf (b : Module.Basis (Fin n) ℝ 𝔰) : Br n :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap :
        (Vec n →ₗ[ℝ] Vec n) ≃ₗ[ℝ] (Vec n →L[ℝ] Vec n)).toLinearMap ∘ₗ
      b.equivFun.conj.toLinearMap ∘ₗ
        (LieAlgebra.ad ℝ 𝔰).toLinearMap ∘ₗ b.equivFun.symm.toLinearMap)

theorem brOf_apply (b : Module.Basis (Fin n) ℝ 𝔰) (x y : Vec n) :
    brOf b x y = b.equivFun ⁅b.equivFun.symm x, b.equivFun.symm y⁆ := by
  simp only [brOf, LinearMap.coe_toContinuousLinearMap', LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearEquiv.conj_apply_apply, LieHom.coe_toLinearMap, LieAlgebra.ad_apply]

theorem toLinearMap_brOf (b : Module.Basis (Fin n) ℝ 𝔰) (x : Vec n) :
    (brOf b x).toLinearMap = b.equivFun.conj (LieAlgebra.ad ℝ 𝔰 (b.equivFun.symm x)) :=
  LinearMap.ext fun y => by
    rw [ContinuousLinearMap.coe_coe, brOf_apply, LinearEquiv.conj_apply_apply, LieAlgebra.ad_apply]

theorem isLieBr_brOf (b : Module.Basis (Fin n) ℝ 𝔰) : IsLieBr (brOf b) := by
  refine ⟨fun x => ?_, fun x y z => ?_⟩
  · simp [brOf_apply]
  · simp only [brOf_apply, LinearEquiv.symm_apply_apply]
    rw [leibniz_lie, map_add]

theorem killingMat_brOf [Module.Finite ℝ 𝔰] (b : Module.Basis (Fin n) ℝ 𝔰) :
    killingMat (brOf b) = LinearMap.BilinForm.toMatrix b (killingForm ℝ 𝔰) := by
  ext i j
  rw [LinearMap.BilinForm.toMatrix_apply, killingForm_apply_apply]
  simp only [killingMat, Matrix.of_apply, toLinearMap_brOf, Basis.equivFun_symm_single,
    ← LinearEquiv.conj_comp, LinearMap.trace_conj']

theorem det_killingMat_brOf_ne_zero [Module.Finite ℝ 𝔰] [LieAlgebra.IsKilling ℝ 𝔰]
    (b : Module.Basis (Fin n) ℝ 𝔰) : (killingMat (brOf b)).det ≠ 0 := by
  rw [killingMat_brOf, ← LinearMap.BilinForm.nondegenerate_iff_det_ne_zero]
  exact LieAlgebra.IsKilling.killingForm_nondegenerate ℝ 𝔰

theorem equivFun_toLin (b : Module.Basis (Fin n) ℝ 𝔰) (M : Matrix (Fin n) (Fin n) ℝ) (x : 𝔰) :
    b.equivFun (Matrix.toLin b b M x) = M *ᵥ b.equivFun x := by
  rw [Matrix.toLin_apply, ← Module.Basis.equivFun_symm_apply, LinearEquiv.apply_symm_apply,
    Module.Basis.equivFun_apply]

theorem toLin_eq (b : Module.Basis (Fin n) ℝ 𝔰) (M : Matrix (Fin n) (Fin n) ℝ) (x : 𝔰) :
    Matrix.toLin b b M x = b.equivFun.symm (M *ᵥ b.equivFun x) := by
  rw [← equivFun_toLin, LinearEquiv.symm_apply_apply]

theorem rho_eq_self_iff (g : GL (Fin n) ℝ) (c : Br n) :
    rho g c = c ↔ ∀ u v : Vec n, (g : Matrix (Fin n) (Fin n) ℝ) *ᵥ c u v =
      c ((g : Matrix (Fin n) (Fin n) ℝ) *ᵥ u) ((g : Matrix (Fin n) (Fin n) ℝ) *ᵥ v) := by
  have h1 : ∀ v : Vec n,
      (↑g⁻¹ : Matrix (Fin n) (Fin n) ℝ) *ᵥ ((g : Matrix (Fin n) (Fin n) ℝ) *ᵥ v) = v := by
    intro v
    rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec]
  have h2 : ∀ v : Vec n,
      (g : Matrix (Fin n) (Fin n) ℝ) *ᵥ ((↑g⁻¹ : Matrix (Fin n) (Fin n) ℝ) *ᵥ v) = v := by
    intro v
    rw [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec]
  constructor
  · intro h u v
    have := congrArg (fun d : Br n => d ((g : Matrix (Fin n) (Fin n) ℝ) *ᵥ u)
      ((g : Matrix (Fin n) (Fin n) ℝ) *ᵥ v)) h
    simpa only [rho_apply, h1] using this
  · intro h
    refine ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun v => ?_
    rw [rho_apply, h, h2, h2]

theorem mem_autGL_iff (b : Module.Basis (Fin n) ℝ 𝔰) (g : GL (Fin n) ℝ) :
    g ∈ LieQuotient.autGL b ↔ rho g (brOf b) = brOf b := by
  rw [rho_eq_self_iff]
  change (∀ x y : 𝔰, _ = _) ↔ _
  constructor
  · intro h u v
    have := congrArg b.equivFun (h (b.equivFun.symm u) (b.equivFun.symm v))
    simpa only [equivFun_toLin, toLin_eq, brOf_apply, LinearEquiv.apply_symm_apply,
      LinearEquiv.symm_apply_apply] using this
  · intro h x y
    apply b.equivFun.injective
    have := h (b.equivFun x) (b.equivFun y)
    simpa only [equivFun_toLin, toLin_eq, brOf_apply, LinearEquiv.apply_symm_apply,
      LinearEquiv.symm_apply_apply] using this

theorem exists_basis_brOf_eq (b : Module.Basis (Fin n) ℝ 𝔰) (h : GL (Fin n) ℝ) :
    ∃ b' : Module.Basis (Fin n) ℝ 𝔰, brOf b' = rho h (brOf b) := by
  let L : Vec n ≃ₗ[ℝ] Vec n := LinearEquiv.ofLinearMap (Matrix.toLin' (h : Matrix (Fin n) (Fin n) ℝ))
    (Matrix.toLin' (↑h⁻¹ : Matrix (Fin n) (Fin n) ℝ))
    (by rw [← Matrix.toLin'_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.toLin'_one])
    (by rw [← Matrix.toLin'_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.toLin'_one])
  refine ⟨Module.Basis.ofEquivFun (b.equivFun.trans L), ?_⟩
  refine ContinuousLinearMap.ext fun x => ContinuousLinearMap.ext fun y => ?_
  rw [brOf_apply, rho_apply, brOf_apply, Module.Basis.equivFun_ofEquivFun]
  rfl

theorem adMat_brOf (b : Module.Basis (Fin n) ℝ 𝔰) (y : Vec n) :
    adMat (brOf b) y = LinearMap.toMatrix b b (LieAlgebra.ad ℝ 𝔰 (b.equivFun.symm y)) := by
  ext i j
  rw [adMat, ← LinearMap.toMatrix_eq_toMatrix', LinearMap.toMatrix_apply, LinearMap.toMatrix_apply,
    Pi.basisFun_repr, Pi.basisFun_apply, ContinuousLinearMap.coe_coe, brOf_apply,
    Basis.equivFun_symm_single, Module.Basis.equivFun_apply, LieAlgebra.ad_apply]

end Bost.LieQuotient.Cartan
