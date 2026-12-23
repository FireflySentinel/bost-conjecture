module

public import Bost.Amenable.HigsonKasparovSchrodingerBoson

@[expose] public noncomputable section

open Set Filter
open scoped InnerProductSpace ContDiff

namespace Bost.Amenable.HigsonKasparov.Schrodinger

variable {m : ℕ}

theorem create_add_left (a b : RealVec m) (g : RealVec m → ℝ) :
    create (a+b) g=create a g+create b g := by
  funext x
  simp only [create,inner_add_left,map_add,Pi.add_apply]
  ring

theorem create_smul_left (c : ℝ) (a : RealVec m) (g : RealVec m → ℝ) :
    create (c • a) g=c • create a g := by
  funext x
  simp only [create,real_inner_smul_left,map_smul,Pi.smul_apply,smul_eq_mul]
  ring

theorem create_add_right (a : RealVec m) {g k : RealVec m → ℝ} (hg : Differentiable ℝ g)
    (hk : Differentiable ℝ k) : create a (g+k)=create a g+create a k := by
  funext x
  simp only [create,fderiv_add (hg x) (hk x),add_apply,Pi.add_apply]
  ring

theorem create_smul_right (a : RealVec m) (c : ℝ) {g : RealVec m → ℝ} (hg : Differentiable ℝ g) :
    create a (c • g)=c • create a g := by
  funext x
  simp only [create,fderiv_const_smul (hg x),FunLike.coe_smul,Pi.smul_apply,smul_eq_mul]
  ring

end Bost.Amenable.HigsonKasparov.Schrodinger
