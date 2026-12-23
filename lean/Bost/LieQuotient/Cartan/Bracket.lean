module

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.Algebra.Group.Units

@[expose] public section

open Matrix

namespace Bost.LieQuotient.Cartan

variable {n : ℕ}

abbrev Vec (n : ℕ) := Fin n → ℝ

abbrev Br (n : ℕ) := Vec n →L[ℝ] Vec n →L[ℝ] Vec n

noncomputable def mulL (A : Matrix (Fin n) (Fin n) ℝ) : Vec n →L[ℝ] Vec n :=
  LinearMap.toContinuousLinearMap (Matrix.toLin' A)

@[simp] theorem mulL_apply (A : Matrix (Fin n) (Fin n) ℝ) (x : Vec n) : mulL A x = A *ᵥ x := by
  simp [mulL]

noncomputable def act (A B : Matrix (Fin n) (Fin n) ℝ) (c : Br n) : Br n :=
  (ContinuousLinearMap.compL ℝ (Vec n) (Vec n) (Vec n) (mulL A)).comp
    (c.bilinearComp (mulL B) (mulL B))

@[simp] theorem act_apply (A B : Matrix (Fin n) (Fin n) ℝ) (c : Br n) (x y : Vec n) :
    act A B c x y = A *ᵥ c (B *ᵥ x) (B *ᵥ y) := by
  simp [act]

theorem act_act (A B A' B' : Matrix (Fin n) (Fin n) ℝ) (c : Br n) :
    act A B (act A' B' c) = act (A * A') (B' * B) c := by
  ext x y
  simp [Matrix.mulVec_mulVec]

@[simp] theorem act_one_one (c : Br n) : act 1 1 c = c := by
  ext x y
  simp

noncomputable def rho (g : GL (Fin n) ℝ) (c : Br n) : Br n :=
  act (g : Matrix (Fin n) (Fin n) ℝ) (↑g⁻¹ : Matrix (Fin n) (Fin n) ℝ) c

theorem rho_apply (g : GL (Fin n) ℝ) (c : Br n) (x y : Vec n) :
    rho g c x y = (g : Matrix (Fin n) (Fin n) ℝ) *ᵥ
      c ((↑g⁻¹ : Matrix (Fin n) (Fin n) ℝ) *ᵥ x) ((↑g⁻¹ : Matrix (Fin n) (Fin n) ℝ) *ᵥ y) :=
  act_apply _ _ _ _ _

theorem rho_mul (g h : GL (Fin n) ℝ) (c : Br n) : rho (g * h) c = rho g (rho h c) := by
  simp only [rho, act_act, _root_.mul_inv_rev, Units.val_mul]

@[simp] theorem rho_one (c : Br n) : rho 1 c = c := by
  simp [rho]

def IsLieBr (c : Br n) : Prop :=
  (∀ x, c x x = 0) ∧ ∀ x y z, c x (c y z) = c (c x y) z + c y (c x z)

theorem IsLieBr.rho {c : Br n} (hc : IsLieBr c) (g : GL (Fin n) ℝ) : IsLieBr (rho g c) := by
  have hinv : ∀ v : Vec n,
      (↑g⁻¹ : Matrix (Fin n) (Fin n) ℝ) *ᵥ ((g : Matrix (Fin n) (Fin n) ℝ) *ᵥ v) = v := by
    intro v
    rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec]
  refine ⟨fun x => ?_, fun x y z => ?_⟩
  · rw [rho_apply, hc.1, Matrix.mulVec_zero]
  · simp only [rho_apply, hinv]
    rw [hc.2, Matrix.mulVec_add]

theorem isClosed_isLieBr : IsClosed {c : Br n | IsLieBr c} := by
  have hev : ∀ x : Vec n, Continuous fun c : Br n => c x := fun x =>
    (ContinuousLinearMap.apply ℝ (Vec n →L[ℝ] Vec n) x).continuous
  have h1 : IsClosed {c : Br n | ∀ x, c x x = 0} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun x =>
      isClosed_eq ((hev x).clm_apply continuous_const) continuous_const
  have h2 : IsClosed {c : Br n | ∀ x y z, c x (c y z) = c (c x y) z + c y (c x z)} := by
    simp only [Set.ofPred_forall]
    refine isClosed_iInter fun x => isClosed_iInter fun y => isClosed_iInter fun z => ?_
    apply isClosed_eq
    · exact (hev x).clm_apply ((hev y).clm_apply continuous_const)
    · exact ((continuous_id.clm_apply ((hev x).clm_apply continuous_const)).clm_apply
        continuous_const).add ((hev y).clm_apply ((hev x).clm_apply continuous_const))
  exact h1.inter h2

noncomputable def killingMat (c : Br n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => LinearMap.trace ℝ (Vec n)
    ((c (Pi.single i 1)).toLinearMap ∘ₗ (c (Pi.single j 1)).toLinearMap)

noncomputable def hs (c : Br n) : ℝ :=
  ∑ i, ∑ j, ∑ m, c (Pi.single i 1) (Pi.single j 1) m ^ 2

noncomputable def infAct (X : Matrix (Fin n) (Fin n) ℝ) (c : Br n) : Br n :=
  act X 1 c - c.bilinearComp (mulL X) (ContinuousLinearMap.id ℝ (Vec n)) -
    c.bilinearComp (ContinuousLinearMap.id ℝ (Vec n)) (mulL X)

@[simp] theorem infAct_apply (X : Matrix (Fin n) (Fin n) ℝ) (c : Br n) (x y : Vec n) :
    infAct X c x y = X *ᵥ c x y - c (X *ᵥ x) y - c x (X *ᵥ y) := by
  simp [infAct]

noncomputable def infActL (c : Br n) : Matrix (Fin n) (Fin n) ℝ →L[ℝ] Br n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X => infAct X c
      map_add' := by
        intro X Y
        refine ContinuousLinearMap.ext fun x => ContinuousLinearMap.ext fun y => ?_
        simp only [infAct_apply, _root_.add_apply, Matrix.add_mulVec, map_add]
        abel
      map_smul' := by
        intro r X
        refine ContinuousLinearMap.ext fun x => ContinuousLinearMap.ext fun y => ?_
        simp only [infAct_apply, _root_.smul_apply, Matrix.smul_mulVec, map_smul,
          RingHom.id_apply, smul_sub] }

noncomputable def adMat (c : Br n) (y : Vec n) : Matrix (Fin n) (Fin n) ℝ :=
  LinearMap.toMatrix' (c y).toLinearMap

noncomputable def expGL (A : Matrix (Fin n) (Fin n) ℝ) : GL (Fin n) ℝ where
  val := NormedSpace.exp A
  inv := NormedSpace.exp (-A)
  val_inv := by
    rw [← Matrix.exp_add_of_commute _ _ (Commute.neg_right (Commute.refl A)), add_neg_cancel,
      NormedSpace.exp_zero]
  inv_val := by
    rw [← Matrix.exp_add_of_commute _ _ (Commute.neg_left (Commute.refl A)), neg_add_cancel,
      NormedSpace.exp_zero]

@[simp] theorem coe_expGL (A : Matrix (Fin n) (Fin n) ℝ) :
    (expGL A : Matrix (Fin n) (Fin n) ℝ) = NormedSpace.exp A := rfl

end Bost.LieQuotient.Cartan
