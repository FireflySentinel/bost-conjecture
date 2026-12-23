module

public import Bost.KK.SuspensionAlgebra
public import Mathlib.Order.Interval.Set.IsoIoo
public import Mathlib.Topology.Order.Monotone
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Definitions.Statement.OpenCube
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty

@[expose] public section

noncomputable section
open Set Topology Filter
open scoped ZeroAtInfty unitInterval

namespace Bost.KK.BottCube

open Statement Suspension

def affineInterval : Ioo (-1 : ℝ) 1 ≃o Ioo (0 : ℝ) 1 where
  toFun x := ⟨(x.val+1)/2,by constructor <;> linarith [x.property.1,x.property.2]⟩
  invFun x := ⟨2*x.val-1,by constructor <;> linarith [x.property.1,x.property.2]⟩
  left_inv x := by apply Subtype.ext; dsimp; ring
  right_inv x := by apply Subtype.ext; dsimp; ring
  map_rel_iff' := by intro x y; change (x.val+1)/2 ≤ (y.val+1)/2 ↔ x.val ≤ y.val; constructor <;> intro h <;> linarith

def intervalHomeo : Ioo (0 : ℝ) 1 ≃ₜ ℝ :=
  ((orderIsoIooNegOneOne ℝ).trans affineInterval).symm.toHomeomorph

theorem cube_coord (n : ℕ) (x : openCube n) (i : Fin n) : 0 < (x.val i).val ∧ (x.val i).val < 1 := by
  have h : ¬ ∃ j : Fin n, x.val j = 0 ∨ x.val j = 1 := x.property
  have h0 : x.val i ≠ 0 := fun e => h ⟨i,Or.inl e⟩
  have h1 : x.val i ≠ 1 := fun e => h ⟨i,Or.inr e⟩
  exact ⟨lt_of_le_of_ne (x.val i).property.1 (fun e => h0 (Subtype.ext e.symm)),
    lt_of_le_of_ne (x.val i).property.2 (fun e => h1 (Subtype.ext e))⟩

def cubePi (n : ℕ) : openCube n ≃ₜ (Fin n → Ioo (0 : ℝ) 1) where
  toFun x i := ⟨(x.val i).val,cube_coord n x i⟩
  invFun y := ⟨fun i => ⟨(y i).val,(y i).property.1.le,(y i).property.2.le⟩,by
    change ¬ ∃ i : Fin n, (⟨(y i).val,(y i).property.1.le,(y i).property.2.le⟩ : I) = 0 ∨ (⟨(y i).val,(y i).property.1.le,(y i).property.2.le⟩ : I) = 1
    rintro ⟨i,hi | hi⟩
    · have e : (y i).val = 0 := congrArg Subtype.val hi
      linarith [(y i).property.1]
    · have e : (y i).val = 1 := congrArg Subtype.val hi
      linarith [(y i).property.2]⟩
  left_inv x := by apply Subtype.ext; funext i; apply Subtype.ext; rfl
  right_inv x := by funext i; apply Subtype.ext; rfl
  continuous_toFun := by
    apply continuous_pi
    intro i
    exact (continuous_subtype_val.comp ((_root_.continuous_apply i).comp continuous_subtype_val)).subtype_mk _
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    exact (continuous_subtype_val.comp (_root_.continuous_apply i)).subtype_mk _

def homeo (n : ℕ) : openCube n ≃ₜ EuclideanSpace ℝ (Fin n) :=
  (cubePi n).trans ((Homeomorph.piCongrRight fun _ => intervalHomeo).trans
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm.toHomeomorph)

section Pullback

variable {Y Z A : Type*} [TopologicalSpace Y] [TopologicalSpace Z] [TopologicalSpace A] [Zero A]

def pull (e : Y ≃ₜ Z) (f : C₀(Z,A)) : C₀(Y,A) where
  toFun := f ∘ e
  continuous_toFun := f.continuous.comp e.continuous
  zero_at_infty' := (ZeroAtInftyContinuousMapClass.zero_at_infty f).comp e.isClosedEmbedding.tendsto_cocompact

@[simp] theorem pull_apply (e : Y ≃ₜ Z) (f : C₀(Z,A)) (y : Y) : pull e f y = f (e y) := rfl

theorem pull_symm (e : Y ≃ₜ Z) (f : C₀(Z,A)) : pull e.symm (pull e f) = f := by
  ext z
  simp

theorem pull_symm' (e : Y ≃ₜ Z) (f : C₀(Y,A)) : pull e (pull e.symm f) = f := by
  simpa using pull_symm e.symm f

end Pullback

section Norm

variable {Y Z A : Type*} [TopologicalSpace Y] [TopologicalSpace Z] [NormedAddCommGroup A]

theorem pull_norm (e : Y ≃ₜ Z) (f : C₀(Z,A)) : ‖pull e f‖ = ‖f‖ := by
  apply le_antisymm
  · apply (BoundedContinuousFunction.norm_le (norm_nonneg f)).mpr
    intro y
    exact norm_apply_le f (e y)
  · apply (BoundedContinuousFunction.norm_le (norm_nonneg (pull e f))).mpr
    intro z
    change ‖f z‖ ≤ ‖pull e f‖
    simpa using norm_apply_le (pull e f) (e.symm z)

end Norm

end Bost.KK.BottCube
