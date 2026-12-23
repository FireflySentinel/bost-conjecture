module

public import Mathlib.Algebra.Lie.Solvable
public import Mathlib.Algebra.Lie.Semisimple.Defs
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.Topology.Algebra.InfiniteSum.Module
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.Algebra.Monoid

@[expose] public section

open Set Filter Topology

namespace Bost.LieQuotient

universe u

def NoSmallSubgroups (L : Type*) [Group L] [TopologicalSpace L] : Prop :=
  ∃ U ∈ 𝓝 (1 : L), ∀ S : Subgroup L, (S : Set L) ⊆ U → S = ⊥

structure LieData (L : Type u) [Group L] [TopologicalSpace L] where
  𝔩 : Type
  [instLieRing : LieRing 𝔩]
  [instLieAlgebra : LieAlgebra ℝ 𝔩]
  [instFiniteDimensional : FiniteDimensional ℝ 𝔩]
  [instTopologicalSpace : TopologicalSpace 𝔩]
  [instIsTopologicalAddGroup : IsTopologicalAddGroup 𝔩]
  [instContinuousSMul : ContinuousSMul ℝ 𝔩]
  [instT2Space : T2Space 𝔩]
  exp : 𝔩 → L
  continuous_exp : Continuous exp
  exp_add_smul : ∀ (X : 𝔩) (s t : ℝ), exp ((s + t) • X) = exp (s • X) * exp (t • X)
  exp_mem_nhds : ∀ V ∈ 𝓝 (0 : 𝔩), exp '' V ∈ 𝓝 (1 : L)
  Ad : L →* (𝔩 ≃ₗ[ℝ] 𝔩)
  Ad_lie : ∀ (g : L) (X Y : 𝔩), Ad g ⁅X, Y⁆ = ⁅Ad g X, Ad g Y⁆
  continuous_Ad : ∀ X : 𝔩, Continuous fun g => Ad g X
  exp_Ad : ∀ (g : L) (X : 𝔩), exp (Ad g X) = g * exp X * g⁻¹
  hasSum_Ad_exp : ∀ X Y : 𝔩,
    HasSum (fun n : ℕ => ((n.factorial : ℝ)⁻¹) • (((LieAlgebra.ad ℝ 𝔩 X) ^ n) Y)) (Ad (exp X) Y)
  closedSubgroup : ∀ U : Subgroup L, IsClosed (U : Set L) →
    ∃ 𝔲 : LieSubalgebra ℝ 𝔩, (𝔲 : Set 𝔩) = {X | ∀ t : ℝ, exp (t • X) ∈ U} ∧
      ∀ V ∈ 𝓝 (0 : 𝔩), exp '' (V ∩ 𝔲) ∈ 𝓝[(U : Set L)] 1

attribute [instance] LieData.instLieRing LieData.instLieAlgebra LieData.instFiniteDimensional
  LieData.instTopologicalSpace LieData.instIsTopologicalAddGroup LieData.instContinuousSMul
  LieData.instT2Space

variable {𝔰 : Type*} [LieRing 𝔰] [LieAlgebra ℝ 𝔰] {n : ℕ}

def autGL (b : Module.Basis (Fin n) ℝ 𝔰) : Subgroup (GL (Fin n) ℝ) where
  carrier := {g | ∀ x y : 𝔰, Matrix.toLin b b (g : Matrix (Fin n) (Fin n) ℝ) ⁅x, y⁆ =
    ⁅Matrix.toLin b b (g : Matrix (Fin n) (Fin n) ℝ) x, Matrix.toLin b b (g : Matrix (Fin n) (Fin n) ℝ) y⁆}
  one_mem' := by
    intro x y
    simp [Matrix.toLin_one]
  mul_mem' := by
    intro g h hg hh x y
    simp only [Set.mem_ofPred_eq] at hg hh
    simp only [Units.val_mul, Matrix.toLin_mul b b b, LinearMap.comp_apply]
    rw [hh x y, hg]
  inv_mem' := by
    intro g hg x y
    set f := Matrix.toLin b b (g : Matrix (Fin n) (Fin n) ℝ)
    set f' := Matrix.toLin b b ((g⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)
    have h1 : ∀ z, f (f' z) = z := by
      intro z
      rw [← LinearMap.comp_apply, ← Matrix.toLin_mul b b b, Units.mul_inv, Matrix.toLin_one]
      rfl
    have h2 : ∀ z, f' (f z) = z := by
      intro z
      rw [← LinearMap.comp_apply, ← Matrix.toLin_mul b b b, Units.inv_mul, Matrix.toLin_one]
      rfl
    have := hg (f' x) (f' y)
    rw [h1, h1] at this
    rw [← this, h2]

end Bost.LieQuotient
