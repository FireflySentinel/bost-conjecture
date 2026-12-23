module

public import Bost.LieQuotient.Defs
public import Bost.LieQuotient.Cartan.Basis
public import Bost.LieQuotient.Cartan.Minimum
public import Bost.LieQuotient.Cartan.Spectral
public import Bost.LieQuotient.Cartan.Component
public import Mathlib.Algebra.Lie.CartanCriterion
public import Mathlib.Analysis.Normed.Algebra.Exponential

@[expose] public section

open Set Filter Topology
open scoped Matrix

namespace Bost.LieQuotient

open Cartan in
theorem exists_cartan_basis (𝔰 : Type) [LieRing 𝔰] [LieAlgebra ℝ 𝔰] [FiniteDimensional ℝ 𝔰]
    [LieAlgebra.HasTrivialRadical ℝ 𝔰] :
    ∃ b : Module.Basis (Fin (Module.finrank ℝ 𝔰)) ℝ 𝔰,
      IsClosed (autGL b : Set (GL (Fin (Module.finrank ℝ 𝔰)) ℝ)) ∧
      (∀ g ∈ autGL b, ∃ h ∈ autGL b, (h : Matrix (Fin (Module.finrank ℝ 𝔰)) (Fin (Module.finrank ℝ 𝔰)) ℝ) =
        (g : Matrix (Fin (Module.finrank ℝ 𝔰)) (Fin (Module.finrank ℝ 𝔰)) ℝ)ᵀ) ∧
      (∀ A : Matrix (Fin (Module.finrank ℝ 𝔰)) (Fin (Module.finrank ℝ 𝔰)) ℝ, Aᵀ = A →
        (∃ g ∈ autGL b, (g : Matrix _ _ ℝ) = NormedSpace.exp A) →
        ∀ t : ℝ, ∃ g ∈ autGL b, (g : Matrix _ _ ℝ) = NormedSpace.exp (t • A)) ∧
      connectedComponentIn (autGL b : Set (GL (Fin (Module.finrank ℝ 𝔰)) ℝ)) 1 ⊆
        Subgroup.closure {h : GL (Fin (Module.finrank ℝ 𝔰)) ℝ | ∃ Y : 𝔰,
          (h : Matrix _ _ ℝ) = NormedSpace.exp (LinearMap.toMatrix b b (LieAlgebra.ad ℝ 𝔰 Y))} ∧
      connectedComponentIn (autGL b : Set (GL (Fin (Module.finrank ℝ 𝔰)) ℝ)) 1 ∈
        𝓝[(autGL b : Set (GL (Fin (Module.finrank ℝ 𝔰)) ℝ))] 1 := by
  obtain ⟨h, hmin⟩ := exists_min _ (isLieBr_brOf (Module.finBasis ℝ 𝔰))
    (det_killingMat_brOf_ne_zero (Module.finBasis ℝ 𝔰))
  obtain ⟨b, hb⟩ := exists_basis_brOf_eq (Module.finBasis ℝ 𝔰) h
  have hν := isLieBr_brOf b
  have hKν := det_killingMat_brOf_ne_zero b
  have hminν : ∀ g : GL (Fin (Module.finrank ℝ 𝔰)) ℝ,
      |(g : Matrix (Fin (Module.finrank ℝ 𝔰)) (Fin (Module.finrank ℝ 𝔰)) ℝ).det| = 1 →
        hs (brOf b) ≤ hs (rho g (brOf b)) := by
    rw [hb]
    exact hmin
  have hset : (autGL b : Set (GL (Fin (Module.finrank ℝ 𝔰)) ℝ)) =
      {g | rho g (brOf b) = brOf b} := by
    ext g
    exact mem_autGL_iff b g
  obtain ⟨hcomp1, hcomp2⟩ := component_aut (brOf b) hν hKν
  refine ⟨b, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hset]
    exact isClosed_rho_eq _
  · intro g hg
    obtain ⟨k, hk1, hk2⟩ :=
      exists_transpose_of_min (brOf b) hKν hminν g ((mem_autGL_iff b g).1 hg)
    exact ⟨k, (mem_autGL_iff b k).2 hk2, hk1⟩
  · rintro A hA ⟨g, hg, hgA⟩ t
    have hgeq : g = expGL A := Units.ext hgA
    subst hgeq
    exact ⟨expGL (t • A), (mem_autGL_iff b _).2
      (rho_expGL_smul_of_symm (brOf b) A hA ((mem_autGL_iff b _).1 hg) t), rfl⟩
  · rw [hset]
    refine hcomp1.trans (Subgroup.closure_mono ?_)
    rintro k ⟨y, hy⟩
    exact ⟨b.equivFun.symm y, by rw [hy, adMat_brOf]⟩
  · rw [hset]
    exact hcomp2

end Bost.LieQuotient
