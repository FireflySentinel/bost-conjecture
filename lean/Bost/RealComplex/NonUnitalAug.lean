module

public import Bost.RealComplex.NonUnitalSquare

@[expose] public section

noncomputable section
open scoped Classical unitInterval Topology Topology.Homotopy
open Bost.TopK Bost.Spec Bost.Telescope Bost.Analytic GenLoop WithLp

namespace Bost.RealComplex

variable (V : Type*) [NonUnitalNormedRing V] [NormedSpace ℂ V] [IsScalarTower ℂ V V]
    [SMulCommClass ℂ V V] [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V] [IsScalarTower ℝ V V]
    [SMulCommClass ℝ V V]

variable [CompleteSpace V] (j : ℤ)

attribute [local irreducible] kEquiv Bost.TopK.map

omit [CompleteSpace V] in
theorem aug_inc (x : K ℝ (BanachUnitization ℝ V) j)
    (hx : map (scalarQuotient ℝ («I» := V)) j x = 0) : map (augC V) j (map (inc V) j x) = 0 := by
  have h₁ := DFunLike.congr_fun (map_comp (j := j) (inc V) (augC V)) x
  have h₂ := DFunLike.congr_fun (map_comp (j := j) (scalarQuotient ℝ («I» := V)) incQ) x
  rw [aug_square] at h₁
  rw [AddMonoidHom.comp_apply] at h₁ h₂
  rw [← h₁, h₂, hx, map_zero]

end Bost.RealComplex
