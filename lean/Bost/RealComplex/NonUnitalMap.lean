module

public import Bost.RealComplex.NonUnitalAug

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

theorem nonUnital_mem (x : NonUnitalK ℝ («I» := V) j) :
    kEquiv (D := BanachUnitization ℂ V) j (map (inc V) j x.val) ∈
      (map (scalarQuotient ℂ («I» := V)) j).ker := by
  rw [AddMonoidHom.mem_ker, ← kernel_square,
    aug_inc V j x.val (AddMonoidHom.mem_ker.mp x.property), map_zero]

def nonUnitalMap : NonUnitalK ℝ («I» := V) j →+ NonUnitalK ℂ («I» := V) j :=
  AddMonoidHom.mk' (fun x => ⟨_, nonUnital_mem V j x⟩) (fun x y => by
    apply Subtype.ext
    simp only [AddSubgroup.coe_add, map_add])

theorem nonUnitalMap_val (x : NonUnitalK ℝ («I» := V) j) :
    (nonUnitalMap V j x).val = kEquiv j (map (inc V) j x.val) := by
  simp only [nonUnitalMap, AddMonoidHom.mk'_apply]

end Bost.RealComplex
