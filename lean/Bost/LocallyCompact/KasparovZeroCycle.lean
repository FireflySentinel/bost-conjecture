module

public import Bost.LocallyCompact.KasparovCycleEquiv

@[expose] public section

noncomputable section
open TopologicalSpace

namespace Bost.Analytic

universe w

variable {G A B : Type*} [Group G] [TopologicalSpace G]
    [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    (α : IsometricAction ℂ G A) (β : IsometricAction ℂ G B)

local instance zeroCycleSpace : NormedSpace ℂ PUnit.{w+1} where
  norm_smul_le _ _ := by simp

def HilbertModule.zeroModule : HilbertModule.{_, _, w} ℂ B where
  V := PUnit
  complete := inferInstance
  right := 0
  right_mul _ _ _ := Subsingleton.elim _ _
  right_bound b x := by simp
  inner := 0
  inner_add _ _ _ := by simp
  inner_smul _ _ _ := by simp
  inner_right _ _ _ := by simp
  inner_star _ _ := by simp
  inner_positive _ := ⟨0,by simp⟩
  inner_norm _ := by simp
  inner_bound _ _ := by simp

def EquivariantHilbertModule.zeroModule : EquivariantHilbertModule.{w} β where
  hilbert := HilbertModule.zeroModule
  act _ := LinearIsometryEquiv.refl ℂ PUnit
  act_one _ := rfl
  act_mul _ _ _ := rfl
  act_right _ _ _ := @Subsingleton.elim PUnit.{w+1} inferInstance _ _
  act_inner g _ _ := (map_zero (β g)).symm

def KasparovCycle.zeroCycle : KasparovCycle.{w} α β where
  E := EquivariantHilbertModule.zeroModule β
  countablyGenerated := by
    refine ⟨fun _ => 0,fun x => ?_⟩
    have hx : x=0 := @Subsingleton.elim PUnit.{w+1} inferInstance _ _
    exact hx.symm ▸ subset_closure (Submodule.zero_mem _)
  grading := 1
  grading_star := star_one _
  grading_square := one_mul _
  grading_equivariant _ := Subtype.ext
    (ContinuousLinearMap.ext fun _ => @Subsingleton.elim PUnit.{w+1} inferInstance _ _)
  representation := 0
  representation_star _ _ _ := rfl
  representation_bound _ := by simp
  representation_even _ := by simp
  representation_equivariant g _ := ((EquivariantHilbertModule.zeroModule β).translateMap g).map_zero
  operator := 0
  operator_odd := by simp
  compact_commutator _ := by simp
  compact_square _ := by simp
  compact_adjoint _ := by simp
  compact_equivariance _ _ := by simp

def ContinuousKasparovCycle.zeroCycle [α.StronglyContinuous] [β.StronglyContinuous] :
    ContinuousKasparovCycle α β where
  toKasparovCycle := (KasparovCycle.zeroCycle α β : KasparovCycle.{w} α β)
  continuous_domain := inferInstance
  continuous_codomain := inferInstance
  continuous_module := ⟨fun _ => continuous_const⟩
  continuous_equivariance_defect _ := by
    let E₀ := EquivariantHilbertModule.zeroModule β
    change Continuous fun g : G => (E₀.translateMap g 0-0)*0
    simp only [map_zero,sub_zero,mul_zero]
    exact continuous_const

namespace KasparovCycleEquiv

variable {α β} [PartialOrder B] [StarOrderedRing B] [SeparableSpace B]

def diagonalZero (c : KasparovCycle.{w} α β) :
    KasparovCycleEquiv (c.diagonalCycle (KasparovCycle.zeroCycle.{w} α β)) c where
  map :=
    let coordinates := WithCStarModule.equivL ℂ (A := Bᵐᵒᵖ) (E := c.E.hilbert.V × PUnit.{w+1})
    let projection : (c.E.hilbert.V × PUnit.{w+1}) ≃L[ℂ] c.E.hilbert.V :=
      { toFun := Prod.fst
        invFun := fun x => (x,PUnit.unit)
        left_inv := fun _ => Prod.ext rfl (Subsingleton.elim _ _)
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        continuous_toFun := continuous_fst
        continuous_invFun := continuous_id.prodMk continuous_const }
    coordinates.trans projection
  right _ _ := rfl
  inner _ _ := (add_zero _).symm
  action _ _ := rfl
  grading _ := rfl
  representation _ _ := rfl
  operator _ := rfl

end KasparovCycleEquiv
end Bost.Analytic
