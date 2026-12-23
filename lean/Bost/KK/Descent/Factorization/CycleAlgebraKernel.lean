module

public import Bost.KK.Descent.Factorization.CycleAlgebraCornerCore
public import Bost.KK.Descent.Factorization.EvenStandard
public import Bost.KK.Descent.Factorization.SplitExactGeneral

@[expose] public noncomputable section

open ContinuousLinearMap TopologicalSpace CategoryTheory

namespace Bost.KK.Factorization

open Analytic Statement RealCStar Criterion.Universal

universe u v

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  {X Y : Obj.{u} 𝕜 G} (c : X.Cycle Y) (hc : Uniqueness.IsSA c) (s : EvenStandard c)

local notation "M" => c.E.hilbert
local notation "D" => c.E.hilbert.adjointable
local notation "A" => cycleAlgebra c hc
local notation "B" => compact (Matrix2.E X)
local notation "P" => evenProjection c
local notation "V" => CornerMultiplier.moduleSub (cycleCorner c hc)
local notation "C" => s.cornerData

set_option backward.isDefEq.respectTransparency false

local instance cycleKernelFactIsCStar : Fact (IsCStar 𝕜 Y.alg.carrier) := ⟨Y.admissible.2.1⟩
local instance cycleKernelModuleStrong : c.E.StronglyContinuous := c.continuous_module
local instance cycleKernelModuleSeparable : SeparableSpace c.E.hilbert.V := moduleSeparable c

theorem cycleKernel_matrix_zero (a : Kernel.sub (cycleCornerQuotient c hc)) :
    a.val.val.val.1=0 := by
  have ha : Matrix2.entry X a.val.val.val.1 0 0=0 := a.property
  apply Matrix2.entry_ext
  intro i j
  rw [cornerEntry_eq c hc a.val i j,ha,Matrix2.entry_zero]
  simp

def cycleKernelCompact :
    EquivHom (Kernel.obj (cycleCornerQuotient c hc)) (compactObj (C).E) where
  toHom :=
    { toFun := fun a => ⟨a.val.val.val.2,by
        have hm := cycleKernel_matrix_zero c hc a
        have h := (cycleAlgebra_mem c hc a.val.val.val).mp a.val.val.property
        rw [hm,map_zero,sub_zero] at h
        exact h⟩
      map_zero' := rfl
      map_add' _ _ := rfl
      map_smul' _ _ := rfl
      map_mul' _ _ := rfl
      map_star' _ := rfl }
  equivariant _ _ := rfl

end Bost.KK.Factorization
