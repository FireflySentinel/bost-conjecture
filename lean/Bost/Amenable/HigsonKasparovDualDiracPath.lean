module

public import Bost.Amenable.HigsonKasparovDualDiracCycle
public import Bost.Amenable.Asymptotic.ModuleAction

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace Bost.Analytic Bost.KK Bost.Asymptotic Bost.Statement
open scoped ZeroAtInfty unitInterval

namespace Bost.Amenable.HigsonKasparov

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [SeparableSpace H] (A : AffineData H G)
  (hlinear : ∀ x, Continuous fun g => A.linear g x) (hcocycle : Continuous A.cocycle)

local notation "M" => Bost.Analytic.selfHilbertModule (𝕜:=ℂ) (B:=HilbertAlgebra H)
local notation "E" => dualDiracTarget A hlinear hcocycle
local notation "τ" => Bost.Analytic.EquivariantHilbertModule.translate
  (Bost.Analytic.selfEquivariantModule (hilbertAlgebraAction A))

local instance factDualDiracPath1 : Fact (Bost.Statement.IsCStar ℂ (HilbertAlgebra H)) := ⟨hilbertAlgebra_isCStar⟩

local instance pathCStar : CStarAlgebra (M).adjointable :=
  Bost.Analytic.HilbertModule.complexAdjointable M

local instance pathPreservesStar : (hilbertAlgebraAction A).PreservesStar :=
  hilbertAlgebraAction_preservesStar A

def translateStar (g : G) : (M).adjointable →⋆ₐ[ℂ] (M).adjointable where
  toFun := multiplierAction (Bost.Analytic.selfEquivariantModule (hilbertAlgebraAction A)) g
  map_one' := map_one ((multiplierAction
    (Bost.Analytic.selfEquivariantModule (hilbertAlgebraAction A))).toMonoidHom g)
  map_mul' := map_mul ((multiplierAction
    (Bost.Analytic.selfEquivariantModule (hilbertAlgebraAction A))).toMonoidHom g)
  map_zero' := map_zero ((multiplierAction
    (Bost.Analytic.selfEquivariantModule (hilbertAlgebraAction A))).toMonoidHom g)
  map_add' := map_add ((multiplierAction
    (Bost.Analytic.selfEquivariantModule (hilbertAlgebraAction A))).toMonoidHom g)
  commutes' c := by
    change (multiplierAction (Bost.Analytic.selfEquivariantModule
      (hilbertAlgebraAction A))).toMonoidHom g (algebraMap ℂ (M).adjointable c) = _
    rw [Algebra.algebraMap_eq_smul_one]
    refine ((multiplierAction (Bost.Analytic.selfEquivariantModule
      (hilbertAlgebraAction A))).smul_toMonoidHom g c 1).trans (congrArg (c • ·) (map_one _))
  map_star' T := by
    let F := Bost.Analytic.selfEquivariantModule (hilbertAlgebraAction A)
    exact Subtype.ext ((F.translate_isAdjoint g (F.hilbert.isAdjoint_star T)).unique
      (F.hilbert.isAdjoint_star (F.translate g T)))

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompleteSpace H] [SeparableSpace H] in
theorem translateStar_apply (g : G) (T : (M).adjointable) : translateStar A g T = τ g T := rfl

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompleteSpace H] [SeparableSpace H] in
theorem norm_translate (g : G) (T : (M).adjointable) : ‖τ g T‖ = ‖T‖ :=
  (multiplierAction (Bost.Analytic.selfEquivariantModule
    (hilbertAlgebraAction A))).norm_toMonoidHom g T

end Bost.Amenable.HigsonKasparov
