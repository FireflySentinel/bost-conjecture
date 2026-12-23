module

public import Bost.Amenable.HigsonKasparovDualDiracProjection

@[expose] public noncomputable section


open Set Filter Topology TopologicalSpace Bost.Analytic Bost.KK Bost.Asymptotic
open Bost.KK.Factorization Bost.Criterion.Universal
open scoped ZeroAtInfty unitInterval

namespace Bost.Amenable.HigsonKasparov

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [SeparableSpace H] (A : AffineData H G)
  (hlinear : ∀ x, Continuous fun g => A.linear g x) (hcocycle : Continuous A.cocycle)

local notation "P" => hilbertAlgebraObject A hlinear hcocycle
local notation "M" => Bost.Analytic.selfHilbertModule (𝕜:=ℂ) (B:=HilbertAlgebra H)

local instance factDualDiracCycle1 : Fact (Bost.Statement.IsCStar ℂ (HilbertAlgebra H)) := ⟨hilbertAlgebra_isCStar⟩

local instance oddCStar : CStarAlgebra (M).adjointable :=
  Bost.Analytic.HilbertModule.complexAdjointable M

local instance oddPreservesStar : (hilbertAlgebraAction A).PreservesStar :=
  hilbertAlgebraAction_preservesStar A

local notation "E" => dualDiracTarget A hlinear hcocycle
local notation "τ" => Bost.Analytic.EquivariantHilbertModule.translate
  (Bost.Analytic.selfEquivariantModule (hilbertAlgebraAction A))

def dualDiracOddCycle : Bost.Asymptotic.OddCycle (dualUnit.{u,v} G) (P) where
  target := E
  representation := unitRepresentation
  representation_equivariant g a := by
    refine Subtype.ext (ContinuousLinearMap.ext fun x => ?_)
    change (hilbertAlgebraAction A).toMonoidHom g
      (a.down • (hilbertAlgebraAction A).toMonoidHom g⁻¹ x) = a.down • x
    refine ((hilbertAlgebraAction A).smul_toMonoidHom g a.down _).trans (congrArg (a.down • ·) ?_)
    exact (Bost.Analytic.selfEquivariantModule (hilbertAlgebraAction A)).act_inv g x
  operator := bottProjection (H:=H)
  compact_adjoint a := by
    have h : unitRepresentation (H:=H) a*
        (star (bottProjection (H:=H))-bottProjection (H:=H)) = 0 := by
      rw [bottProjection_selfAdjoint.star_eq,sub_self,mul_zero]
    exact (congrArg Subtype.val h).symm ▸ (M).compactOperators.zero_mem
  compact_square a := by
    have h₁ : globalBottAdjointable H*globalBottAdjointable H-1 =
        hilbertLeft A hlinear hcocycle (-globalBottDefect H) :=
      Subtype.ext (globalBottAdjointable_square H)
    have h₂ : bottProjection (H:=H)*bottProjection (H:=H)-bottProjection (H:=H) =
        (1/4:ℂ) • hilbertLeft A hlinear hcocycle (-globalBottDefect H) := by
      rw [← h₁,bottProjection,smul_mul_smul_comm,add_mul,mul_add,mul_add,one_mul,mul_one,one_mul]
      module
    have h : unitRepresentation (H:=H) a*
        (bottProjection (H:=H)*bottProjection (H:=H)-bottProjection (H:=H)) =
          (a.down*(1/4)) • hilbertLeft A hlinear hcocycle (-globalBottDefect H) := by
      change (a.down • (1 : (M).adjointable))*(bottProjection (H:=H)*bottProjection (H:=H)-
        bottProjection (H:=H)) = _
      rw [h₂,smul_mul_assoc,one_mul,smul_smul]
    exact (congrArg Subtype.val h).symm ▸
      (M).compactOperators.smul_mem _ (Kernel.fullLeft_compact (X:=P) _)
  compact_translate g a := by
    have h : unitRepresentation (H:=H) a*(τ g (bottProjection (H:=H))-bottProjection (H:=H)) =
        (a.down*(1/2)) • hilbertLeft A hlinear hcocycle (bottEquivarianceElement A g) := by
      change (a.down • (1 : (M).adjointable))*(τ g (bottProjection (H:=H))-bottProjection (H:=H)) = _
      rw [translate_bottProjection A hlinear hcocycle,smul_mul_assoc,one_mul,smul_smul]
    exact (congrArg Subtype.val h).symm ▸
      (M).compactOperators.smul_mem _ (Kernel.fullLeft_compact (X:=P) _)
  compact_commutator a := by
    have h : unitRepresentation (H:=H) a*bottProjection (H:=H)-
        bottProjection (H:=H)*unitRepresentation (H:=H) a = 0 := by
      change (a.down • (1 : (M).adjointable))*bottProjection (H:=H)-
        bottProjection (H:=H)*(a.down • (1 : (M).adjointable)) = 0
      rw [smul_mul_assoc,one_mul,mul_smul_comm,mul_one,sub_self]
    exact (congrArg Subtype.val h).symm ▸ (M).compactOperators.zero_mem
  continuous_translate a := by
    have h (g : G) : unitRepresentation (H:=H) a*
        (τ g (bottProjection (H:=H))-bottProjection (H:=H)) =
          (a.down*(1/2)) • hilbertLeft A hlinear hcocycle (bottEquivarianceElement A g) := by
      change (a.down • (1 : (M).adjointable))*(τ g (bottProjection (H:=H))-bottProjection (H:=H)) = _
      rw [translate_bottProjection A hlinear hcocycle,smul_mul_assoc,one_mul,smul_smul]
    have hc : Continuous (hilbertLeft A hlinear hcocycle) :=
      AddMonoidHomClass.continuous_of_bound _ 1 fun f =>
        (NonUnitalStarAlgHom.norm_apply_le _ f).trans_eq (one_mul _).symm
    exact ((hc.comp (continuous_bottEquivarianceElement A hcocycle)).const_smul
      (a.down*(1/2))).congr fun g => (h g).symm

end Bost.Amenable.HigsonKasparov
