module

public import Bost.KK.Object
public import Bost.KK.RealCStar.ClosedSubalgebra
public import Bost.LocallyCompact.HaarSeparableCoefficientLimit

@[expose] public noncomputable section

open TopologicalSpace

namespace Bost.Criterion.Haar.Stages

open KK Statement Analytic LocallyCompact

universe u v

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  [SecondCountableTopology G] {A : GAlgebra.{u} 𝕜 G}
  [A.action.StronglyContinuous] [A.action.PreservesStar] [Fact (IsCStar 𝕜 A.carrier)]
  (D : SeparableCoefficientStage A.action)

instance realSpace : NormedSpace ℝ D.algebra :=
  inferInstanceAs (NormedSpace ℝ (D.algebra.toNonUnitalSubalgebra.toSubmodule.restrictScalars ℝ))

instance realTower : IsScalarTower ℝ 𝕜 D.algebra :=
  ⟨fun a c v => Subtype.ext (smul_assoc a c v.val)⟩

instance realScalarTower : IsScalarTower ℝ D.algebra D.algebra :=
  ⟨fun a v w => Subtype.ext (smul_assoc a v.val w.val)⟩

instance realSmulCommClass : SMulCommClass ℝ D.algebra D.algebra :=
  ⟨fun a v w => Subtype.ext (smul_comm a v.val w.val)⟩

instance cstarRing : CStarRing D.algebra where
  norm_mul_self_le x := CStarRing.norm_mul_self_le x.val

def alg : GAlgebra.{u} 𝕜 G where
  carrier := D.algebra
  action := restrictCoefficients A.action D.invariant

instance continuous : (alg D).action.StronglyContinuous :=
  inferInstanceAs (restrictCoefficients A.action D.invariant).StronglyContinuous

def obj : Obj.{u} 𝕜 G where
  alg := alg D
  admissible := ⟨⟨fun g x => Subtype.ext (IsometricAction.PreservesStar.map_star (α := A.action) g x.val)⟩,
    RealCStar.closed_isCStar D.algebra D.closed Fact.out,D.separable.separableSpace⟩

def incl : (alg D).carrier →⋆ₙₐ[𝕜] A.carrier where
  toFun x := x.val
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_smul' _ _ := rfl
  map_star' _ := rfl

omit [TopologicalSpace G] [SecondCountableTopology G] [A.action.StronglyContinuous]
  [A.action.PreservesStar] [Fact (IsCStar 𝕜 A.carrier)] in
theorem incl_norm (x : (alg D).carrier) : ‖incl D x‖ ≤ ‖x‖ := le_rfl

omit [TopologicalSpace G] [SecondCountableTopology G] [A.action.StronglyContinuous]
  [A.action.PreservesStar] [Fact (IsCStar 𝕜 A.carrier)] in
theorem incl_act (g : G) (x : (alg D).carrier) : incl D ((alg D).action g x) = A.action g (incl D x) :=
  rfl

end Bost.Criterion.Haar.Stages
