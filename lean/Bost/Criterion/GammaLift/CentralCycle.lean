module

public import Bost.Criterion.GammaLift.CentralTendsto

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace ContinuousLinearMap
open scoped ZeroAtInfty MultiplierAlgebra

namespace Bost.Criterion.GammaLift

open KK KK.Factorization Analytic Statement Criterion.Gamma Criterion.Universal

universe u v w

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  {X D : Obj.{u} ℂ G} {Y : Type w} [TopologicalSpace Y] [MulAction G Y]
  (θX : CentralAction X Y) (θ : CentralAction D Y)

local instance centralDataTargetCStar : Fact (IsCStar ℂ D.alg.carrier) := ⟨D.admissible.2.1⟩
local instance centralDataSourceCStar : Fact (IsCStar ℂ X.alg.carrier) := ⟨X.admissible.2.1⟩

section Cycle

variable (c : X.Cycle D) (hc : Uniqueness.IsSA c)
  (hC : ∀ (f : C₀(Y, ℂ)) (a : X.alg.carrier) (x : c.E.hilbert.V),
    c.representation ((θX.hom f).fst a) x =
      (moduleCentral θ c.E.hilbert f).val (c.representation a x))

local instance centralDataStrong : c.E.StronglyContinuous := c.continuous_module
local instance centralDataSeparable : SeparableSpace c.E.hilbert.V := moduleSeparable c

def cycleData : CentralData (cycleObject c hc) Y where
  op := cycleOp θX θ c hc hC
  mul_left f a b := Subtype.ext (Prod.ext
    (Subtype.ext (central_mul_left θX (Matrix2.E X) f a.val.1.val b.val.1.val))
    (central_mul_left θ c.E f a.val.2 b.val.2))
  mul_right f a b := Subtype.ext (Prod.ext
    (Subtype.ext (central_mul_right θX (Matrix2.E X) f a.val.1.val b.val.1.val))
    (central_mul_right θ c.E f a.val.2 b.val.2))
  add_right f a b := Subtype.ext (Prod.ext
    (Subtype.ext (central_add_right θX (Matrix2.E X) f a.val.1.val b.val.1.val))
    (central_add_right θ c.E f a.val.2 b.val.2))
  smul_right f r a := Subtype.ext (Prod.ext
    (Subtype.ext (central_smul_right θX (Matrix2.E X) f r a.val.1.val))
    (central_smul_right θ c.E f r a.val.2))
  bound f a := max_le
    ((central_mul_norm θX (Matrix2.E X) f a.val.1.val).trans
      (mul_le_mul_of_nonneg_left (norm_fst_le a.val) (norm_nonneg f)))
    ((central_mul_norm θ c.E f a.val.2).trans
      (mul_le_mul_of_nonneg_left (norm_snd_le a.val) (norm_nonneg f)))
  add_left f h a := Subtype.ext (Prod.ext
    (Subtype.ext (central_add_left θX (Matrix2.E X) f h a.val.1.val))
    (central_add_left θ c.E f h a.val.2))
  smul_left r f a := Subtype.ext (Prod.ext
    (Subtype.ext (central_smul_left θX (Matrix2.E X) r f a.val.1.val))
    (central_smul_left θ c.E r f a.val.2))
  mul_fun f h a := Subtype.ext (Prod.ext
    (Subtype.ext (central_mul_fun θX (Matrix2.E X) f h a.val.1.val))
    (central_mul_fun θ c.E f h a.val.2))
  star_op f a := Subtype.ext (Prod.ext
    (Subtype.ext (central_star_mul θX (Matrix2.E X) f a.val.1.val))
    (central_star_mul θ c.E f a.val.2))
  equivariant g f f' hf a := Subtype.ext (Prod.ext
    (Subtype.ext (central_translate θX (Matrix2.E X) g f f' hf a.val.1.val))
    (central_translate θ c.E g f f' hf a.val.2))
  tendsto a := cycleOp_tendsto θX θ c hc hC a

def cycleCentral : CentralAction (cycleObject c hc) Y := (cycleData θX θ c hc hC).toAction

end Cycle

end Bost.Criterion.GammaLift
