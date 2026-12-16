import Bost.Coeff.Stabilizer
import Bost.Strict.Orbit
import Bost.DL.Single
import Bost.DL.Fixed

/-! # A weight at an orbit is a point fixed by its stabilizer -/
noncomputable section
namespace Bost.Coeff
open Strict
variable {G : Type*} [Group G] {O : Orbit G} {b : O.T}
    {X : Type*} [MulAction G X] [TopologicalSpace X]

def canonicalTransport (O : Orbit G) (b : O.T) : Transport G b :=
  arrows b (fun x => O.trans x b)

namespace Transport
variable (s : Transport G b)

theorem fixes (g : G) (x : O.T) : (s.r (g • x))⁻¹ * g * s.r x ∈ Stab G b := by
  rw [MulAction.mem_stabilizer_iff,mul_smul,mul_smul,s.act,s.back]

def weightEquiv : Weight O X ≃ DL.Fixed X (Stab G b) where
  toFun f := ⟨f.val b,fun g hg => (f.property g b).symm.trans
    (congrArg f.val (show g • b = b from hg))⟩
  invFun x := ⟨fun y => s.r y • x.val,by
    intro g y
    have he := x.property _ (s.fixes g y)
    rw [mul_smul,mul_smul,inv_smul_eq_iff] at he
    exact he.symm⟩
  left_inv f := Subtype.ext (funext fun y =>
    (f.property (s.r y) b).symm.trans (congrArg f.val (s.act y)))
  right_inv x := Subtype.ext (by change s.r b • x.val = x.val; rw [s.root,one_smul])

def weights [ContinuousConstSMul G X] : Weight O X ≃ₜ DL.Fixed X (Stab G b) where
  toEquiv := s.weightEquiv
  continuous_toFun := ((continuous_apply b).comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_pi fun y => continuous_subtype_val.const_smul (s.r y)).subtype_mk _

end Transport

theorem weight_contractible (O : Orbit G) (b : O.T) [Finite (Stab G b)] :
    ContractibleSpace (Weight O (EFin G)) :=
  ((canonicalTransport O b).weights (X:=EFin G)).contractibleSpace_iff.mpr
    (EFin.contractible_fixed (Stab G b))

theorem weight_empty (O : Orbit G) (b : O.T) [Infinite (Stab G b)] :
    IsEmpty (Weight O (EFin G)) :=
  ⟨fun v => (EFin.empty_fixed (Stab G b)).false ((canonicalTransport O b).weightEquiv v)⟩

end Bost.Coeff
