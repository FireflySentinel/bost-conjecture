import Bost.Proper.Inversions
import Bost.Proper.Homotopy
import Bost.DL.Single

/-! # The classifying complex for the family of finite subgroups -/
noncomputable section
open scoped Classical
namespace Bost.Proper
variable {G : Type*}

namespace Flag
variable [Group G]

theorem symm_smul (g : G) (x : Simplex G) : realization.symm (g • x) = g • realization.symm x := by
  apply realization.injective
  rw [Homeomorph.apply_symm_apply,realization_smul,Homeomorph.apply_symm_apply]

def fixedEquiv (U : Subgroup G) : DL.Fixed (Nerve G) U ≃ₜ Fixed U where
  toFun x := ⟨realization x.val,fun g hg =>
    (realization_smul g x.val).symm.trans (congrArg realization (x.property g hg))⟩
  invFun x := ⟨realization.symm x.val,fun g hg =>
    (symm_smul g x.val).symm.trans (congrArg realization.symm (x.property g hg))⟩
  left_inv x := Subtype.ext (realization.symm_apply_apply x.val)
  right_inv x := Subtype.ext (realization.apply_symm_apply x.val)
  continuous_toFun := (realization.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (realization.symm.continuous.comp continuous_subtype_val).subtype_mk _

theorem contractible (U : Subgroup G) [Finite U] : ContractibleSpace (DL.Fixed (Nerve G) U) :=
  (fixedEquiv U).contractibleSpace_iff.mpr (contractible_fixed U)

theorem empty (U : Subgroup G) [Infinite U] : IsEmpty (DL.Fixed (Nerve G) U) :=
  ⟨fun x => (empty_fixed U).false (fixedEquiv U x)⟩

theorem stabilizer_finite (x : Nerve G) : Finite (MulAction.stabilizer G x) := by
  let U := MulAction.stabilizer G x
  have h := fixedEquiv U ⟨x,fun _ hg => hg⟩
  exact EFin.finite_of_fixed U ⟨h.val.val,fun g hg => congrArg Simplex.val (h.property g hg)⟩

end Flag
end Bost.Proper
