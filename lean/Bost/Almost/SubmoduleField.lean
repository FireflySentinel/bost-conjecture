module

public import Bost.Lafforgue.Homotopy.FieldPair

@[expose] public section

noncomputable section
open Set Topology

namespace Bost.Lafforgue.BanachField

variable {Z : Type*} [TopologicalSpace Z] {X : Z → Type*}
    [∀ z, NormedAddCommGroup (X z)] [∀ z, NormedSpace ℂ (X z)] [∀ z, CompleteSpace (X z)]
    (D : ∀ z, Submodule ℂ (X z)) {M : Type*} [AddCommGroup M] [Module ℂ M]

abbrev ofSubmodules (hD : ∀ z, IsClosed (D z : Set (X z))) (emb : ∀ z, M →ₗ[ℂ] D z)
    (hc : ∀ c : M, Continuous fun z => ‖emb z c‖) : BanachField Z where
  Fiber z := D z
  complete z := (hD z).completeSpace_coe
  Core := M
  emb := emb
  continuous_norm := hc

end Bost.Lafforgue.BanachField
