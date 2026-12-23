module

public import Bost.Analytic.InternalTensorCompletion

@[expose] public section

noncomputable section
open Set Topology UniformSpace ContinuousLinearMap

namespace Bost.Analytic.KasparovCycle

variable {G B C : Type*} [Group G] [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [NonUnitalCStarAlgebra C] [PartialOrder C] [StarOrderedRing C]
  {β : IsometricAction ℂ G B} {γ : IsometricAction ℂ G C}
  (c : KasparovCycle β γ) (hunit : c.representation 1 = 1)
  (M : HilbertModule ℂ B) (N : HilbertModule ℂ C)
  (F : c.balancedTensor hunit M →ₗ[ℂ] N.V)
  (hF : ∀ x y, N.inner (F x) (F y) = c.internalPairing hunit M x y)

def separatedIsometry : c.separatedTensor hunit M →ₗᵢ[ℂ] N.V := by
  let L := (c.tensorRadical hunit M).liftQ F (fun p hp => by
    have hz : N.inner (F p) (F p) = 0 := (hF p p).trans (hp p)
    have hn : ‖F p‖ ^ 2 = 0 := by rw [← N.inner_norm,hz,norm_zero]
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg (F p)]))
  refine ⟨L,?_⟩
  intro z
  induction z using Submodule.Quotient.induction_on with
  | _ p =>
    change ‖F p‖ = Real.sqrt ‖c.separatedPairing hunit M (Submodule.Quotient.mk p) (Submodule.Quotient.mk p)‖
    rw [c.separatedPairing_mk,← hF,N.inner_norm,Real.sqrt_sq (norm_nonneg _)]

def completedIsometry : c.completedTensor hunit M →ₗᵢ[ℂ] N.V := by
  let L := (c.separatedIsometry hunit M N F hF).toContinuousLinearMap
  let T := L.extend (c.tensorInclusion hunit M)
  refine ⟨T.toLinearMap,?_⟩
  apply isClosed_property (c.dense_tensorInclusion hunit M) (isClosed_eq T.continuous.norm continuous_norm)
  intro x
  change ‖T (c.tensorInclusion hunit M x)‖ = ‖c.tensorInclusion hunit M x‖
  rw [ContinuousLinearMap.extend_eq L (c.dense_tensorInclusion hunit M) (c.isUniformInducing_tensorInclusion hunit M)]
  exact ((c.separatedIsometry hunit M N F hF).norm_map x).trans (Completion.norm_coe x).symm

theorem completedIsometry_on_mk (p : c.balancedTensor hunit M) :
    c.completedIsometry hunit M N F hF (c.tensorInclusion hunit M (Submodule.Quotient.mk p)) = F p :=
  ContinuousLinearMap.extend_eq _ (c.dense_tensorInclusion hunit M) (c.isUniformInducing_tensorInclusion hunit M) _

theorem completedIsometry_inner (x y : c.completedTensor hunit M) :
    N.inner (c.completedIsometry hunit M N F hF x) (c.completedIsometry hunit M N F hF y) =
      c.completedPairing hunit M x y := by
  let e := c.completedIsometry hunit M N F hF
  have h (u v : c.separatedTensor hunit M) :
      N.inner (e (c.tensorInclusion hunit M u)) (e (c.tensorInclusion hunit M v)) =
        c.completedPairing hunit M (c.tensorInclusion hunit M u) (c.tensorInclusion hunit M v) := by
    induction u using Submodule.Quotient.induction_on with | _ p =>
    induction v using Submodule.Quotient.induction_on with | _ q =>
    rw [show e _=F p from c.completedIsometry_on_mk hunit M N F hF p,
      show e _=F q from c.completedIsometry_on_mk hunit M N F hF q]
    exact (hF p q).trans (((c.completedPairing_coe hunit M (Submodule.Quotient.mk p)
      (Submodule.Quotient.mk q)).trans (c.separatedPairing_mk hunit M p q)).symm)
  have hx (v : c.separatedTensor hunit M) :
      N.inner (e x) (e (c.tensorInclusion hunit M v))=c.completedPairing hunit M x (c.tensorInclusion hunit M v) :=
    isClosed_property (c.dense_tensorInclusion hunit M)
      (isClosed_eq (((N.pairingCLM.continuous.comp e.continuous)).clm_apply continuous_const)
        ((c.completedPairing hunit M).continuous.clm_apply continuous_const)) (fun u => h u v) x
  exact isClosed_property (c.dense_tensorInclusion hunit M)
    (isClosed_eq ((N.innerCLM (e x)).continuous.comp e.continuous)
      ((c.completedPairing hunit M x).continuous)) hx y

theorem completedIsometry_surjective (hD : DenseRange F) :
    Function.Surjective (c.completedIsometry hunit M N F hF) := by
  let e := c.completedIsometry hunit M N F hF
  have hRange : Set.range F ⊆ Set.range e := by
    rintro _ ⟨p,rfl⟩
    exact ⟨c.tensorInclusion hunit M (Submodule.Quotient.mk p),c.completedIsometry_on_mk hunit M N F hF p⟩
  have hClosed : IsClosed (Set.range e) := e.isometry.isClosedEmbedding.isClosed_range
  intro y
  have hy := (hD.mono hRange) y
  change y ∈ Set.range e
  rw [← hClosed.closure_eq]
  exact hy

def completedIsometryEquiv (hD : DenseRange F) : c.completedTensor hunit M ≃ₗᵢ[ℂ] N.V :=
  LinearIsometryEquiv.ofSurjective (c.completedIsometry hunit M N F hF)
    (c.completedIsometry_surjective hunit M N F hF hD)

end Bost.Analytic.KasparovCycle
