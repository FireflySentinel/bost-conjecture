module

public import Bost.Analytic.EquivariantQuasicentral
public import Bost.LocallyCompact.HaarModerateAverage

@[expose] public section

noncomputable section
open MeasureTheory MeasureTheory.Measure
open OAI.Quasicentral
open scoped CStarAlgebra

namespace Bost.LocallyCompact.HaarModerateWeight

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (α : IsometricAction ℂ G A) [α.StronglyContinuous] [α.PreservesStar]
    {μ : Measure G} [IsMulLeftInvariant μ] {K : Set G} (w : HaarModerateWeight μ K)

private def actionStarAlgEquiv (g : G) : A ≃⋆ₐ[ℂ] A where
  toStarRingEquiv :=
    { toRingEquiv := α g
      map_star' := IsometricAction.PreservesStar.map_star g }
  map_smul' := α.map_smul g

omit [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [PartialOrder A] [StarOrderedRing A] [α.StronglyContinuous] in
private theorem actionStarAlgEquiv_symm (g : G) : (actionStarAlgEquiv α g).symm = actionStarAlgEquiv α g⁻¹ := by
  apply StarAlgEquiv.ext
  intro x
  let u := actionStarAlgEquiv α g
  apply u.injective
  change u (u.symm x) = α g (α g⁻¹ x)
  calc
    _ = x := u.apply_symm_apply x
    _ = _ := by rw [← α.mul_apply,mul_inv_cancel,α.one_apply]

theorem uniform_logarithmicAverage_invariance {x : A} (hx : 0 ≤ x) {t : ℝ}
    (ht : 0 ≤ t) (n : ℕ) (g : G) (hg : g ∈ K) :
    ‖α g (logarithmicAverage w.factor t (w.averageAction α x) n)-
      logarithmicAverage w.factor t (w.averageAction α x) n‖ ≤ (n : ℝ)⁻¹ := by
  let u := actionStarAlgEquiv α g
  have h₁ : u (w.averageAction α x) ≤ w.factor • w.averageAction α x :=
    w.averageAction_dominates_translate α hx hg
  have h₂ : u.symm (w.averageAction α x) ≤ w.factor • w.averageAction α x := by
    rw [show u.symm=actionStarAlgEquiv α g⁻¹ from actionStarAlgEquiv_symm α g]
    exact w.averageAction_dominates_inverse α hx hg
  exact Bost.Analytic.logarithmicAverage_automorphism_sub_norm_le u (zero_le_one.trans w.factor_one_le)
    ht (w.averageAction_nonnegative α hx) n h₁ h₂

omit [IsTopologicalGroup G] in
omit [μ.IsMulLeftInvariant] in
theorem logarithmicAverage_mem_ideal (J : OAI.Pureness.ClosedStarIdeal A) {x : A}
    (hx : 0 ≤ x) (hJ : ∀ g, α g x ∈ J.ideal) {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    logarithmicAverage w.factor t (w.averageAction α x) n ∈ J.ideal := by
  have h : w.averageAction α x ∈ J.idealStarAlgebra := w.averageAction_mem_ideal α J x hJ
  change logarithmicAverage w.factor t (w.averageAction α x) n ∈ J.idealStarAlgebra
  unfold logarithmicAverage
  apply J.idealStarAlgebra.smul_mem
  apply J.idealStarAlgebra.sum_mem
  intro k hk
  exact nnreal_cfc_mem J.idealStarAlgebra J.isClosed _
    (J.idealStarAlgebra.smul_mem _ h)
    (smul_nonneg (mul_nonneg ht (pow_nonneg (zero_le_one.trans w.factor_one_le) _))
      (w.averageAction_nonnegative α hx))

end Bost.LocallyCompact.HaarModerateWeight
