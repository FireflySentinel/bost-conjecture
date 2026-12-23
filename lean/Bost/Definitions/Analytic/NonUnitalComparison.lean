module

public import Definitions.Analytic.RelativeK
public import Definitions.Analytic.UnitizedAlgebraMap

@[expose] public section

noncomputable section

open scoped Classical Topology.Homotopy

open WithLp Topology

namespace Bost.Analytic

section UnitizedComparison

variable {𝕜 : Type} [RCLike 𝕜] {E R : Type*}
    [NonUnitalNormedRing E] [NonUnitalNormedRing R]
    [NormedSpace 𝕜 E] [NormedSpace 𝕜 R]
    [IsScalarTower 𝕜 E E] [SMulCommClass 𝕜 E E]
    [IsScalarTower 𝕜 R R] [SMulCommClass 𝕜 R R]

def unitizationCoordinates (E : Type*) [NonUnitalNormedRing E] [NormedSpace 𝕜 E] :
    BanachUnitization 𝕜 E ≃ₜ 𝕜 × E :=
  (uniformEquiv_unitization_addEquiv_prod 𝕜 E).toHomeomorph.trans (homeomorphProd 1 𝕜 E)

variable (f : E →ₙₐ[𝕜] R)

variable [BottData 𝕜] [NeZero (BottData.d 𝕜)] (hc : Continuous f)

def unitizedComparisonContinuous : BanachUnitization 𝕜 E →A[𝕜] BanachUnitization 𝕜 R :=
  ⟨unitizedComparison f, by
    have he : (unitizationCoordinates R) ∘ unitizedComparison f =
        fun x => ((unitizationCoordinates E x).1, f (unitizationCoordinates E x).2) := by
      funext x
      apply Prod.ext
      · change (ofLp x).fst + 0 = (ofLp x).fst
        exact add_zero _
      · change 0 + f (ofLp x).snd = f (ofLp x).snd
        exact zero_add _
    apply (unitizationCoordinates R).isEmbedding.continuous_iff.mpr
    change Continuous ((unitizationCoordinates R) ∘ unitizedComparison f)
    rw [he]
    exact (unitizationCoordinates E).continuous.fst.prodMk
      (hc.comp (unitizationCoordinates E).continuous.snd)⟩

def nonUnitalKComparisonMap (j : ℤ) :
    NonUnitalK 𝕜 (I := E) j →+ NonUnitalK 𝕜 (I := R) j :=
  kernelMap _ _ (TopK.map (unitizedComparisonContinuous f hc) j) (AddMonoidHom.id _) (by
    have he : (scalarQuotient 𝕜 (I := R)).comp (unitizedComparisonContinuous f hc) =
        scalarQuotient 𝕜 (I := E) := by
      apply ContinuousAlgHom.ext
      intro x
      change (ofLp x).fst + 0 = (ofLp x).fst
      exact add_zero _
    rw [AddMonoidHom.id_comp]
    refine Eq.trans ?_ (congrArg (fun g => TopK.map g j) he)
    apply AddMonoidHom.ext
    intro x
    induction x using AddCommGroup.DirectLimit.induction_on with
    | ih a y =>
      obtain ⟨p, hp⟩ := Quotient.exists_rep y.toMul
      have hy : y = TopK.element p := congrArg Additive.ofMul hp.symm
      subst y
      simp only [TopK.map, AddMonoidHom.comp_apply, AddCommGroup.DirectLimit.map_apply_of]
      rfl)

end UnitizedComparison

end Bost.Analytic
