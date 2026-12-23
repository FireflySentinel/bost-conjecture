module

public import Definitions.Analytic.NonUnitalComparison

public import Bost.Analytic.RelativeK
public import Bost.Analytic.UnitizedAlgebraMap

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

variable (f : E →ₙₐ[𝕜] R)

variable (hf : IsEmbedding f) (hs : Function.Surjective f)

def comparisonHomeomorph : E ≃ₜ R := by
  let e := Equiv.ofBijective f ⟨hf.injective, hs⟩
  refine ⟨e, hf.continuous, hf.continuous_iff.mpr ?_⟩
  have he : f ∘ e.invFun = id := funext e.apply_symm_apply
  rw [he]
  exact continuous_id

def unitizedComparisonHomeomorph : BanachUnitization 𝕜 E ≃ₜ BanachUnitization 𝕜 R :=
  (unitizationCoordinates E).trans
    (((Homeomorph.refl 𝕜).prodCongr (comparisonHomeomorph f hf hs)).trans
      (unitizationCoordinates R).symm)

theorem unitizedComparisonHomeomorph_apply (x : BanachUnitization 𝕜 E) :
    unitizedComparisonHomeomorph f hf hs x = unitizedComparison f x := by
  apply (unitizationCoordinates R).injective
  unfold unitizedComparisonHomeomorph
  simp only [Homeomorph.trans_apply, Homeomorph.apply_symm_apply]
  exact (congrArg Unitization.toProd (unitizedComparison_apply f x)).symm

def unitizedComparisonEquiv : BanachUnitization 𝕜 E ≃ₐ[𝕜] BanachUnitization 𝕜 R :=
  AlgEquiv.ofBijective (unitizedComparison f) (by
    have he : (unitizedComparisonHomeomorph f hf hs : BanachUnitization 𝕜 E →
        BanachUnitization 𝕜 R) = unitizedComparison f :=
      funext (unitizedComparisonHomeomorph_apply f hf hs)
    rw [← he]
    exact (unitizedComparisonHomeomorph f hf hs).bijective)

theorem continuous_unitizedComparison (hf' : Continuous f) :
    Continuous (unitizedComparison f) := by
  have hc : (unitizationCoordinates R) ∘ unitizedComparison f =
      fun x => ((unitizationCoordinates E x).1, f (unitizationCoordinates E x).2) := by
    funext x
    exact congrArg Unitization.toProd (unitizedComparison_apply f x)
  apply (unitizationCoordinates R).isEmbedding.continuous_iff.mpr
  rw [hc]
  exact (unitizationCoordinates E).continuous.fst.prodMk
    (hf'.comp (unitizationCoordinates E).continuous.snd)

omit f in
theorem continuous_unitizedComparison_family {X : Type*} [TopologicalSpace X]
    (f : X → E →ₙₐ[𝕜] R) (hf : Continuous fun z : X × E => f z.1 z.2) :
    Continuous fun z : X × BanachUnitization 𝕜 E => unitizedComparison (f z.1) z.2 := by
  apply (unitizationCoordinates R).isEmbedding.continuous_iff.mpr
  have he : (unitizationCoordinates R) ∘
      (fun z : X × BanachUnitization 𝕜 E => unitizedComparison (f z.1) z.2) =
        fun z => ((unitizationCoordinates E z.2).1, f z.1 (unitizationCoordinates E z.2).2) := by
    funext z
    exact congrArg Unitization.toProd (unitizedComparison_apply (f z.1) z.2)
  rw [he]
  have hc := (unitizationCoordinates E).continuous.comp
    (continuous_snd : Continuous fun z : X × BanachUnitization 𝕜 E => z.2)
  exact hc.fst.prodMk (hf.comp (continuous_fst.prodMk hc.snd))

theorem unitizedComparisonEquiv_eq :
    (unitizedComparisonEquiv f hf hs : BanachUnitization 𝕜 E → BanachUnitization 𝕜 R) =
      unitizedComparisonHomeomorph f hf hs :=
  (funext (unitizedComparisonHomeomorph_apply f hf hs)).symm

theorem unitizedComparisonEquiv_symm_eq :
    ((unitizedComparisonEquiv f hf hs).symm : BanachUnitization 𝕜 R →
        BanachUnitization 𝕜 E) = (unitizedComparisonHomeomorph f hf hs).symm := by
  funext x
  apply (unitizedComparisonHomeomorph f hf hs).injective
  rw [Homeomorph.apply_symm_apply]
  rw [← unitizedComparisonEquiv_eq f hf hs]
  exact (unitizedComparisonEquiv f hf hs).apply_symm_apply x

variable [BottData 𝕜] [NeZero (BottData.d 𝕜)] (hc : Continuous f)

theorem nonUnitalKComparison_square (j : ℤ) :
    (TopK.map (scalarQuotient 𝕜 (I := R)) j).comp
      (TopK.map (unitizedComparisonContinuous f hc) j) =
    (AddMonoidHom.id _).comp (TopK.map (scalarQuotient 𝕜 (I := E)) j) := by
  have he : (scalarQuotient 𝕜 (I := R)).comp (unitizedComparisonContinuous f hc) =
      scalarQuotient 𝕜 (I := E) :=
    ContinuousAlgHom.ext (unitizedComparison_square f)
  rw [← TopK.map_comp, he, AddMonoidHom.id_comp]

include hf hs in
theorem nonUnitalKComparisonMap_bijective (j : ℤ) :
    Function.Bijective (nonUnitalKComparisonMap f hc j) := by
  have he : Continuous (unitizedComparisonEquiv f hf hs) :=
    unitizedComparisonEquiv_eq f hf hs ▸ (unitizedComparisonHomeomorph f hf hs).continuous
  have he' : Continuous (unitizedComparisonEquiv f hf hs).symm :=
    unitizedComparisonEquiv_symm_eq f hf hs ▸ (unitizedComparisonHomeomorph f hf hs).symm.continuous
  have hb : Function.Bijective (TopK.map (unitizedComparisonContinuous f hc) j) :=
    (kEquivOfAlgEquiv (unitizedComparisonEquiv f hf hs) he he' j).bijective
  exact kernelMap_bijective _ _ _ (AddMonoidHom.id _) (nonUnitalKComparison_square f hc j)
    hb (fun _ _ h => h)

end UnitizedComparison

section FiniteSubgroup

variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜] [NeZero (BottData.d 𝕜)]
    {G E R : Type*} [Group G] [Fintype G]
    [NonUnitalNormedRing E] [NormedSpace 𝕜 E] [CompleteSpace E]
    [IsScalarTower 𝕜 E E] [SMulCommClass 𝕜 E E]
    [NonUnitalNormedRing R] [NormedSpace 𝕜 R] [IsScalarTower 𝕜 R R] [SMulCommClass 𝕜 R R]
    {α : IsometricAction 𝕜 G E} (compare : CrossedProduct α →ₙₐ[𝕜] R)
    (hcont : UniformContinuous compare)
    (hcoef : ∀ (a : CrossedProduct α) (g : G), ‖a g‖ ≤ ‖compare a‖)
    (hd : DenseRange compare)

def finiteGroupNonUnitalKEquiv (j : ℤ) :=
  let f : CrossedProduct α →+ R := AddMonoidHom.mk' compare (map_add compare)
  let he := finiteGroupAddComparison_closedEmbedding f hcont hcoef
  let hs : Function.Surjective compare := fun y => he.isClosed_range.closure_subset (hd y)
  AddEquiv.ofBijective (nonUnitalKComparisonMap compare hcont.continuous j)
    (nonUnitalKComparisonMap_bijective compare he.isEmbedding hs hcont.continuous j)

end FiniteSubgroup

end Bost.Analytic
