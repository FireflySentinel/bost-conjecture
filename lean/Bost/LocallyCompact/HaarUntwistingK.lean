module

public import Bost.LocallyCompact.HaarUntwisting
public import Bost.Analytic.EquivariantCrossedK

@[expose] public section

noncomputable section
open MeasureTheory MeasureTheory.Measure Bost.Analytic

namespace Bost.LocallyCompact.CoefficientUntwisting

def nonUnitalK_equiv_of_inverse {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜] [NeZero (BottData.d 𝕜)]
    {X Y : Type*} [NonUnitalNormedRing X] [NormedSpace 𝕜 X] [IsScalarTower 𝕜 X X] [SMulCommClass 𝕜 X X]
    [NonUnitalNormedRing Y] [NormedSpace 𝕜 Y] [IsScalarTower 𝕜 Y Y] [SMulCommClass 𝕜 Y Y]
    (j : ℤ) (f : X →ₙₐ[𝕜] Y) (g : Y →ₙₐ[𝕜] X) (hf : Continuous f) (hg : Continuous g)
    (hgf : g.comp f = NonUnitalAlgHom.id 𝕜 X) (hfg : f.comp g = NonUnitalAlgHom.id 𝕜 Y) :
    NonUnitalK 𝕜 (I := X) j ≃+ NonUnitalK 𝕜 (I := Y) j := by
  let F := nonUnitalKComparisonMap f hf j
  let R := nonUnitalKComparisonMap g hg j
  exact
    { toFun := F
      invFun := R
      map_add' := F.map_add
      left_inv x := by
        have h := (nonUnitalKComparisonMap_comp j f g hf hg (hg.comp hf)).symm.trans
          ((nonUnitalKComparisonMap_congr j hgf (hg.comp hf) continuous_id).trans
            (nonUnitalKComparisonMap_id j continuous_id))
        exact DFunLike.congr_fun h x
      right_inv x := by
        have h := (nonUnitalKComparisonMap_comp j g f hg hf (hf.comp hg)).symm.trans
          ((nonUnitalKComparisonMap_congr j hfg (hf.comp hg) continuous_id).trans
            (nonUnitalKComparisonMap_id j continuous_id))
        exact DFunLike.congr_fun h x }

variable {𝕜 : Type} {G A : Type*} [RCLike 𝕜] [BottData 𝕜] [NeZero (BottData.d 𝕜)]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [NormedSpace ℝ A] [IsScalarTower ℝ 𝕜 A]
    [CompleteSpace A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A]
    [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
    {α β : IsometricAction 𝕜 G A} [α.StronglyContinuous] [β.StronglyContinuous]
    (T : CoefficientUntwisting α β) (μ : Measure G) [IsMulLeftInvariant μ] [SFinite μ]

omit [BottData 𝕜] [NeZero (BottData.d 𝕜)] in
def onHaarHom : HaarCrossedProduct α μ →ₙₐ[𝕜] HaarCrossedProduct β μ where
  __ := (T.onHaarEquiv μ).toLinearEquiv.toLinearMap
  map_zero' := (T.onHaarEquiv μ).map_zero
  map_mul' := T.onHaarEquiv_mul μ

omit [BottData 𝕜] [NeZero (BottData.d 𝕜)] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] in
omit [IsScalarTower ℝ 𝕜 A] in
theorem continuous_onHaarHom : Continuous (T.onHaarHom μ) := (T.onHaarEquiv μ).continuous

omit [BottData 𝕜] [NeZero (BottData.d 𝕜)] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] in
omit [IsScalarTower ℝ 𝕜 A] in
theorem onHaarHom_comp_symm : (T.symm.onHaarHom μ).comp (T.onHaarHom μ) = NonUnitalAlgHom.id 𝕜 _ := by
  apply NonUnitalAlgHom.ext
  exact T.onHaar_symm μ

def onHaarKEquiv (j : ℤ) : NonUnitalK 𝕜 (I := HaarCrossedProduct α μ) j ≃+
    NonUnitalK 𝕜 (I := HaarCrossedProduct β μ) j :=
  nonUnitalK_equiv_of_inverse (X := HaarCrossedProduct α μ) (Y := HaarCrossedProduct β μ)
    j (T.onHaarHom μ) (T.symm.onHaarHom μ) (T.continuous_onHaarHom μ)
    (T.symm.continuous_onHaarHom μ) (T.onHaarHom_comp_symm μ) (T.symm.onHaarHom_comp_symm μ)

end Bost.LocallyCompact.CoefficientUntwisting
