module

public import Bost.LocallyCompact.HaarFunctoriality

@[expose] public section

noncomputable section
open Filter MeasureTheory MeasureTheory.Measure

namespace Bost.LocallyCompact.HaarCrossedProduct

variable {𝕜 : Type} {G A B C : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [NormedSpace ℝ A] [IsScalarTower ℝ 𝕜 A]
    [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
    [NonUnitalNormedRing B] [NormedSpace 𝕜 B] [NormedSpace ℝ B] [IsScalarTower ℝ 𝕜 B]
    [IsScalarTower ℝ B B] [SMulCommClass ℝ B B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B]
    [NonUnitalNormedRing C] [NormedSpace 𝕜 C] [NormedSpace ℝ C] [IsScalarTower ℝ 𝕜 C]
    [IsScalarTower ℝ C C] [SMulCommClass ℝ C C] [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C]
    [CompleteSpace A] [CompleteSpace B] [CompleteSpace C]
    {α : IsometricAction 𝕜 G A} {β : IsometricAction 𝕜 G B} {γ : IsometricAction 𝕜 G C}
    [α.StronglyContinuous] [β.StronglyContinuous] [γ.StronglyContinuous]
    {μ : Measure G} [IsMulLeftInvariant μ] [SFinite μ]

omit [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] in
omit [IsScalarTower ℝ 𝕜 A] [IsScalarTower ℝ 𝕜 B] in
theorem mapCoefficients_congr {f g : A →ₙₐ[𝕜] B} (h : f=g)
    (hf : Continuous f) (hg : Continuous g)
    (hc : ∀ k a, f (α k a)=β k (f a)) (hd : ∀ k a, g (α k a)=β k (g a)) :
    mapCoefficients (μ := μ) f hf hc=mapCoefficients g hg hd := by
  subst g
  rfl

omit [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B]
    [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C] in
omit [IsScalarTower ℝ 𝕜 A] [IsScalarTower ℝ 𝕜 B] [IsScalarTower ℝ 𝕜 C] in
theorem mapCoefficients_comp
    (f : A →ₙₐ[𝕜] B) (g : B →ₙₐ[𝕜] C) (hf : Continuous f) (hg : Continuous g)
    (hc : ∀ k a, f (α k a)=β k (f a)) (hd : ∀ k b, g (β k b)=γ k (g b)) :
    mapCoefficients (μ := μ) (g.comp f) (hg.comp hf) (fun k a =>
      (congrArg g (hc k a)).trans (hd k (f a))) =
      (mapCoefficients (μ := μ) g hg hd).comp (mapCoefficients (μ := μ) f hf hc) := by
  apply NonUnitalAlgHom.ext
  intro a
  apply HaarCrossedProduct.ext
  filter_upwards [
    coe_mapCoefficients (g.comp f) (hg.comp hf) (fun k a =>
      (congrArg g (hc k a)).trans (hd k (f a))) a,
    coe_mapCoefficients (μ := μ) g hg hd (mapCoefficients (μ := μ) f hf hc a),
    coe_mapCoefficients f hf hc a] with k hComp hG hF
  exact hComp.trans ((congrArg g hF).symm.trans hG.symm)

omit [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] in
omit [IsScalarTower ℝ 𝕜 A] in
theorem mapCoefficients_id :
    mapCoefficients (α := α) (β := α) (μ := μ) (NonUnitalAlgHom.id 𝕜 A) continuous_id
      (fun _ _ => rfl) = NonUnitalAlgHom.id 𝕜 (HaarCrossedProduct α μ) := by
  apply NonUnitalAlgHom.ext
  intro a
  apply HaarCrossedProduct.ext
  exact coe_mapCoefficients (NonUnitalAlgHom.id 𝕜 A) continuous_id (fun _ _ => rfl) a

omit [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] in
omit [IsScalarTower ℝ 𝕜 A] [IsScalarTower ℝ 𝕜 B] in
theorem mapCoefficients_zero :
    mapCoefficients (α := α) (β := β) (μ := μ) (0 : A →ₙₐ[𝕜] B) continuous_const
      (fun k _ => (map_zero (β k)).symm) = 0 := by
  apply NonUnitalAlgHom.ext
  intro a
  apply HaarCrossedProduct.ext
  exact (coe_mapCoefficients (0 : A →ₙₐ[𝕜] B) continuous_const
    (fun k _ => (map_zero (β k)).symm) a).trans (HaarCrossedProduct.coe_zero.symm)

end Bost.LocallyCompact.HaarCrossedProduct
