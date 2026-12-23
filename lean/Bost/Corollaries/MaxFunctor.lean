module

public import Bost.Corollaries.MaxCrossed
public import Bost.Statement.Algebra

@[expose] public section

noncomputable section
open MeasureTheory MeasureTheory.Measure

namespace Bost.Corollaries

open LocallyCompact LocallyCompact.HaarCrossedProduct Analytic Statement

universe u v

theorem starModule_real (𝕜 : Type) [RCLike 𝕜] (A : Type*) [AddCommGroup A] [StarAddMonoid A]
    [Module 𝕜 A] [Module ℝ A] [IsScalarTower ℝ 𝕜 A] [StarModule 𝕜 A] : StarModule ℝ A where
  star_smul r a := by
    rw [star_trivial r, RCLike.real_smul_eq_coe_smul (K := 𝕜),
      RCLike.real_smul_eq_coe_smul (K := 𝕜), star_smul, RCLike.star_def, RCLike.conj_ofReal]

instance {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] (B : GAlgebra.{u} 𝕜 G) :
    StarModule ℝ B.carrier :=
  starModule_real 𝕜 B.carrier

section Hom

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [T2Space G] [LocallyCompactSpace G]
  (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]
  {A B C : Type u}
  [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [NormedSpace ℝ A] [IsScalarTower ℝ 𝕜 A]
  [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A]
  [StarRing A] [CStarRing A] [StarModule ℝ A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
  [NonUnitalNormedRing B] [NormedSpace 𝕜 B] [NormedSpace ℝ B] [IsScalarTower ℝ 𝕜 B]
  [IsScalarTower ℝ B B] [SMulCommClass ℝ B B] [CompleteSpace B]
  [StarRing B] [CStarRing B] [StarModule ℝ B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B]
  [NonUnitalNormedRing C] [NormedSpace 𝕜 C] [NormedSpace ℝ C] [IsScalarTower ℝ 𝕜 C]
  [IsScalarTower ℝ C C] [SMulCommClass ℝ C C] [CompleteSpace C]
  [StarRing C] [CStarRing C] [StarModule ℝ C] [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C]
  {α : IsometricAction 𝕜 G A} [α.StronglyContinuous] [α.PreservesStar]
  {β : IsometricAction 𝕜 G B} [β.StronglyContinuous] [β.PreservesStar]
  {γ : IsometricAction 𝕜 G C} [γ.StronglyContinuous] [γ.PreservesStar]

theorem crossedStarHom_eq_id (φ : A →⋆ₙₐ[𝕜] A) (hφ : ∀ a, ‖φ a‖ ≤ ‖a‖)
    (he : ∀ g a, φ (α g a) = α g (φ a)) (h : ∀ a, φ a = a) :
    crossedStarHom μ φ hφ he = NonUnitalStarAlgHom.id 𝕜 _ :=
  NonUnitalStarAlgHom.ext fun a => HaarCrossedProduct.ext
    ((coe_mapCoefficients (μ := μ) φ.toNonUnitalAlgHom (continuous_of_contractive φ hφ) he a).trans
      (Filter.Eventually.of_forall fun g => h (a g)))

theorem crossedStarHom_comp (φ : A →⋆ₙₐ[𝕜] B) (hφ : ∀ a, ‖φ a‖ ≤ ‖a‖)
    (he : ∀ g a, φ (α g a) = β g (φ a)) (ψ : B →⋆ₙₐ[𝕜] C) (hψ : ∀ a, ‖ψ a‖ ≤ ‖a‖)
    (he' : ∀ g a, ψ (β g a) = γ g (ψ a)) (hψφ : ∀ a, ‖ψ.comp φ a‖ ≤ ‖a‖)
    (he'' : ∀ g a, ψ.comp φ (α g a) = γ g (ψ.comp φ a)) :
    crossedStarHom μ (ψ.comp φ) hψφ he'' =
      (crossedStarHom μ ψ hψ he').comp (crossedStarHom μ φ hφ he) := by
  refine NonUnitalStarAlgHom.ext fun a => HaarCrossedProduct.ext ?_
  have h1 : (crossedStarHom μ (ψ.comp φ) hψφ he'' a : G → C) =ᵐ[μ] fun g => ψ (φ (a g)) :=
    coe_mapCoefficients (μ := μ) _ _ he'' a
  have h2 : (crossedStarHom μ ψ hψ he' (crossedStarHom μ φ hφ he a) : G → C) =ᵐ[μ]
      fun g => ψ ((crossedStarHom μ φ hφ he a : G → B) g) :=
    coe_mapCoefficients (μ := μ) _ _ he' _
  have h3 : (crossedStarHom μ φ hφ he a : G → B) =ᵐ[μ] fun g => φ (a g) :=
    coe_mapCoefficients (μ := μ) _ _ he a
  filter_upwards [h1, h2, h3] with g e1 e2 e3
  rw [NonUnitalStarAlgHom.comp_apply, e1, e2, e3]

end Hom

section Functor

variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜] [NeZero (BottData.d 𝕜)]
  {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [T2Space G] [LocallyCompactSpace G]
  (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]
  (X Y Z : GAlgebra.{u} 𝕜 G) [X.action.StronglyContinuous] [X.action.PreservesStar]
  [Y.action.StronglyContinuous] [Y.action.PreservesStar]
  [Z.action.StronglyContinuous] [Z.action.PreservesStar]

def maxCrossedK (φ : X.carrier →⋆ₙₐ[𝕜] Y.carrier) (hφ : ∀ a, ‖φ a‖ ≤ ‖a‖)
    (he : ∀ g a, φ (X.action g a) = Y.action g (φ a)) (j : ℤ) :
    NonUnitalK 𝕜 (I := MaxCStar 𝕜 (HaarCrossedProduct X.action μ)) j →+
      NonUnitalK 𝕜 (I := MaxCStar 𝕜 (HaarCrossedProduct Y.action μ)) j :=
  envelopeK (crossedStarHom μ φ hφ he) (norm_crossedStarHom_le μ φ hφ he) j

theorem maxCrossedK_id (j : ℤ) :
    maxCrossedK μ X X (NonUnitalStarAlgHom.id 𝕜 _) (fun _ => le_rfl) (fun _ _ => rfl) j =
      AddMonoidHom.id _ :=
  (envelopeK_congr _ (fun _ => le_rfl) (crossedStarHom_eq_id μ _ _ _ fun _ => rfl) j).trans
    (envelopeK_id j)

theorem maxCrossedK_comp (φ : X.carrier →⋆ₙₐ[𝕜] Y.carrier) (hφ : ∀ a, ‖φ a‖ ≤ ‖a‖)
    (he : ∀ g a, φ (X.action g a) = Y.action g (φ a)) (ψ : Y.carrier →⋆ₙₐ[𝕜] Z.carrier)
    (hψ : ∀ a, ‖ψ a‖ ≤ ‖a‖) (he' : ∀ g a, ψ (Y.action g a) = Z.action g (ψ a))
    (hψφ : ∀ a, ‖ψ.comp φ a‖ ≤ ‖a‖) (he'' : ∀ g a, ψ.comp φ (X.action g a) = Z.action g (ψ.comp φ a))
    (j : ℤ) :
    maxCrossedK μ X Z (ψ.comp φ) hψφ he'' j =
      (maxCrossedK μ Y Z ψ hψ he' j).comp (maxCrossedK μ X Y φ hφ he j) :=
  (envelopeK_congr _ _ (crossedStarHom_comp μ φ hφ he ψ hψ he' hψφ he'') j).trans
    (envelopeK_comp _ (norm_crossedStarHom_le μ φ hφ he) _ (norm_crossedStarHom_le μ ψ hψ he') j)

theorem comparisonK_maxCrossedK (φ : X.carrier →⋆ₙₐ[𝕜] Y.carrier) (hφ : ∀ a, ‖φ a‖ ≤ ‖a‖)
    (he : ∀ g a, φ (X.action g a) = Y.action g (φ a)) (hc : Continuous φ.toNonUnitalAlgHom)
    (hc' : Continuous (mapCoefficients (μ := μ) φ.toNonUnitalAlgHom hc he)) (j : ℤ) :
    (comparisonK 𝕜 (HaarCrossedProduct Y.action μ) j).comp
        (nonUnitalKComparisonMap (E := HaarCrossedProduct X.action μ)
          (R := HaarCrossedProduct Y.action μ)
          (mapCoefficients (μ := μ) φ.toNonUnitalAlgHom hc he) hc' j) =
      (maxCrossedK μ X Y φ hφ he j).comp (comparisonK 𝕜 (HaarCrossedProduct X.action μ) j) := by
  have key : (crossedStarHom μ φ hφ he).toNonUnitalAlgHom =
      mapCoefficients (μ := μ) φ.toNonUnitalAlgHom hc he :=
    NonUnitalAlgHom.ext fun a => crossedStarHom_apply μ φ hφ he a
  have hcs : Continuous (crossedStarHom μ φ hφ he).toNonUnitalAlgHom :=
    continuous_of_contractive _ (norm_crossedStarHom_le μ φ hφ he)
  rw [← kmap_congr hcs hc' key j]
  exact comparisonK_natural (crossedStarHom μ φ hφ he) (norm_crossedStarHom_le μ φ hφ he) hcs j

end Functor

end Bost.Corollaries
