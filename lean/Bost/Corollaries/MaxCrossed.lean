module

public import Bost.Corollaries.EnvelopeK
public import Bost.Corollaries.MaxSplit
public import Bost.Corollaries.HaarUnit
public import Bost.LocallyCompact.HaarInvolution
public import Bost.LocallyCompact.HaarHomotopyFamily
public import Bost.LocallyCompact.HaarSplitExact

@[expose] public section

noncomputable section
open Filter Topology MeasureTheory MeasureTheory.Measure

namespace Bost.Corollaries

open LocallyCompact LocallyCompact.HaarCrossedProduct Analytic

universe u v

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [T2Space G] [LocallyCompactSpace G]
  (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]
  {A B : Type u}
  [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [NormedSpace ℝ A] [IsScalarTower ℝ 𝕜 A]
  [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A]
  [StarRing A] [CStarRing A] [StarModule ℝ A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
  [NonUnitalNormedRing B] [NormedSpace 𝕜 B] [NormedSpace ℝ B] [IsScalarTower ℝ 𝕜 B]
  [IsScalarTower ℝ B B] [SMulCommClass ℝ B B] [CompleteSpace B]
  [StarRing B] [CStarRing B] [StarModule ℝ B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B]
  {α : IsometricAction 𝕜 G A} [α.StronglyContinuous] [α.PreservesStar]
  {β : IsometricAction 𝕜 G B} [β.StronglyContinuous] [β.PreservesStar]

theorem continuous_of_contractive {X Y : Type*} [NonUnitalNormedRing X] [NormedSpace 𝕜 X]
    [NonUnitalNormedRing Y] [NormedSpace 𝕜 Y] [StarRing X] [StarRing Y]
    (φ : X →⋆ₙₐ[𝕜] Y) (hφ : ∀ a, ‖φ a‖ ≤ ‖a‖) : Continuous φ :=
  AddMonoidHomClass.continuous_of_bound φ 1 fun a => by rw [one_mul]; exact hφ a

theorem mapCoefficients_star (φ : A →⋆ₙₐ[𝕜] B) (hφ : ∀ a, ‖φ a‖ ≤ ‖a‖)
    (he : ∀ g a, φ (α g a) = β g (φ a)) (a : HaarCrossedProduct α μ) :
    mapCoefficients (μ := μ) φ.toNonUnitalAlgHom (continuous_of_contractive φ hφ) he (star a) =
      star (mapCoefficients (μ := μ) φ.toNonUnitalAlgHom (continuous_of_contractive φ hφ) he a) := by
  apply HaarCrossedProduct.ext
  have h1 := coe_mapCoefficients (μ := μ) φ.toNonUnitalAlgHom
    (continuous_of_contractive φ hφ) he (star a)
  have h2 := HaarCrossedProduct.coe_star β μ
    (mapCoefficients (μ := μ) φ.toNonUnitalAlgHom (continuous_of_contractive φ hφ) he a)
  have h3 := HaarCrossedProduct.coe_star α μ a
  have h4 := starRepresentative_congr β μ (coe_mapCoefficients (μ := μ) φ.toNonUnitalAlgHom
    (continuous_of_contractive φ hφ) he a)
  filter_upwards [h1, h2, h3, h4] with g e1 e2 e3 e4
  rw [e1, e2, e4, e3]
  simp only [starRepresentative, RCLike.real_smul_eq_coe_smul (K := 𝕜)]
  change φ (_ • α g (star (a g⁻¹))) = _
  rw [map_smul, he, map_star]
  rfl

def crossedStarHom (φ : A →⋆ₙₐ[𝕜] B) (hφ : ∀ a, ‖φ a‖ ≤ ‖a‖)
    (he : ∀ g a, φ (α g a) = β g (φ a)) :
    HaarCrossedProduct α μ →⋆ₙₐ[𝕜] HaarCrossedProduct β μ :=
  { mapCoefficients (μ := μ) φ.toNonUnitalAlgHom (continuous_of_contractive φ hφ) he with
    map_star' := mapCoefficients_star μ φ hφ he }

theorem crossedStarHom_apply (φ : A →⋆ₙₐ[𝕜] B) (hφ : ∀ a, ‖φ a‖ ≤ ‖a‖)
    (he : ∀ g a, φ (α g a) = β g (φ a)) (a : HaarCrossedProduct α μ) :
    crossedStarHom μ φ hφ he a =
      mapCoefficients (μ := μ) φ.toNonUnitalAlgHom (continuous_of_contractive φ hφ) he a := rfl

theorem norm_crossedStarHom_le (φ : A →⋆ₙₐ[𝕜] B) (hφ : ∀ a, ‖φ a‖ ≤ ‖a‖)
    (he : ∀ g a, φ (α g a) = β g (φ a)) (a : HaarCrossedProduct α μ) :
    ‖crossedStarHom μ φ hφ he a‖ ≤ ‖a‖ :=
  norm_mapCoefficients_le _ _ he hφ a

variable [BottData 𝕜] [NeZero (BottData.d 𝕜)]

theorem maxCrossedK_homotopy (f : unitInterval → (A →⋆ₙₐ[𝕜] B))
    (hf : Continuous fun p : unitInterval × A => f p.1 p.2) (hn : ∀ t a, ‖f t a‖ ≤ ‖a‖)
    (he : ∀ t g a, f t (α g a) = β g (f t a)) (j : ℤ) :
    envelopeK (crossedStarHom μ (f 0) (hn 0) (he 0)) (norm_crossedStarHom_le μ _ _ _) j =
      envelopeK (crossedStarHom μ (f 1) (hn 1) (he 1)) (norm_crossedStarHom_le μ _ _ _) j :=
  envelopeK_homotopy (fun t => crossedStarHom μ (f t) (hn t) (he t))
    (fun _ => norm_crossedStarHom_le μ _ _ _)
    (fun a => continuous_familyAt_apply (μ := μ) (fun t => (f t).toNonUnitalAlgHom) hf hn he a) j

section Split

variable {I E Q : Type u}
  [NonUnitalNormedRing I] [NormedSpace 𝕜 I] [NormedSpace ℝ I] [IsScalarTower ℝ 𝕜 I]
  [IsScalarTower ℝ I I] [SMulCommClass ℝ I I] [CompleteSpace I]
  [StarRing I] [CStarRing I] [StarModule ℝ I] [IsScalarTower 𝕜 I I] [SMulCommClass 𝕜 I I]
  [NonUnitalNormedRing E] [NormedSpace 𝕜 E] [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E]
  [IsScalarTower ℝ E E] [SMulCommClass ℝ E E] [CompleteSpace E]
  [StarRing E] [CStarRing E] [StarModule ℝ E] [IsScalarTower 𝕜 E E] [SMulCommClass 𝕜 E E]
  [NonUnitalNormedRing Q] [NormedSpace 𝕜 Q] [NormedSpace ℝ Q] [IsScalarTower ℝ 𝕜 Q]
  [IsScalarTower ℝ Q Q] [SMulCommClass ℝ Q Q] [CompleteSpace Q]
  [StarRing Q] [CStarRing Q] [StarModule ℝ Q] [IsScalarTower 𝕜 Q Q] [SMulCommClass 𝕜 Q Q]
  {αI : IsometricAction 𝕜 G I} [αI.StronglyContinuous] [αI.PreservesStar]
  {αE : IsometricAction 𝕜 G E} [αE.StronglyContinuous] [αE.PreservesStar]
  {αQ : IsometricAction 𝕜 G Q} [αQ.StronglyContinuous] [αQ.PreservesStar]
  (i : I →⋆ₙₐ[𝕜] E) (q : E →⋆ₙₐ[𝕜] Q) (s : Q →⋆ₙₐ[𝕜] E)
  (hi : ∀ a, ‖i a‖ = ‖a‖) (hq : ∀ b, ‖q b‖ ≤ ‖b‖) (hs : ∀ z, ‖s z‖ ≤ ‖z‖)
  (ci : ∀ g a, i (αI g a) = αE g (i a)) (cq : ∀ g a, q (αE g a) = αQ g (q a))
  (cs : ∀ g a, s (αQ g a) = αE g (s a))
  (hsplit : ∀ z, q (s z) = z) (hzero : ∀ a, q (i a) = 0)
  (hlift : ∀ b, q b = 0 → ∃ a, i a = b)

omit [BottData 𝕜] [NeZero (BottData.d 𝕜)] in
theorem norm_crossedStarHom_isometric (a : HaarCrossedProduct αI μ) :
    ‖crossedStarHom μ i (fun a => (hi a).le) ci a‖ = ‖a‖ :=
  (isometry_mapCoefficients_of_isometry i.toNonUnitalAlgHom hi ci (μ := μ)).norm_map_of_map_zero
    (map_zero _) a

variable [NeZero (BottData.c 𝕜)] (l : Filter I) (hl : l.IsApproximateUnit)
  (hN : ∀ᶠ e in l, ‖e‖ ≤ 1)

def maxCrossedSplitK (j : ℤ) :
    NonUnitalK 𝕜 (I := MaxCStar 𝕜 (HaarCrossedProduct αE μ)) j ≃+
      NonUnitalK 𝕜 (I := MaxCStar 𝕜 (HaarCrossedProduct αI μ)) j ×
        NonUnitalK 𝕜 (I := MaxCStar 𝕜 (HaarCrossedProduct αQ μ)) j :=
  haveI : l.NeBot := hl.neBot
  let sL : Q →L[𝕜] E :=
    { toFun := s, map_add' := map_add s, map_smul' := map_smul s,
      cont := continuous_of_contractive s hs }
  maxSplitK (i := crossedStarHom μ i (fun a => (hi a).le) ci) (q := crossedStarHom μ q hq cq)
    (s := crossedStarHom μ s hs cs) (norm_crossedStarHom_isometric μ i hi ci)
    (norm_crossedStarHom_le μ q hq cq) (norm_crossedStarHom_le μ s hs cs)
    (mapCoefficients_split q.toNonUnitalAlgHom s.toNonUnitalAlgHom
      (continuous_of_contractive q hq) (continuous_of_contractive s hs) cq cs hsplit)
    (mapCoefficients_split_zero i.toNonUnitalAlgHom q.toNonUnitalAlgHom hi
      (continuous_of_contractive q hq) ci cq hzero)
    (exists_mapCoefficients_preimage_of_split i.toNonUnitalAlgHom q.toNonUnitalAlgHom hi
      (continuous_of_contractive q hq) ci cq sL hsplit hzero hlift)
    (unitFilter μ αI l) (eventually_norm_unitFilter_le μ αI hN) (tendsto_unitFilter μ αI hl hN) j

end Split

end Bost.Corollaries
