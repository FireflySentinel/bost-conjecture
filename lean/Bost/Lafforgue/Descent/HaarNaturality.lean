module

public import Bost.LocallyCompact.HaarPairOperators
public import Bost.Lafforgue.Descent.LpLift
public import Bost.Analytic.RelativeK
public import Bost.Analytic.RelativeRepresentatives
public import Bost.Analytic.NonUnitalComparison

@[expose] public section

noncomputable section
open MeasureTheory MeasureTheory.Measure ContinuousLinearMap Filter
open Bost.LocallyCompact Bost.Analytic Bost.TopK Bost.Spec

namespace Bost.Lafforgue

variable {G V W Z V' W' Z' : Type*} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [NormedAddCommGroup V] [NormedAddCommGroup W] [NormedAddCommGroup Z]
  [NormedAddCommGroup V'] [NormedAddCommGroup W'] [NormedAddCommGroup Z']
  [NormedSpace ℂ V] [NormedSpace ℂ W] [NormedSpace ℂ Z]
  [NormedSpace ℂ V'] [NormedSpace ℂ W'] [NormedSpace ℂ Z']
  [NormedSpace ℝ Z] [IsScalarTower ℝ ℂ Z] [CompleteSpace Z]
  [NormedSpace ℝ Z'] [IsScalarTower ℝ ℂ Z'] [CompleteSpace Z']
  (μ : Measure G) [IsMulLeftInvariant μ] [SFinite μ] (L : ContinuousLength G)

theorem convolution_map (K : HaarBilinearKernel G ℂ V W Z) (K' : HaarBilinearKernel G ℂ V' W' Z')
    (f : V →L[ℂ] V') (g : W →L[ℂ] W') (h : Z →L[ℂ] Z')
    (hm : ∀ r s x y, h (K.action (r,s) x y) = K'.action (r,s) (f x) (g y))
    (x : Lp V 1 μ) (y : Lp W 1 μ) :
    h.compLpL 1 μ (K.convolution μ L x y) = K'.convolution μ L (f.compLpL 1 μ x) (g.compLpL 1 μ y) := by
  apply Lp.ext
  refine ((h.coeFn_compLpL (K.convolution μ L x y)).trans
    ((K.convolution_ae μ L x y).mono fun _ hz => congrArg h hz)).trans ?_
  refine EventuallyEq.trans ?_ ((K'.convolution_ae μ L _ _).trans
    (haarWeightedBilinear_congr μ L K'.eval (f.coeFn_compLpL x) (g.coeFn_compLpL y))).symm
  filter_upwards [(K.integral_estimate μ L (L1.integrable_coeFn x) (L1.integrable_coeFn y)).1.prod_left_ae] with t ht
  change h (∫ r, haarWeightedPairKernel L K.eval x y (r,t) ∂μ) =
    ∫ r, haarWeightedPairKernel L K'.eval (fun r => f (x r)) (fun r => g (y r)) (r,t) ∂μ
  rw [← h.integral_comp_comm ht]
  apply integral_congr_ae (ae_of_all _ fun r => ?_)
  change h (haarWeightRatio L r (r⁻¹*t) • K.action (r,r⁻¹*t) (x r) (y (r⁻¹*t))) =
    haarWeightRatio L r (r⁻¹*t) • K'.action (r,r⁻¹*t) (f (x r)) (g (y (r⁻¹*t)))
  rw [map_smul_of_tower h, hm]

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [BorelSpace G]
    [μ.IsMulLeftInvariant] [SFinite μ] in
theorem compLpL_intertwine (f : V →L[ℂ] V') (T : V →L[ℂ] V) (S : V' →L[ℂ] V')
    (hf : ∀ v, f (T v) = S (f v)) (v : Lp V 1 μ) :
    f.compLpL 1 μ (T.compLpL 1 μ v) = S.compLpL 1 μ (f.compLpL 1 μ v) := by
  apply Lp.ext
  filter_upwards [f.coeFn_compLpL (T.compLpL 1 μ v), T.coeFn_compLpL v,
    S.coeFn_compLpL (f.compLpL 1 μ v), f.coeFn_compLpL v] with r h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₃, h₄, hf]


omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [BorelSpace G]
    [μ.IsMulLeftInvariant] [SFinite μ] in
theorem compLpL_id_apply (v : Lp V 1 μ) : (ContinuousLinearMap.id ℂ V).compLpL 1 μ v = v := by
  apply Lp.ext
  exact ((ContinuousLinearMap.id ℂ V).coeFn_compLpL v).mono fun _ h => h


open scoped Classical

def NormalizedFamilyVanish {𝕜 : Type} {E B : Type*}
    [RCLike 𝕜] [BottData 𝕜] [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)]
    [NonUnitalNormedRing E] [NormedSpace 𝕜 E] [IsScalarTower 𝕜 E E] [SMulCommClass 𝕜 E E]
    [NonUnitalNormedRing B] [NormedSpace 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B]
    (F : BanachUnitization 𝕜 E →A[𝕜] BanachUnitization 𝕜 B) (j : ℤ) : Prop :=
  ∀ a (p : Family 𝕜 (BanachUnitization 𝕜 E) j a),
    IsNormalized (scalarQuotient 𝕜 (I := E)) p →
    TopK.map F j (classAt a p) = 0

theorem nonUnitalK_subsingleton_of_normalized_family_lift {𝕜 : Type} {B : Type*}
    [RCLike 𝕜] [BottData 𝕜] [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)]
    [NonUnitalNormedRing B] [NormedSpace 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B]
    (E : ℕ → Type*) [∀ n, NonUnitalNormedRing (E n)] [∀ n, NormedSpace 𝕜 (E n)]
    [∀ n, IsScalarTower 𝕜 (E n) (E n)] [∀ n, SMulCommClass 𝕜 (E n) (E n)]
    (F : ∀ n, BanachUnitization 𝕜 (E n) →A[𝕜] BanachUnitization 𝕜 B)
    (hF : ∀ n, (scalarQuotient 𝕜 (I := B)).comp (F n) = scalarQuotient 𝕜 (I := E n)) (j : ℤ)
    (hlift : ∀ {a}, ∀ p : Family 𝕜 (BanachUnitization 𝕜 B) j a,
      ∃ (n : ℕ) (q : Family 𝕜 (BanachUnitization 𝕜 (E n)) j a),
        GenLoop.Homotopic p (onFamily (F n) q))
    (hzero : ∀ n, NormalizedFamilyVanish (F n) j) :
    Subsingleton (NonUnitalK 𝕜 (I := B) j) := by
  refine subsingleton_of_forall_eq 0 fun x => ?_
  obtain ⟨a, p, hp⟩ := exists_family x.val
  obtain ⟨n, q, hq⟩ := hlift p
  let f := F n
  have hmap : TopK.map f j (classOf q) = x.val := by
    rw [map_classOf, hp]
    exact (classOf_hom hq).symm
  have hscalar : TopK.map (scalarQuotient 𝕜 (I := E n)) j (classOf q) = 0 := by
    rw [← hF n, TopK.map_comp, AddMonoidHom.comp_apply, hmap, AddMonoidHom.mem_ker.mp x.property]
  obtain ⟨b, r, hr, he⟩ := relativeK_normalized_family (scalarQuotient 𝕜 (I := E n))
    (scalarSection 𝕜) (scalarQuotient_section 𝕜) (classOf q) hscalar
  have hvan : TopK.map f j (classAt b r) = 0 := hzero n b r hr
  rw [classAt_family b r, he, hmap] at hvan
  exact Subtype.ext hvan

end Bost.Lafforgue
