module

public import Bost.LocallyCompact.HaarTaggedMerge
public import Bost.LocallyCompact.HaarZeroDuration

@[expose] public section

noncomputable section
open Set MeasureTheory MeasureTheory.Measure WithLp Bost.Analytic
open scoped NNReal

namespace Bost.LocallyCompact.HaarWords

variable {𝕜 G A V : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [NormedSpace ℝ A] [IsScalarTower ℝ 𝕜 A]
  [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A]
  [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  (α : IsometricAction 𝕜 G A) [α.StronglyContinuous] {μ : Measure G} [SigmaFinite μ] [IsMulLeftInvariant μ]

local notation "A₁" => BanachUnitization 𝕜 A
local notation "B" => BanachUnitization 𝕜 (HaarCrossedProduct α μ)

private def actionCLM (g : G) : A₁ →L[𝕜] A₁ :=
  LinearMap.mkContinuous
    { toFun := unitizationAction α g
      map_add' := map_add (unitizationAction α g)
      map_smul' := (unitizationAction α).map_smul g } 1
    (fun x => by
      change ‖unitizationAction α g x‖ ≤ 1*‖x‖
      rw [one_mul,IsometricAction.norm_apply])

private theorem integral_coefficient_adjacent_core (p : B) (hp : p*p = p)
    (before after : List (HaarLabel G)) (L : HaarLabel G → A₁ →L[ℝ] V)
    (hL : StronglyMeasurable L ∨ ∀ a, Continuous (fun g => L g a))
    {M : ℝ} (hM : 0 ≤ M) (hbound : ∀ t, ‖L t‖ ≤ M) :
    let coeff := coefficient (unitizationAction α) (taggedCoefficient α p)
    (∫ g, L g (coeff (before++g::after)) ∂HaarLabel.measure μ) =
      ∫ z : HaarLabel G × HaarLabel G, L (HaarLabel.mul z.1 z.2) (coeff (before++z.1::z.2::after))
        ∂(HaarLabel.measure μ).prod (HaarLabel.measure μ) := by
  let coef := coefficient (unitizationAction α) (taggedCoefficient α p)
  let g₀ := HaarLabel.groupValue (endpoint before)
  let suffix := fun t : HaarLabel G => unitizationAction α (HaarLabel.groupValue t) (coef after)
  let left := (ContinuousLinearMap.mul 𝕜 A₁ (coef before)).comp (actionCLM α g₀)
  let right := fun t => (ContinuousLinearMap.mul 𝕜 A₁).flip (suffix t)
  let K := fun t => ((left.comp (right t)).restrictScalars ℝ)
  let T := fun t => (L t).comp (K t)
  have hK : Continuous K := by
    have hs : Continuous suffix :=
      (IsometricAction.StronglyContinuous.continuous_orbit (α := unitizationAction α)
        (coef after)).comp HaarLabel.continuous_groupValue
    have hr : Continuous right := (ContinuousLinearMap.mul 𝕜 A₁).flip.continuous.comp hs
    let compLeft : (A₁ →L[𝕜] A₁) → (A₁ →L[ℝ] A₁) := fun q => (left.comp q).restrictScalars ℝ
    have hcomp : Continuous compLeft := (ContinuousLinearMap.restrictScalarsIsometry 𝕜 A₁ A₁ ℝ ℝ).continuous.comp
      (continuous_const.clm_comp continuous_id)
    exact hcomp.comp hr
  have hnorm (g : HaarLabel G) : ‖T g‖ ≤ M*(‖coef before‖*‖coef after‖) := by
    refine (ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun a => ?_)
    change ‖L g (coef before*unitizationAction α g₀ (a*suffix g))‖ ≤ _
    refine ((L g).le_opNorm _).trans ?_
    have hright : ‖a*suffix g‖ ≤ ‖a‖*‖coef after‖ :=
      (norm_mul_le a (suffix g)).trans_eq (by simp only [suffix,IsometricAction.norm_apply])
    have he := norm_mul_le (coef before) (unitizationAction α g₀ (a*suffix g))
    rw [IsometricAction.norm_apply] at he
    have hmul := he.trans
      (mul_le_mul_of_nonneg_left hright (norm_nonneg _))
    exact (mul_le_mul (hbound g) hmul (norm_nonneg _) hM).trans_eq (by ring)
  have h : (∫ g, T g (taggedCoefficient α (p*p) g) ∂HaarLabel.measure μ) =
      ∫ z : HaarLabel G × HaarLabel G, T (HaarLabel.mul z.1 z.2) (taggedPairCoefficient α p p z)
        ∂(HaarLabel.measure μ).prod (HaarLabel.measure μ) := by
    rcases hL with hL|hL
    · have hc : Continuous (fun p : (A₁ →L[ℝ] V) × (A₁ →L[ℝ] A₁) => p.1.comp p.2) := by fun_prop
      have hT : StronglyMeasurable T := hc.comp_stronglyMeasurable
        (hL.prodMk (hK.comp_stronglyMeasurable HaarLabel.stronglyMeasurable_id))
      exact integral_taggedPair_merge α p p T hT (by positivity) hnorm
    · have hc : Continuous (fun z : HaarLabel G × A₁ => L z.1 z.2) :=
        continuous_prod_of_continuous_lipschitzWith' _ ⟨M,hM⟩
          (fun g => ContinuousLinearMap.lipschitzWith_of_opNorm_le (f := L g) (hbound g)) hL
      have hT : ∀ a, Continuous (fun g => T g a) := fun a =>
        hc.comp (continuous_id.prodMk (hK.clm_apply continuous_const))
      exact integral_taggedPair_merge_of_continuous_apply α p p T hT hnorm
  rw [hp] at h
  have hleft (g : HaarLabel G) : T g (taggedCoefficient α p g) = L g (coef (before++g::after)) := by
    rw [show coef (before++g::after) = coef before * unitizationAction α g₀
      (taggedCoefficient α p g * suffix g) from coefficient_append _ _ _ _]
    rfl
  have hright (z : HaarLabel G × HaarLabel G) : T (HaarLabel.mul z.1 z.2) (taggedPairCoefficient α p p z) =
      L (HaarLabel.mul z.1 z.2) (coef (before++z.1::z.2::after)) := by
    rw [show coef (before++z.1::z.2::after) = coef before * unitizationAction α g₀
      (taggedPairCoefficient α p p z * suffix (HaarLabel.mul z.1 z.2)) from coefficient_adjacent _ _ _ _ _ _]
    rfl
  simp_rw [hleft,hright] at h
  exact h

theorem integral_coefficient_adjacent (p : B) (hp : p*p = p)
    (before after : List (HaarLabel G)) (L : HaarLabel G → A₁ →L[ℝ] V)
    (hL : StronglyMeasurable L) {M : ℝ} (hM : 0 ≤ M) (hbound : ∀ t, ‖L t‖ ≤ M) :
    let coeff := coefficient (unitizationAction α) (taggedCoefficient α p)
    (∫ g, L g (coeff (before++g::after)) ∂HaarLabel.measure μ) =
      ∫ z : HaarLabel G × HaarLabel G, L (HaarLabel.mul z.1 z.2) (coeff (before++z.1::z.2::after))
        ∂(HaarLabel.measure μ).prod (HaarLabel.measure μ) :=
  integral_coefficient_adjacent_core α p hp before after L (Or.inl hL) hM hbound

theorem integral_coefficient_adjacent_of_continuous_apply (p : B) (hp : p*p = p)
    (before after : List (HaarLabel G)) (L : HaarLabel G → A₁ →L[ℝ] V)
    (hL : ∀ a, Continuous (fun g => L g a)) {M : ℝ} (hM : 0 ≤ M) (hbound : ∀ t, ‖L t‖ ≤ M) :
    let coeff := coefficient (unitizationAction α) (taggedCoefficient α p)
    (∫ g, L g (coeff (before++g::after)) ∂HaarLabel.measure μ) =
      ∫ z : HaarLabel G × HaarLabel G, L (HaarLabel.mul z.1 z.2) (coeff (before++z.1::z.2::after))
        ∂(HaarLabel.measure μ).prod (HaarLabel.measure μ) :=
  integral_coefficient_adjacent_core α p hp before after L (Or.inr hL) hM hbound

private theorem integral_coefficient_adjacent_joint_core {T : Type*} [MeasurableSpace T]
    (τ : Measure T) [SFinite τ] (p : B) (hp : p*p = p)
    (before after : T → List (HaarLabel G)) (L : T → HaarLabel G → A₁ →L[ℝ] V)
    (hL : ∀ᵐ t ∂τ, StronglyMeasurable (L t) ∨ ∀ a, Continuous fun g => L t g a)
    (hbound : ∀ᵐ t ∂τ, ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖L t x‖ ≤ M)
    (h₁ : Integrable (fun z : T × HaarLabel G => L z.1 z.2
      (coefficient (unitizationAction α) (taggedCoefficient α p) (before z.1++z.2::after z.1)))
      (τ.prod (HaarLabel.measure μ)))
    (h₂ : Integrable (fun z : T × (HaarLabel G × HaarLabel G) => L z.1 (HaarLabel.mul z.2.1 z.2.2)
      (coefficient (unitizationAction α) (taggedCoefficient α p) (before z.1++z.2.1::z.2.2::after z.1)))
      (τ.prod ((HaarLabel.measure μ).prod (HaarLabel.measure μ)))) :
    let coef := coefficient (unitizationAction α) (taggedCoefficient α p)
    (∫ z : T × HaarLabel G, L z.1 z.2 (coef (before z.1++z.2::after z.1)) ∂τ.prod (HaarLabel.measure μ)) =
      ∫ z : T × (HaarLabel G × HaarLabel G), L z.1 (HaarLabel.mul z.2.1 z.2.2)
        (coef (before z.1++z.2.1::z.2.2::after z.1)) ∂τ.prod ((HaarLabel.measure μ).prod (HaarLabel.measure μ)) := by
  dsimp only
  rw [integral_prod _ h₁,integral_prod _ h₂]
  apply integral_congr_ae
  filter_upwards [hL,hbound] with t ht hs
  obtain ⟨M,hM,hMb⟩ := hs
  exact integral_coefficient_adjacent_core α p hp (before t) (after t) (L t) ht hM hMb

theorem integral_coefficient_adjacent_joint {T : Type*} [MeasurableSpace T]
    (τ : Measure T) [SFinite τ] (p : B) (hp : p*p = p)
    (before after : T → List (HaarLabel G)) (L : T → HaarLabel G → A₁ →L[ℝ] V)
    (hL : ∀ᵐ t ∂τ, StronglyMeasurable (L t))
    (hbound : ∀ᵐ t ∂τ, ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖L t x‖ ≤ M)
    (h₁ : Integrable (fun z : T × HaarLabel G => L z.1 z.2
      (coefficient (unitizationAction α) (taggedCoefficient α p) (before z.1++z.2::after z.1)))
      (τ.prod (HaarLabel.measure μ)))
    (h₂ : Integrable (fun z : T × (HaarLabel G × HaarLabel G) => L z.1 (HaarLabel.mul z.2.1 z.2.2)
      (coefficient (unitizationAction α) (taggedCoefficient α p) (before z.1++z.2.1::z.2.2::after z.1)))
      (τ.prod ((HaarLabel.measure μ).prod (HaarLabel.measure μ)))) :
    let coef := coefficient (unitizationAction α) (taggedCoefficient α p)
    (∫ z : T × HaarLabel G, L z.1 z.2 (coef (before z.1++z.2::after z.1)) ∂τ.prod (HaarLabel.measure μ)) =
      ∫ z : T × (HaarLabel G × HaarLabel G),
        L z.1 (HaarLabel.mul z.2.1 z.2.2) (coef (before z.1++z.2.1::z.2.2::after z.1))
          ∂τ.prod ((HaarLabel.measure μ).prod (HaarLabel.measure μ)) :=
  integral_coefficient_adjacent_joint_core α τ p hp before after L (hL.mono fun _ => Or.inl) hbound h₁ h₂

theorem integral_coefficient_adjacent_joint_of_continuous_apply {T : Type*} [MeasurableSpace T]
    (τ : Measure T) [SFinite τ] (p : B) (hp : p*p = p)
    (before after : T → List (HaarLabel G)) (L : T → HaarLabel G → A₁ →L[ℝ] V)
    (hL : ∀ᵐ t ∂τ, ∀ a, Continuous fun g => L t g a)
    (hbound : ∀ᵐ t ∂τ, ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖L t x‖ ≤ M)
    (h₁ : Integrable (fun z : T × HaarLabel G => L z.1 z.2
      (coefficient (unitizationAction α) (taggedCoefficient α p) (before z.1++z.2::after z.1)))
      (τ.prod (HaarLabel.measure μ)))
    (h₂ : Integrable (fun z : T × (HaarLabel G × HaarLabel G) => L z.1 (HaarLabel.mul z.2.1 z.2.2)
      (coefficient (unitizationAction α) (taggedCoefficient α p) (before z.1++z.2.1::z.2.2::after z.1)))
      (τ.prod ((HaarLabel.measure μ).prod (HaarLabel.measure μ)))) :
    let coef := coefficient (unitizationAction α) (taggedCoefficient α p)
    (∫ z : T × HaarLabel G, L z.1 z.2 (coef (before z.1++z.2::after z.1)) ∂τ.prod (HaarLabel.measure μ)) =
      ∫ z : T × (HaarLabel G × HaarLabel G),
        L z.1 (HaarLabel.mul z.2.1 z.2.2) (coef (before z.1++z.2.1::z.2.2::after z.1))
          ∂τ.prod ((HaarLabel.measure μ).prod (HaarLabel.measure μ)) :=
  integral_coefficient_adjacent_joint_core α τ p hp before after L (hL.mono fun _ => Or.inr) hbound h₁ h₂

theorem integral_normalizedWordTimeline_zero_face {X : Type*} [MulAction G X]
    (p : B) (hp : p*p = p) (o : X) (x : Timeline X)
    (before after : List (HaarLabel G)) (d e : List ℝ≥0) (hd : d.length = before.length)
    (L : (Ioo (-1:ℝ) 0 → X) → A₁ →L[ℝ] V)
    (hL : StronglyMeasurable (fun g : HaarLabel G =>
      L (fun t => (normalizedWordTimeline o x (before++g::after) (d++e)).sample t.1)))
    {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ g : HaarLabel G, ‖L (fun t => (normalizedWordTimeline o x (before++g::after) (d++e)).sample t.1)‖ ≤ M) :
    let coef := coefficient (unitizationAction α) (taggedCoefficient α p)
    (∫ g : HaarLabel G, L (fun t => (normalizedWordTimeline o x (before++g::after) (d++e)).sample t.1)
        (coef (before++g::after)) ∂HaarLabel.measure μ) =
      ∫ z : HaarLabel G × HaarLabel G,
        L (fun t => (normalizedWordTimeline o x (before++z.1::z.2::after) (d++0::e)).sample t.1)
          (coef (before++z.1::z.2::after)) ∂(HaarLabel.measure μ).prod (HaarLabel.measure μ) := by
  dsimp only
  let E := fun g : HaarLabel G => L (fun t => (normalizedWordTimeline o x (before++g::after) (d++e)).sample t.1)
  refine (integral_coefficient_adjacent α p hp before after E hL hM hb).trans ?_
  apply integral_congr_ae
  refine ae_of_all _ fun z => ?_
  have he : (fun t : Ioo (-1:ℝ) 0 =>
      (normalizedWordTimeline o x (before++z.1::z.2::after) (d++0::e)).sample t.1) =
      fun t : Ioo (-1:ℝ) 0 =>
        (normalizedWordTimeline o x (before++HaarLabel.mul z.1 z.2::after) (d++e)).sample t.1 :=
    funext fun t => normalizedWordTimeline_zero_face o x before after z.1 z.2 d e hd t.2.2
  dsimp only [E]
  rw [he]

end Bost.LocallyCompact.HaarWords
