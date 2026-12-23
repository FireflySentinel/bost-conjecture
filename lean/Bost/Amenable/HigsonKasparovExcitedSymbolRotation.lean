module

public import Bost.Amenable.HigsonKasparovExcitedSymbol
public import Bost.Amenable.HigsonKasparovExcitedRotation

@[expose] public noncomputable section

open Set Filter Topology ContinuousLinearMap InnerProductSpace
open scoped ZeroAtInfty BoundedContinuousFunction InnerProductSpace unitInterval

namespace Bost.Amenable.HigsonKasparov

open FockSpace ContinuousField

universe u v

theorem exists_norm_excitedSymbol_le {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (h : CompactWeight H) (g : C₀(ℝ, ℂ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, ∀ (l : I) (s : OpenTime) (x : ℝ), R ≤ |x| → ‖excitedSymbol h l s g x‖ ≤ ε := by
  obtain ⟨R, _, hR⟩ := exists_norm_excitedPoint_le h g (half_pos hε)
  have hz : ∀ᶠ x in cocompact ℝ, ‖g x‖ ≤ ε / 2 := by
    have hg := (ZeroAtInftyContinuousMapClass.zero_at_infty g).norm
    rw [norm_zero] at hg
    exact hg.eventually (eventually_le_nhds (half_pos hε))
  obtain ⟨K, hK, hKg⟩ := mem_cocompact.mp hz
  obtain ⟨R', hR'⟩ := hK.isBounded.exists_norm_le
  refine ⟨max R (R' + 1), fun l s x hx => ?_⟩
  have hx' : ‖g x‖ ≤ ε / 2 := by
    refine hKg fun hxK => ?_
    have h₁ := hR' x hxK
    rw [Real.norm_eq_abs] at h₁
    linarith [le_max_right R (R' + 1)]
  refine (norm_excitedSymbol_le_add h l s g x).trans ?_
  have h₂ := hR l s x (Or.inr ((le_max_left _ _).trans hx))
  linarith

theorem secondQuantization_originRotation {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {G : Type v} [Group G] (A : AffineData H G) (g : G)
    (ξ : Fock (OriginNormal H)) :
    secondQuantizationEquiv (A.linear g) (secondQuantizationEquiv originNormalIso ξ) =
      secondQuantizationEquiv originNormalIso
        (secondQuantizationEquiv (originRotation A g) ξ) := by
  have hd := dense_span_monomial_of (H := OriginNormal H) (s := univ)
    (by
      rw [Submodule.span_univ, Submodule.top_coe]
      exact dense_univ)
  let L : Fock (OriginNormal H) →L[ℂ] Fock H :=
    (secondQuantizationEquiv (A.linear g)).toLinearIsometry.toContinuousLinearMap.comp
      (secondQuantizationEquiv originNormalIso).toLinearIsometry.toContinuousLinearMap
  let R : Fock (OriginNormal H) →L[ℂ] Fock H :=
    (secondQuantizationEquiv originNormalIso).toLinearIsometry.toContinuousLinearMap.comp
      (secondQuantizationEquiv (originRotation A g)).toLinearIsometry.toContinuousLinearMap
  have e : L = R := by
    refine ContinuousLinearMap.ext_on hd ?_
    rintro _ ⟨k, l, a, b, _, _, rfl⟩
    change secondQuantizationEquiv (A.linear g)
        (secondQuantizationEquiv originNormalIso (monomial a b)) =
      secondQuantizationEquiv originNormalIso
        (secondQuantizationEquiv (originRotation A g) (monomial a b))
    simp only [secondQuantizationEquiv_monomial]
    rfl
  exact DFunLike.congr_fun e ξ

theorem conj_originRotation_excitedSymbol {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (h : CompactWeight H) {G : Type v} [Group G]
    (A : AffineData H G) (g : G) (l : I) (s : OpenTime) (f : C₀(ℝ, ℂ)) (x : ℝ) :
    (secondQuantizationEquiv (A.linear g)).conjStarAlgEquiv (excitedSymbol h l s f x) -
        excitedSymbol h l s f x =
      (secondQuantizationEquiv originNormalIso).conjStarAlgEquiv
        ((secondQuantizationEquiv (originRotation A g)).conjStarAlgEquiv
          (excitedPoint h l s f x) - excitedPoint h l s f x) := by
  have e (T : Fock (OriginNormal H) →L[ℂ] Fock (OriginNormal H)) :
      (secondQuantizationEquiv (A.linear g)).conjStarAlgEquiv
          ((secondQuantizationEquiv originNormalIso).conjStarAlgEquiv T) =
        (secondQuantizationEquiv originNormalIso).conjStarAlgEquiv
          ((secondQuantizationEquiv (originRotation A g)).conjStarAlgEquiv T) := by
    set U := secondQuantizationEquiv (A.linear g)
    set V := secondQuantizationEquiv (originNormalIso (H := H))
    set W := secondQuantizationEquiv (originRotation A g)
    have hi (ξ) : U (V ξ) = V (W ξ) := secondQuantization_originRotation A g ξ
    refine ContinuousLinearMap.ext fun w => ?_
    change U (V (T (V.symm (U.symm w)))) = V (W (T (W.symm (V.symm w))))
    have hw : V.symm (U.symm w) = W.symm (V.symm w) := by
      apply W.injective
      apply V.injective
      rw [W.apply_symm_apply, V.apply_symm_apply, ← hi, V.apply_symm_apply, U.apply_symm_apply]
    rw [hw, hi]
  rw [excitedSymbol, e, ← map_sub]
  refine congrArg _ ?_
  rw [map_add, map_smul, conj_secondQuantization_vacuum]
  abel

theorem exists_norm_rotate_excitedSymbol_le {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    {h : CompactWeight H} {G : Type v} [Group G] {A : AffineData H G} (hA : h.Adapted A) (g : G)
    (f : C₀(ℝ, ℂ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (l : I) (s : OpenTime) (x : ℝ), (s : ℝ) < δ →
      ‖(secondQuantizationEquiv (A.linear g)).conjStarAlgEquiv (excitedSymbol h l s f x) -
        excitedSymbol h l s f x‖ ≤ ε := by
  obtain ⟨δ, hδ, hb⟩ := exists_norm_rotate_excitedPoint_le hA g f hε
  refine ⟨δ, hδ, fun l s x hs => ?_⟩
  rw [conj_originRotation_excitedSymbol, StarAlgEquiv.norm_map]
  exact hb l s x hs

end Bost.Amenable.HigsonKasparov
