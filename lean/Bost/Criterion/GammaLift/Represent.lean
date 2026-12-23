module

public import Bost.Criterion.GammaLift.Slice
public import Bost.Criterion.Haar.Objects
public import Bost.TopSide.Cocompact

@[expose] public noncomputable section

open Set Filter Topology
open scoped ZeroAtInfty

namespace Bost.Criterion.GammaLift

open KK Analytic Statement LocallyCompact Criterion.Haar Bost.Amenable.HigsonKasparov

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] (P : ProperSupportedObject.{u,v} G)
  {Y : Type u} [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y]
  [MulAction G Y] (W : CocompactSubspace G (Y × P.space))
  (E : EquivariantHilbertModule P.obj.alg.action)

local notation "H₁" => C₀(Y, E.hilbert.V)

def extension (k : C₀(W, ℂ)) : C₀(Y × P.space, ℂ) :=
  (restrictClosedC0Hom_surjective (𝕜 := ℂ) (e := (Subtype.val : W → Y × P.space))
    W.isClosed.isClosedEmbedding_subtypeVal k).choose

theorem extension_apply (k : C₀(W, ℂ)) (x : W) : extension P W k (x : Y × P.space) = k x :=
  DFunLike.congr_fun (restrictClosedC0Hom_surjective (𝕜 := ℂ)
    (e := (Subtype.val : W → Y × P.space))
    W.isClosed.isClosedEmbedding_subtypeVal k).choose_spec x

omit [LocallyCompactSpace Y] in
theorem multiplier_eq_of_eqOn (K K' : C₀(Y × P.space, ℂ)) (h : ∀ x ∈ W, K x = K' x)
    (v : H₁) (hv : v ∈ supportedVectors P W E) :
    (show H₁ from (multiplier P E.hilbert K).val v) =
      (show H₁ from (multiplier P E.hilbert K').val v) := by
  refine ZeroAtInftyContinuousMap.ext fun y => ?_
  have h1 := hv y (slice y K - slice y K') fun t ht => by
    change K (y, t) - K' (y, t) = 0
    rw [h _ ht, sub_self]
  rw [map_sub, map_sub, sub_apply, sub_eq_zero] at h1
  exact h1

omit [LocallyCompactSpace Y] in
theorem multiplier_mem (K : C₀(Y × P.space, ℂ)) (v : H₁) (hv : v ∈ supportedVectors P W E) :
    (show H₁ from (multiplier P E.hilbert K).val v) ∈ supportedVectors P W E := by
  intro y h hh
  change E.hilbert.right (P.centerHom h)
    (E.hilbert.right (P.centerHom (slice y K)) (v y)) = 0
  rw [← E.hilbert.right_mul, ← (P.central h (P.centerHom (slice y K))).eq, E.hilbert.right_mul,
    hv y h hh, map_zero]

theorem exists_bounded_extension (k : C₀(W, ℂ)) :
    ∃ K : C₀(Y × P.space, ℂ), (∀ x : W, K (x : Y × P.space) = k x) ∧ ‖K‖ ≤ ‖k‖ := by
  by_cases hk : k = 0
  · refine ⟨0, fun x => ?_, ?_⟩
    · rw [hk]
      rfl
    · rw [norm_zero]
      exact norm_nonneg k
  have hM : 0 < ‖k‖ := norm_pos_iff.mpr hk
  have hd (z : ℂ) : 0 < max ‖z‖ ‖k‖ := lt_of_lt_of_le hM (le_max_right _ _)
  let r : ℂ → ℂ := fun z => ((‖k‖ / max ‖z‖ ‖k‖ : ℝ) : ℂ) * z
  have hr : Continuous r := (Complex.continuous_ofReal.comp (continuous_const.div
    (continuous_norm.max continuous_const) fun z => (hd z).ne')).mul continuous_id
  have hr1 (z : ℂ) : ‖r z‖ = ‖k‖ / max ‖z‖ ‖k‖ * ‖z‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg hM.le (hd z).le)]
  have hr2 (z : ℂ) : ‖r z‖ ≤ ‖k‖ := by
    rw [hr1, div_mul_eq_mul_div, div_le_iff₀ (hd z)]
    exact mul_le_mul_of_nonneg_left (le_max_left _ _) hM.le
  have hr3 (z : ℂ) : ‖r z‖ ≤ ‖z‖ := by
    rw [hr1]
    exact mul_le_of_le_one_left (norm_nonneg _) ((div_le_one (hd z)).mpr (le_max_right _ _))
  let K₀ := extension P W k
  let K : C₀(Y × P.space, ℂ) := ⟨⟨fun p => r (K₀ p), hr.comp K₀.continuous⟩,
    squeeze_zero_norm (fun p => hr3 (K₀ p)) (tendsto_norm_zero.comp
      (ZeroAtInftyContinuousMapClass.zero_at_infty K₀))⟩
  refine ⟨K, fun x => ?_, ?_⟩
  · have h1 : ‖k x‖ ≤ ‖k‖ := BoundedContinuousFunction.norm_coe_le_norm k.toBCF x
    change ((‖k‖ / max ‖K₀ (x : Y × P.space)‖ ‖k‖ : ℝ) : ℂ) * K₀ (x : Y × P.space) = k x
    rw [extension_apply P W k x, max_eq_right h1, div_self hM.ne', Complex.ofReal_one, one_mul]
  · rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
    exact (BoundedContinuousFunction.norm_le (norm_nonneg k)).mpr fun p => hr2 (K₀ p)

theorem norm_multiplier_extension_le (k : C₀(W, ℂ)) (v : H₁) (hv : v ∈ supportedVectors P W E) :
    ‖(show H₁ from (multiplier P E.hilbert (extension P W k)).val v)‖ ≤ ‖k‖ * ‖v‖ := by
  obtain ⟨K, hK, hn⟩ := exists_bounded_extension P W k
  have h := multiplier_eq_of_eqOn P W E (extension P W k) K (fun x hx => by
    rw [extension_apply P W k ⟨x, hx⟩, hK ⟨x, hx⟩]) v hv
  rw [h]
  refine norm_multiplier_apply_le P E.hilbert K v (norm_nonneg k) fun y => ?_
  exact (E.hilbert.right_bound _ _).trans (mul_le_mul_of_nonneg_right
    ((norm_centerHom_le P _).trans ((norm_slice_le y K).trans hn)) (norm_nonneg _))

end Bost.Criterion.GammaLift
