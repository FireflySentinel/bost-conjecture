module

public import Bost.Criterion.GammaLift.Represent
public import Bost.Amenable.HigsonKasparovCutoffFunction

@[expose] public noncomputable section

open Set Filter Topology
open scoped ZeroAtInfty Pointwise

namespace Bost.Criterion.GammaLift

open KK Analytic Statement LocallyCompact Criterion.Haar Bost.Amenable.HigsonKasparov

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] (P : ProperSupportedObject.{u,v} G)
  {Y : Type u} [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y]
  [MulAction G Y] [ContinuousSMul G Y] [ProperSMul G Y]
  (W : CocompactSubspace G (Y × P.space))
  (E : EquivariantHilbertModule P.obj.alg.action)

local notation "H₁" => C₀(Y, E.hilbert.V)

omit [LocallyCompactSpace Y] [ContinuousSMul G Y] [T2Space Y] in
theorem isCompact_fiber (y : Y) : IsCompact {t : P.space | (y, t) ∈ (W : Set (Y × P.space))} := by
  obtain ⟨K, hK, hW⟩ := W.exists_isCompact
  have h1 : IsCompact {g : G | ∃ z ∈ Prod.fst '' K, g • z ∈ ({y} : Set Y)} :=
    Bost.Amenable.HigsonKasparov.ProperExtension.isCompact_transporter
      (hK.image continuous_fst) isCompact_singleton
  have h2 := h1.smul_set (hK.image continuous_snd)
  refine h2.of_isClosed_subset (W.isClosed.preimage (continuous_const.prodMk continuous_id))
    fun t ht => ?_
  obtain ⟨g, -, k, hk, h⟩ := Set.mem_smul.mp (hW ht)
  rw [Prod.ext_iff] at h
  refine Set.mem_smul.mpr ⟨g, ⟨k.1, mem_image_of_mem _ hk, h.1⟩, k.2, mem_image_of_mem _ hk, h.2⟩

omit [ContinuousSMul G Y] [ProperSMul G Y] in
theorem supported_central_one (v : H₁) (hv : v ∈ supportedVectors P W E) (y : Y)
    (h : C₀(P.space, ℂ)) (hh : ∀ t, (y, t) ∈ (W : Set (Y × P.space)) → h t = 1) :
    E.hilbert.right (P.centerHom h) (v y) = v y := by
  have hc : IsClosed {x : E.hilbert.V | E.hilbert.right (P.centerHom h) x = x} :=
    isClosed_eq (E.hilbert.right (P.centerHom h)).continuous continuous_id
  refine hc.closure_eq.le (Metric.mem_closure_iff.mpr fun e he => ?_)
  obtain ⟨K, hK⟩ := exists_multiplier_near P E.hilbert v (half_pos he)
  refine ⟨(show H₁ from (multiplier P E.hilbert K).val v) y, ?_, ?_⟩
  · change E.hilbert.right (P.centerHom h) (E.hilbert.right (P.centerHom (slice y K)) (v y)) =
      E.hilbert.right (P.centerHom (slice y K)) (v y)
    rw [← E.hilbert.right_mul, ← sub_eq_zero]
    have h1 := hv y (slice y K * h - slice y K) fun t ht => by
      change K (y, t) * h t - K (y, t) = 0
      rw [hh t ht, mul_one, sub_self]
    rwa [map_sub, map_sub, sub_apply, map_mul] at h1
  · rw [dist_comm, dist_eq_norm]
    exact lt_of_le_of_lt ((BoundedContinuousFunction.norm_coe_le_norm
      ((show H₁ from (multiplier P E.hilbert K).val v) - v).toBCF y).trans
      (by rw [ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]; exact hK)) (half_lt_self he)

omit [ContinuousSMul G Y] in
theorem supported_central_const (v : H₁) (hv : v ∈ supportedVectors P W E) (y : Y)
    (h : C₀(P.space, ℂ)) (r : ℂ) (hh : ∀ t, (y, t) ∈ (W : Set (Y × P.space)) → h t = r) :
    E.hilbert.right (P.centerHom h) (v y) = r • v y := by
  obtain ⟨φ, hφ1, -, hφ, -⟩ := exists_continuous_one_zero_of_isCompact
    (isCompact_fiber P W y) isClosed_empty (disjoint_empty _)
  let w : C₀(P.space, ℂ) := ⟨⟨fun t => (φ t : ℂ), Complex.continuous_ofReal.comp φ.continuous⟩,
    (hφ.comp_left (g := fun r : ℝ => (r : ℂ)) Complex.ofReal_zero).is_zero_at_infty⟩
  have hw (t : P.space) (ht : (y, t) ∈ (W : Set (Y × P.space))) : w t = 1 := by
    change (φ t : ℂ) = 1
    rw [hφ1 ht, Pi.one_apply, Complex.ofReal_one]
  have h1 := hv y (h - r • w) fun t ht => by
    change h t - r * w t = 0
    rw [hh t ht, hw t ht, mul_one, sub_self]
  rw [map_sub, map_sub, map_smul, map_smul, sub_apply, sub_eq_zero] at h1
  rw [h1]
  change r • E.hilbert.right (P.centerHom w) (v y) = r • v y
  rw [supported_central_one P W E v hv y w hw]

end Bost.Criterion.GammaLift
