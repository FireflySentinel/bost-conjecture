module

public import Bost.LieQuotient.ProperSlice.Coordinates
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.MeasureTheory.Measure.Haar.Basic

@[expose] public noncomputable section

open Set MeasureTheory MeasureTheory.Measure
open scoped Topology

namespace Bost.LieQuotient.Gleason.Chart

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] {d : ℕ} (Φ : Chart G d)

local notation "E" => EuclideanSpace ℝ (Fin d)

theorem Ad_mem_subOf (K : Subgroup G) (hK : IsClosed (K : Set G))
    (g : K) {v : E} (hv : v ∈ Φ.subOf K hK) :
    Φ.Ad (g:G) v ∈ Φ.subOf K hK := by
  intro t
  rw [Φ.Ad_apply,Φ.adFun_spec]
  exact K.mul_mem (K.mul_mem g.property (hv t)) (K.inv_mem g.property)

structure InvariantProjection (K : Subgroup G) (hK : IsClosed (K : Set G)) where
  p : E →L[ℝ] E
  vanishes : ∀ v ∈ Φ.subOf K hK, p v = 0
  residual : ∀ v : E, v-p v ∈ Φ.subOf K hK
  commute : ∀ (g : K) (v : E), p (Φ.Ad (g:G) v) = Φ.Ad (g:G) (p v)

namespace InvariantProjection

variable {Φ} {K : Subgroup G} {hK : IsClosed (K : Set G)} (P : InvariantProjection Φ K hK)

theorem p_idempotent (v : E) : P.p (P.p v)=P.p v := by
  have h := P.vanishes (v-P.p v) (P.residual v)
  rw [map_sub,sub_eq_zero] at h
  exact h.symm

theorem exp_residual (v : E) : Φ.exponential (v-P.p v) ∈ K :=
  P.residual v 1


end InvariantProjection

theorem nonempty_invariantProjection (K : Subgroup G) (hK : IsCompact (K : Set G)) :
    Nonempty (InvariantProjection Φ K hK.isClosed) := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let : MeasurableSpace K := borel K
  let : BorelSpace K := ⟨rfl⟩
  let μ : Measure K := haarMeasure (⊤ : TopologicalSpace.PositiveCompacts K)
  let : IsProbabilityMeasure μ := ⟨haarMeasure_self⟩
  let V := Φ.subOf K hK.isClosed
  let Q := V.starProjection
  let T (g : K) : E →L[ℝ] E := Φ.Ad (g:G) * Q * Φ.Ad (g:G)⁻¹
  have hT : Continuous T := ((Φ.continuous_Ad.comp continuous_subtype_val).mul continuous_const).mul
    (Φ.continuous_Ad.comp (continuous_inv.comp continuous_subtype_val))
  have hti : Integrable T μ := hT.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let A := ∫ g : K, T g ∂μ
  have heval (v : E) : A v = ∫ g : K, T g v ∂μ :=
    ((ContinuousLinearMap.apply ℝ E v).integral_comp_comm hti).symm
  have hTv (g : K) (v : E) : T g v ∈ V := by
    change Φ.Ad (g:G) (Q (Φ.Ad (g:G)⁻¹ v)) ∈ V
    exact Φ.Ad_mem_subOf K hK.isClosed g (Submodule.starProjection_apply_mem V _)
  have hAv (v : E) : A v ∈ V := by
    rw [heval]
    exact V.convex.integral_mem V.closed_of_finiteDimensional (ae_of_all _ (fun g => hTv g v))
      ((ContinuousLinearMap.apply ℝ E v).integrable_comp hti)
  have hAid (v : E) (hv : v ∈ V) : A v = v := by
    rw [heval]
    have h (g : K) : T g v = v := by
      change Φ.Ad (g:G) (Q (Φ.Ad (g:G)⁻¹ v)) = v
      rw [show Q (Φ.Ad (g:G)⁻¹ v) = Φ.Ad (g:G)⁻¹ v from
        V.starProjection_mem_subspace_eq_self ⟨_,Φ.Ad_mem_subOf K hK.isClosed g⁻¹ hv⟩]
      rw [← mul_apply_eq_comp, ← map_mul,mul_inv_cancel,map_one,one_apply_eq_self]
    simp [h]
  have hAcomm (g : K) (v : E) : A (Φ.Ad (g:G) v) = Φ.Ad (g:G) (A v) := by
    have hi : Integrable (fun k => T k v) μ :=
      (ContinuousLinearMap.apply ℝ E v).integrable_comp hti
    rw [heval,heval,← (Φ.Ad (g:G)).integral_comp_comm hi,
      ← integral_mul_left_eq_self (μ:=μ) (fun k : K => T k (Φ.Ad (g:G) v)) g]
    apply integral_congr_ae
    exact ae_of_all _ fun k => by
      change Φ.Ad ((g:G)*(k:G)) (Q (Φ.Ad (((g:G)*(k:G))⁻¹) (Φ.Ad (g:G) v))) =
        Φ.Ad (g:G) (Φ.Ad (k:G) (Q (Φ.Ad (k:G)⁻¹ v)))
      simp only [mul_inv_rev,map_mul,mul_apply_eq_comp]
      rw [← mul_apply_eq_comp (Φ.Ad (g:G)⁻¹) (Φ.Ad (g:G)),← map_mul,inv_mul_cancel,map_one,
        one_apply_eq_self]
  refine ⟨⟨1-A,fun v hv => ?_,fun v => ?_,fun g v => ?_⟩⟩
  · change v-A v=0
    rw [hAid v hv,sub_self]
  · change v-(v-A v)∈V
    simpa only [sub_sub_cancel] using hAv v
  · change Φ.Ad (g:G) v-A (Φ.Ad (g:G) v)=Φ.Ad (g:G) (v-A v)
    rw [hAcomm,map_sub]

end Bost.LieQuotient.Gleason.Chart
