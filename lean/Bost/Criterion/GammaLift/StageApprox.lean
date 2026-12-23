module

public import Bost.Criterion.GammaLift.StageSupported
public import Bost.Criterion.GammaLift.SectionCenter
public import Bost.Criterion.GammaLift.StageRegion

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace
open scoped ZeroAtInfty MultiplierAlgebra Pointwise

namespace Bost.Criterion.GammaLift

open KK KK.External Analytic Statement Criterion.Haar Criterion.Haar.Top Criterion.Gamma
  Bost.Amenable.HigsonKasparov OAI.WeakPureInfiniteness

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  {S : Type (max u v)} [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
  [SecondCountableTopology S] [MulAction G S] [ContinuousSMul G S] [ProperSMul G S]
  {Z : CocompactSubspace G S} (P : ProperSupportedObject.{max u v,v} G)

local notation "Dz" => spaceObj (G := G) ℂ Z


attribute [local irreducible] OAI.WeakPureInfiniteness.spatialAmbientCStar

local instance properSMulApprox : ProperSMul G (Z × P.space) := Bost.Simplicial.properSMul_prod

variable (W : CocompactSubspace G (Z × P.space))

omit [T2Space G] [SecondCountableTopology G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [LocallyCompactSpace S] [SecondCountableTopology S] [ContinuousSMul G S] in
theorem exists_rightConst_close (C : Compacts P.space)
    (hC : ∀ x ∈ (W : Set (Z × P.space)), x.2 ∈ pieceOpen (G := G) C)
    (v : C₀(Z, P.obj.alg.carrier)) (hv : v ∈ supportedAlgebra P W) (ε : ℝ) (hε : 0 < ε) :
    ∃ g : C₀(P.space, ℂ), (∀ t ∉ pieceOpen (G := G) C, g t = 0) ∧
      ‖v - rightConst P g v‖ < ε := by
  have h4 : 0 < ε / 4 := by positivity
  obtain ⟨Y, hY, hout⟩ : ∃ Y : Set Z, IsCompact Y ∧ ∀ y ∉ Y, ‖v y‖ ≤ ε / 4 := by
    have h := (ZeroAtInftyContinuousMapClass.zero_at_infty v).eventually
      (Metric.ball_mem_nhds (0 : P.obj.alg.carrier) h4)
    obtain ⟨Y, hY, hsub⟩ := mem_cocompact.mp h
    refine ⟨Y, hY, fun y hy => ?_⟩
    have h1 : dist (v y) 0 < ε / 4 := hsub hy
    rw [dist_zero_right] at h1
    exact h1.le
  let T := Prod.snd '' ((W : Set (Z × P.space)) ∩ Prod.fst ⁻¹' Y)
  have hT : IsCompact T := isCompact_region_fibres P W Y hY
  have hTU : T ⊆ (pieceOpen (G := G) C : Set P.space) := by
    rintro _ ⟨x, hx, rfl⟩
    exact hC x hx.1
  have hU : IsOpen (pieceOpen (G := G) C : Set P.space) := by
    change IsOpen ((univ : Set G) • interior (C : Set P.space))
    exact isOpen_interior.smul_left
  obtain ⟨b, hb1, hb0, hbs, hbb⟩ := exists_continuous_one_zero_of_isCompact hT hU.isClosed_compl
    (disjoint_compl_right_iff_subset.mpr hTU)
  have hs : HasCompactSupport fun t => (b t : ℂ) :=
    hbs.comp_left (g := fun r : ℝ => (r : ℂ)) Complex.ofReal_zero
  let g : C₀(P.space, ℂ) := ⟨⟨fun t => (b t : ℂ), Complex.continuous_ofReal.comp b.continuous⟩,
    hs.is_zero_at_infty⟩
  have hg : ‖P.centerHom g‖ ≤ 1 := by
    refine (norm_centerHom_le P g).trans ?_
    rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
    refine (BoundedContinuousFunction.norm_le zero_le_one).mpr fun t => ?_
    change ‖(b t : ℂ)‖ ≤ 1
    rw [Complex.norm_real, Real.norm_of_nonneg (hbb t).1]
    exact (hbb t).2
  refine ⟨g, fun t ht => ?_, lt_of_le_of_lt (b := ε / 2) ?_ (half_lt_self hε)⟩
  · change (b t : ℂ) = 0
    rw [hb0 ht, Pi.zero_apply, Complex.ofReal_zero]
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  refine (BoundedContinuousFunction.norm_le (half_pos hε).le).mpr fun y => ?_
  change ‖v y - v y * P.centerHom g‖ ≤ ε / 2
  by_cases hy : y ∈ Y
  · have h : v y * P.centerHom g = v y := by
      have h1 (k : C₀(P.space, ℂ)) : v y * P.centerHom g * P.centerHom k =
          v y * P.centerHom k := by
        have h2 := hv y (g * k - k) fun t ht => by
          change (b t : ℂ) * k t - k t = 0
          rw [hb1 ⟨(y, t), ⟨ht, hy⟩, rfl⟩, Pi.one_apply, Complex.ofReal_one, one_mul, sub_self]
        rw [map_sub, map_mul, mul_sub, sub_eq_zero, ← mul_assoc] at h2
        exact h2
      exact tendsto_nhds_unique ((tendsto_mul_centerHom P (v y * P.centerHom g)).congr h1)
        (tendsto_mul_centerHom P (v y))
    rw [h, sub_self, norm_zero]
    exact (half_pos hε).le
  · have h1 := hout y hy
    exact (norm_sub_le _ _).trans ((add_le_add h1 ((norm_mul_le _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) hg).trans h1))).trans_eq (by ring))

end Bost.Criterion.GammaLift
