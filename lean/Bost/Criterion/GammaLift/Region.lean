module

public import Bost.Criterion.GammaLift.Compress
public import Bost.Criterion.GammaLift.Support
public import Bost.Criterion.Simplicial.Complex

@[expose] public noncomputable section

open Set Filter Topology MeasureTheory MeasureTheory.Measure
open scoped ZeroAtInfty Pointwise

namespace Bost.Criterion.GammaLift

open KK Analytic Statement Criterion.Haar Bost.Amenable.HigsonKasparov
  Bost.Amenable.HigsonKasparov.ProperExtension

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

omit [IsTopologicalGroup G] in
theorem isClosed_saturation {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    [MulAction G X] [ContinuousSMul G X] [ProperSMul G X] {K : Set X} (hK : IsCompact K) :
    IsClosed ((univ : Set G) • K) := by
  refine isClosed_of_closure_subset fun x hx => ?_
  obtain ⟨L, hL, hxL⟩ := exists_compact_mem_nhds x
  have h1 : IsCompact ({g : G | ∃ y ∈ K, g • y ∈ L} • K) :=
    (isCompact_transporter hK hL).smul_set hK
  have h2 : x ∈ closure ({g : G | ∃ y ∈ K, g • y ∈ L} • K) := by
    refine mem_closure_iff_nhds.mpr fun U hU => ?_
    obtain ⟨z, ⟨hzU, hzL⟩, hz⟩ := mem_closure_iff_nhds.mp hx (U ∩ L) (inter_mem hU hxL)
    obtain ⟨g, -, y, hy, rfl⟩ := Set.mem_smul.mp hz
    exact ⟨g • y, hzU, Set.smul_mem_smul ⟨y, hy, hzL⟩ hy⟩
  rw [h1.isClosed.closure_eq] at h2
  exact Set.smul_subset_smul_right (subset_univ _) h2

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem exists_fundamental {X : Type*} [TopologicalSpace X] [MulAction G X]
    (Z : CocompactSubspace G X) : ∃ K : Set Z, IsCompact K ∧ ∀ y : Z, ∃ g : G, g⁻¹ • y ∈ K := by
  obtain ⟨K, hK, hZ⟩ := Z.exists_isCompact
  refine ⟨(Subtype.val : Z → X) ⁻¹' K,
    Z.isClosed.isClosedEmbedding_subtypeVal.isCompact_preimage hK, fun y => ?_⟩
  obtain ⟨g, -, k, hk, h⟩ := Set.mem_smul.mp (hZ y.2)
  refine ⟨g, ?_⟩
  change g⁻¹ • (y : X) ∈ K
  rw [← h, inv_smul_smul]
  exact hk

variable [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G]
  [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ]
  {S : Type u} [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S] [SecondCountableTopology S]
  [MulAction G S] [ContinuousSMul G S] [ProperSMul G S] {Z : CocompactSubspace G S}
  (P : ProperSupportedObject.{u,v} G) (c : (Obj.unit : Obj.{u} ℂ G).Cycle P.obj)
  (κ : Weight (Y := Z) μ) (hess : Essential c) (hsa : star c.operator = c.operator)
  (hn : ‖c.operator‖ ≤ 1)

omit [T2Space G] in
theorem exists_uniform_support (K₁ : Set Z) (hK₁ : IsCompact K₁) :
    ∃ K : Set P.space, IsCompact K ∧ ∀ y ∈ K₁, ∀ h, Vanishes P K h →
      ‖(1 - pointOperator μ c κ hess hsa y * pointOperator μ c κ hess hsa y) *
        central P c.E.hilbert h‖ ≤ 1 / 4 := by
  let T : Z → c.E.hilbert.adjointable := fun y =>
    1 - pointOperator μ c κ hess hsa y * pointOperator μ c κ hess hsa y
  have hT : Continuous T := continuous_const.sub
    ((continuous_pointOperator μ c κ hess hsa).mul (continuous_pointOperator μ c κ hess hsa))
  have hk (y : Z) : (T y).val ∈ c.E.hilbert.compactOperators := by
    change (1 - averaged μ c κ y * averaged μ c κ y) ∈ c.E.hilbert.compactOperators
    rw [← neg_sub]
    exact neg_mem (averaged_square_mem_compact μ c κ hess hsa y)
  obtain ⟨t, hts, ht, hcover⟩ := Metric.finite_approx_of_totallyBounded
    (hK₁.image hT).totallyBounded (1 / 8) (by norm_num)
  have hsmall (a : c.E.hilbert.adjointable) : ∃ K : Set P.space, IsCompact K ∧
      (a ∈ T '' K₁ → ∀ h, Vanishes P K h → ‖a * central P c.E.hilbert h‖ ≤ 1 / 16) := by
    by_cases ha : a ∈ T '' K₁
    · obtain ⟨y, -, rfl⟩ := ha
      obtain ⟨K, hK, h⟩ := exists_compact_central_small P c.E.hilbert (T y).val (hk y)
        (show (0 : ℝ) < 1 / 16 by norm_num)
      exact ⟨K, hK, fun _ k hk' => h k hk'.1 hk'.2⟩
    · exact ⟨∅, isCompact_empty, fun h => absurd h ha⟩
  choose K hK h using hsmall
  refine ⟨⋃ a ∈ t, K a, ht.isCompact_biUnion fun a _ => hK a, fun y hy k hk' => ?_⟩
  obtain ⟨a, ha⟩ := mem_iUnion.mp (hcover (mem_image_of_mem T hy))
  obtain ⟨hat, hdist⟩ := mem_iUnion.mp ha
  have h1 := h a (hts hat) k ⟨hk'.1, fun s hs => hk'.2 s (mem_biUnion hat hs)⟩
  have h2 : ‖T y - a‖ ≤ 1 / 8 := by
    rw [← dist_eq_norm]
    exact (Metric.mem_ball.mp hdist).le
  change ‖T y * central P c.E.hilbert k‖ ≤ 1 / 4
  have h3 : T y * central P c.E.hilbert k =
      (T y - a) * central P c.E.hilbert k + a * central P c.E.hilbert k := by
    rw [← add_mul, sub_add_cancel]
  rw [h3]
  refine (norm_add_le _ _).trans ((add_le_add ((norm_mul_le _ _).trans
    (mul_le_mul h2 ((norm_central_le P c.E.hilbert k).trans hk'.1) (norm_nonneg _)
      (by norm_num))) h1).trans (by norm_num))

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G]
  [BorelSpace G] in
theorem translate_central (g : G) (h : C₀(P.space, ℂ)) :
    c.E.translate g (central P c.E.hilbert h) =
      central P c.E.hilbert (zeroAtInftyAction (𝕜 := ℂ) (G := G) (X := P.space) (A := ℂ) g h) := by
  refine Subtype.ext (ContinuousLinearMap.ext fun x => ?_)
  change c.E.act g (c.E.hilbert.right (P.centerHom h) (c.E.act g⁻¹ x)) =
    c.E.hilbert.right (P.centerHom
      (zeroAtInftyAction (𝕜 := ℂ) (G := G) (X := P.space) (A := ℂ) g h)) x
  rw [c.E.act_right, ← c.E.act_mul, mul_inv_cancel, c.E.act_one,
    P.equivariant g h (zeroAtInftyAction (𝕜 := ℂ) (G := G) (X := P.space) (A := ℂ) g h)
      fun _ => rfl]

omit [T2Space G] in
theorem exists_region : ∃ W : CocompactSubspace G (Z × P.space), ∀ (y : Z) (h : C₀(P.space, ℂ)),
    (∀ t, (y, t) ∈ (W : Set (Z × P.space)) → h t = 0) →
      (sharp μ c κ hess hsa y * sharp μ c κ hess hsa y - 1) * central P c.E.hilbert h = 0 := by
  have : ProperSMul G (Z × P.space) := Bost.Simplicial.properSMul_prod
  obtain ⟨K₁, hK₁, hf⟩ := exists_fundamental (G := G) Z
  obtain ⟨K, hK, hs⟩ := exists_uniform_support μ P c κ hess hsa K₁ hK₁
  have hKK : IsCompact (K₁ ×ˢ K) := hK₁.prod hK
  let W : CocompactSubspace G (Z × P.space) :=
    { carrier := (univ : Set G) • (K₁ ×ˢ K)
      smul_mem := fun g x hx => by
        obtain ⟨k, -, z, hz, rfl⟩ := Set.mem_smul.mp hx
        rw [smul_smul]
        exact Set.smul_mem_smul (mem_univ _) hz
      isClosed := isClosed_saturation hKK
      exists_isCompact := ⟨K₁ ×ˢ K, hKK, subset_rfl⟩ }
  refine ⟨W, fun y h hz => ?_⟩
  have hbound (k : C₀(P.space, ℂ)) (hk : Vanishes P {t | (y, t) ∈ (W : Set (Z × P.space))} k) :
      ‖(1 - pointOperator μ c κ hess hsa y * pointOperator μ c κ hess hsa y) *
        central P c.E.hilbert k‖ ≤ 1 / 4 := by
    obtain ⟨g, hg⟩ := hf y
    let k' := zeroAtInftyAction (𝕜 := ℂ) (G := G) (X := P.space) (A := ℂ) g⁻¹ k
    have hk' : Vanishes P K k' := by
      refine ⟨((zeroAtInftyAction (𝕜 := ℂ) (G := G) (X := P.space) (A := ℂ)).norm_apply g⁻¹ k
        ).le.trans hk.1, fun t ht => ?_⟩
      change k ((g⁻¹)⁻¹ • t) = 0
      rw [inv_inv]
      refine hk.2 _ (Set.mem_smul.mpr ⟨g, mem_univ _, (g⁻¹ • y, t), ⟨hg, ht⟩, ?_⟩)
      rw [Prod.smul_mk, smul_inv_smul]
    have h1 := hs (g⁻¹ • y) hg k' hk'
    have h2 : translateHom c g (pointOperator μ c κ hess hsa (g⁻¹ • y)) =
        pointOperator μ c κ hess hsa y :=
      Subtype.ext (translateMap_averaged μ c κ hess g y)
    have h3 : translateHom c g (central P c.E.hilbert k') = central P c.E.hilbert k := by
      change c.E.translate g (central P c.E.hilbert k') = _
      rw [translate_central P c]
      refine congrArg _ (ZeroAtInftyContinuousMap.ext fun t => ?_)
      change k ((g⁻¹)⁻¹ • g⁻¹ • t) = k t
      rw [inv_inv, smul_inv_smul]
    have h4 := congrArg (translateHom c g) (rfl : (1 - pointOperator μ c κ hess hsa (g⁻¹ • y) *
      pointOperator μ c κ hess hsa (g⁻¹ • y)) * central P c.E.hilbert k' = _)
    conv_rhs at h4 => rw [map_mul, map_sub, map_one, map_mul, h2, h3]
    rw [← h4]
    have h5 (a : c.E.hilbert.adjointable) : ‖translateHom c g a‖ ≤ ‖a‖ :=
      (c.E.norm_translateMap_apply g a.val).le
    exact (h5 _).trans h1
  let r : ℂ := (((‖h‖ + 1)⁻¹ : ℝ) : ℂ)
  have hr : r ≠ 0 := Complex.ofReal_ne_zero.mpr (inv_ne_zero (by positivity))
  have hv : Vanishes P {t | (y, t) ∈ (W : Set (Z × P.space))} (r • h) := by
    refine ⟨?_, fun t ht => ?_⟩
    · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), inv_mul_eq_div,
        div_le_one (by positivity)]
      exact le_add_of_nonneg_right zero_le_one
    · change r * h t = 0
      rw [hz t ht, mul_zero]
  have h0 := threshold_square_central P c.E.hilbert
    (isSelfAdjoint_pointOperator μ c κ hess hsa y)
    {t | (y, t) ∈ (W : Set (Z × P.space))} hbound (r • h) hv
  have hc : central P c.E.hilbert (r • h) = r • central P c.E.hilbert h := by
    refine Subtype.ext (ContinuousLinearMap.ext fun x => ?_)
    change c.E.hilbert.right (P.centerHom (r • h)) x = r • c.E.hilbert.right (P.centerHom h) x
    rw [map_smul, map_smul, _root_.smul_apply]
  rw [hc, mul_smul_comm] at h0
  exact (smul_eq_zero.mp h0).resolve_left hr

end Bost.Criterion.GammaLift
