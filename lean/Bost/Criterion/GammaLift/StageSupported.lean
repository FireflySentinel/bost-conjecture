module

public import Bost.Criterion.GammaLift.StageIdeal
public import Bost.Criterion.Simplicial.Complex

@[expose] public noncomputable section

open Set Filter Topology
open scoped ZeroAtInfty MultiplierAlgebra

namespace Bost.Criterion.GammaLift

open KK Analytic Statement Criterion.Haar Criterion.Haar.Top Criterion.Gamma
  Bost.Amenable.HigsonKasparov

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  {S : Type u} [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S] [SecondCountableTopology S]
  [MulAction G S] [ContinuousSMul G S] [ProperSMul G S] {Z : CocompactSubspace G S}
  (P : ProperSupportedObject.{u,v} G) (W : CocompactSubspace G (Z × P.space))
  {L : CocompactSubspace G S} (f : StageMap W L)

local instance : ProperSMul G (Z × P.space) := Bost.Simplicial.properSMul_prod

def liftedFunction (g : C₀(L, ℂ)) : C₀(Z × P.space, ℂ) :=
  (exists_bounded_extension P W (stagePull (G := G) f g)).choose

omit [T2Space G] [SecondCountableTopology G] in
theorem liftedFunction_apply (g : C₀(L, ℂ)) (x : W) :
    liftedFunction P W f g (x : Z × P.space) = g (f.map x) :=
  (exists_bounded_extension P W (stagePull (G := G) f g)).choose_spec.1 x

omit [T2Space G] [SecondCountableTopology G] in
theorem norm_liftedFunction_le (g : C₀(L, ℂ)) : ‖liftedFunction P W f g‖ ≤ ‖g‖ :=
  (exists_bounded_extension P W (stagePull (G := G) f g)).choose_spec.2.trans
    (NonUnitalStarAlgHom.norm_apply_le (stagePull (G := G) f) g)

def supportedOp (g : C₀(L, ℂ)) (u : supportedAlgebra (Y := Z) P W) :
    supportedAlgebra (Y := Z) P W :=
  ⟨sectionMul P (liftedFunction P W f g) u.val,
    sectionMul_mem P W _ _ u.property⟩

omit [T2Space G] [SecondCountableTopology G] in
theorem sectionMul_liftedFunction (g : C₀(L, ℂ)) (K : C₀(Z × P.space, ℂ))
    (hK : ∀ x : W, K (x : Z × P.space) = g (f.map x))
    (u : C₀(Z, P.obj.alg.carrier)) (hu : u ∈ supportedAlgebra P W) :
    sectionMul P (liftedFunction P W f g) u = sectionMul P K u :=
  sectionMul_congr P W _ _ (fun x hx => by
    rw [liftedFunction_apply P W f g ⟨x, hx⟩, hK ⟨x, hx⟩]) u hu

omit [T2Space G] [SecondCountableTopology G] in
theorem exists_supportedOp_close (u : supportedAlgebra (Y := Z) P W)
    {e : ℝ} (he : 0 < e) :
    ∃ h : C₀(L, ℂ), ‖h‖ ≤ 1 ∧
      ‖sectionMul P (liftedFunction P W f h) u.val - u.val‖ ≤ 2 * e := by
  have : LocallyCompactSpace L := L.isClosed.isClosedEmbedding_subtypeVal.locallyCompactSpace
  obtain ⟨T, hT, hsmall⟩ := exists_uniform_right_small P u.val he
  obtain ⟨h0, h01, h0s, h0r⟩ := exists_one_on_compact T hT
  have hY : ∃ Yc : Set Z, IsCompact Yc ∧ ∀ y ∉ Yc, ‖u.val y‖ ≤ e := by
    have h := (ZeroAtInftyContinuousMapClass.zero_at_infty u.val).eventually
      (Metric.ball_mem_nhds (0 : P.obj.alg.carrier) he)
    obtain ⟨Yc, hYc, hsub⟩ := mem_cocompact.mp h
    refine ⟨Yc, hYc, fun y hy => ?_⟩
    have h1 : dist (u.val y) 0 < e := hsub hy
    rw [dist_zero_right] at h1
    exact h1.le
  obtain ⟨Yc, hYc, hout⟩ := hY
  have hC : IsCompact ((Subtype.val : W → Z × P.space) ⁻¹' (Yc ×ˢ tsupport h0)) :=
    W.isClosed.isClosedEmbedding_subtypeVal.isCompact_preimage (hYc.prod h0s)
  obtain ⟨h, h1, -, hr⟩ := exists_one_on_compact _ (hC.image f.map.continuous)
  have hn : ‖h‖ ≤ 1 := by
    rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
    refine (BoundedContinuousFunction.norm_le zero_le_one).mpr fun t => ?_
    obtain ⟨r, hr0, hr1, ht⟩ := hr t
    change ‖h t‖ ≤ 1
    rw [ht, Complex.norm_real, Real.norm_of_nonneg hr0]
    exact hr1
  have hK : ‖liftedFunction P W f h‖ ≤ 1 := (norm_liftedFunction_le P W f h).trans hn
  refine ⟨h, hn, ?_⟩
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  refine (BoundedContinuousFunction.norm_le (by positivity)).mpr fun y => ?_
  change ‖u.val y * P.centerHom (slice y (liftedFunction P W f h)) - u.val y‖ ≤ 2 * e
  have hc : ‖P.centerHom (slice y (liftedFunction P W f h))‖ ≤ 1 :=
    (norm_centerHom_le P _).trans ((norm_slice_le y _).trans hK)
  have hb (x : P.obj.alg.carrier) (hx : ‖x‖ ≤ e) :
      ‖x * P.centerHom (slice y (liftedFunction P W f h)) - x‖ ≤ 2 * e :=
    (norm_sub_le _ _).trans (((add_le_add ((norm_mul_le _ _).trans
      (mul_le_of_le_one_right (norm_nonneg x) hc)) le_rfl).trans
        (add_le_add hx hx)).trans_eq (two_mul e).symm)
  by_cases hy : y ∈ Yc
  swap
  · exact hb _ (hout y hy)
  set k := slice y (liftedFunction P W f h) with hk
  set r := u.val y - u.val y * P.centerHom h0 with hrdef
  have hrn : ‖r‖ ≤ e := by
    have hlim : Tendsto (fun m => u.val y * P.centerHom m -
        u.val y * P.centerHom h0 * P.centerHom m) (unitFilter P.space) (𝓝 r) :=
      (tendsto_mul_centerHom P (u.val y)).sub
        (tendsto_mul_centerHom P (u.val y * P.centerHom h0))
    refine le_of_tendsto hlim.norm ((unitFilter_norm P.space).mono fun m hm => ?_)
    have h2 : u.val y * P.centerHom m - u.val y * P.centerHom h0 * P.centerHom m =
        u.val y * P.centerHom (m - h0 * m) := by
      rw [map_sub, map_mul, mul_sub, mul_assoc]
    rw [h2]
    refine hsmall y _ ?_ fun t ht => ?_
    · rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
      refine (BoundedContinuousFunction.norm_le zero_le_one).mpr fun t => ?_
      change ‖m t - h0 t * m t‖ ≤ 1
      obtain ⟨s, hs0, hs1, hs⟩ := h0r t
      have h3 : m t - h0 t * m t = ((1 - s : ℝ) : ℂ) * m t := by
        rw [hs, Complex.ofReal_sub, Complex.ofReal_one, sub_mul, one_mul]
      have hmt : ‖m t‖ ≤ 1 := by
        refine (BoundedContinuousFunction.norm_coe_le_norm m.toBCF t).trans ?_
        rwa [ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
      rw [h3, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hs1)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith)).trans hmt
    · change m t - h0 t * m t = 0
      rw [h01 t ht, one_mul, sub_self]
  have h4 : u.val y * P.centerHom (h0 * k - h0) = 0 := by
    refine u.property y _ fun t ht => ?_
    change h0 t * liftedFunction P W f h (y, t) - h0 t = 0
    by_cases hz : t ∈ tsupport h0
    · rw [liftedFunction_apply P W f h ⟨(y, t), ht⟩,
        h1 _ (mem_image_of_mem _ (show (⟨(y, t), ht⟩ : W) ∈ _ from ⟨hy, hz⟩)), mul_one, sub_self]
    · rw [image_eq_zero_of_notMem_tsupport hz, zero_mul, sub_self]
  have h5 : u.val y * P.centerHom k - u.val y = r * P.centerHom k - r := by
    rw [map_sub, map_mul, mul_sub, sub_eq_zero, ← mul_assoc] at h4
    rw [hrdef, sub_mul, h4]
    abel
  rw [h5]
  exact hb r hrn

def secVal (a : (supportedObj (Y := Z) P W).alg.carrier) : C₀(Z, P.obj.alg.carrier) := a.val

def supportedData : CentralData (supportedObj (Y := Z) P W) L where
  op := supportedOp P W f
  mul_left g a b := Subtype.ext (ZeroAtInftyContinuousMap.ext fun y => by
    change (secVal P W a) y * (secVal P W b) y * P.centerHom (slice y (liftedFunction P W f g)) =
      (secVal P W a) y * P.centerHom (slice y (liftedFunction P W f g)) * (secVal P W b) y
    rw [mul_assoc, mul_assoc, (P.central (slice y (liftedFunction P W f g)) ((secVal P W b) y)).eq])
  mul_right g a b := Subtype.ext (ZeroAtInftyContinuousMap.ext fun y =>
    mul_assoc ((secVal P W a) y) ((secVal P W b) y) (P.centerHom (slice y (liftedFunction P W f
      g))))
  add_right g a b := Subtype.ext (add_mul (secVal P W a) (secVal P W b)
    (centerSection P (liftedFunction P W f g)))
  smul_right g r a := Subtype.ext (smul_mul_assoc r (secVal P W a)
    (centerSection P (liftedFunction P W f g)))
  bound g a := (norm_sectionMul_le P (liftedFunction P W f g) (secVal P W a)).trans
    (mul_le_mul_of_nonneg_right (norm_liftedFunction_le P W f g) (norm_nonneg _))
  add_left g g' a := by
    refine Subtype.ext ?_
    change sectionMul P (liftedFunction P W f (g + g')) (secVal P W a) =
      sectionMul P (liftedFunction P W f g) (secVal P W a) +
        sectionMul P (liftedFunction P W f g') (secVal P W a)
    rw [sectionMul_liftedFunction P W f (g + g')
      (liftedFunction P W f g + liftedFunction P W f g') (fun x => by
        change liftedFunction P W f g x + liftedFunction P W f g' x = _
        rw [liftedFunction_apply, liftedFunction_apply]
        rfl) (secVal P W a) a.property]
    refine ZeroAtInftyContinuousMap.ext fun y => ?_
    change (secVal P W a) y * P.centerHom (slice y (liftedFunction P W f g + liftedFunction P W f
      g')) =
      (secVal P W a) y * P.centerHom (slice y (liftedFunction P W f g)) +
        (secVal P W a) y * P.centerHom (slice y (liftedFunction P W f g'))
    rw [map_add, map_add, mul_add]
  smul_left r g a := by
    refine Subtype.ext ?_
    change sectionMul P (liftedFunction P W f (r • g)) (secVal P W a) =
      r • sectionMul P (liftedFunction P W f g) (secVal P W a)
    rw [sectionMul_liftedFunction P W f (r • g) (r • liftedFunction P W f g) (fun x => by
      change r * liftedFunction P W f g x = _
      rw [liftedFunction_apply]
      rfl) (secVal P W a) a.property]
    refine ZeroAtInftyContinuousMap.ext fun y => ?_
    change (secVal P W a) y * P.centerHom (slice y (r • liftedFunction P W f g)) =
      r • ((secVal P W a) y * P.centerHom (slice y (liftedFunction P W f g)))
    rw [map_smul, map_smul, mul_smul_comm]
  mul_fun g g' a := by
    refine Subtype.ext ?_
    change sectionMul P (liftedFunction P W f (g * g')) (secVal P W a) =
      sectionMul P (liftedFunction P W f g)
        (sectionMul P (liftedFunction P W f g') (secVal P W a))
    rw [sectionMul_liftedFunction P W f (g * g')
      (liftedFunction P W f g' * liftedFunction P W f g) (fun x => by
        change liftedFunction P W f g' x * liftedFunction P W f g x = _
        rw [liftedFunction_apply, liftedFunction_apply, mul_comm]
        rfl) (secVal P W a) a.property]
    refine ZeroAtInftyContinuousMap.ext fun y => ?_
    change (secVal P W a) y * P.centerHom (slice y (liftedFunction P W f g' * liftedFunction P W f
      g)) =
      (secVal P W a) y * P.centerHom (slice y (liftedFunction P W f g')) *
        P.centerHom (slice y (liftedFunction P W f g))
    rw [map_mul, map_mul, mul_assoc]
  star_op g a := by
    refine Subtype.ext ?_
    change star (sectionMul P (liftedFunction P W f g) (secVal P W a)) =
      sectionMul P (liftedFunction P W f (star g)) (star (secVal P W a))
    rw [sectionMul_liftedFunction P W f (star g) (star (liftedFunction P W f g)) (fun x => by
      change star (liftedFunction P W f g x) = _
      rw [liftedFunction_apply]
      rfl) (star (secVal P W a)) (star_mem a.property)]
    refine ZeroAtInftyContinuousMap.ext fun y => ?_
    change star ((secVal P W a) y * P.centerHom (slice y (liftedFunction P W f g))) =
      star ((secVal P W a) y) * P.centerHom (slice y (star (liftedFunction P W f g)))
    rw [star_mul, ← map_star, slice_star,
      (P.central (star (slice y (liftedFunction P W f g))) (star ((secVal P W a) y))).eq]
  equivariant γ g g' hg a := by
    refine Subtype.ext (ZeroAtInftyContinuousMap.ext fun y => ?_)
    change P.obj.alg.action γ ((secVal P W a) (γ⁻¹ • y)) *
        P.centerHom (slice y (liftedFunction P W f g')) =
      P.obj.alg.action γ ((secVal P W a) (γ⁻¹ • y) *
        P.centerHom (slice (γ⁻¹ • y) (liftedFunction P W f g)))
    let h' : C₀(P.space, ℂ) := zeroAtInftyAction (𝕜 := ℂ) (G := G) (X := P.space) (A := ℂ) γ
      (slice (γ⁻¹ • y) (liftedFunction P W f g))
    have h1 : P.obj.alg.action γ (P.centerHom (slice (γ⁻¹ • y) (liftedFunction P W f g))) =
        P.centerHom h' := P.equivariant γ _ h' fun _ => rfl
    rw [map_mul, h1]
    have hmem := (supportedOp P W f 0 a).property
    have h2 : P.obj.alg.action γ ((secVal P W a) (γ⁻¹ • y)) *
        P.centerHom (slice y (liftedFunction P W f g') - h') = 0 := by
      refine (supportedStage (Y := Z) P W).invariant γ a.property y _ fun t ht => ?_
      have ht' : (γ⁻¹ • y, γ⁻¹ • t) ∈ (W : Set (Z × P.space)) := W.smul_mem γ⁻¹ ht
      change liftedFunction P W f g' (y, t) -
        liftedFunction P W f g (γ⁻¹ • y, γ⁻¹ • t) = 0
      rw [liftedFunction_apply P W f g' ⟨(y, t), ht⟩,
        liftedFunction_apply P W f g ⟨(γ⁻¹ • y, γ⁻¹ • t), ht'⟩, hg, sub_eq_zero]
      exact congrArg g (f.equivariant γ⁻¹ ⟨(y, t), ht⟩).symm
    rwa [map_sub, mul_sub, sub_eq_zero] at h2
  tendsto a := by
    refine tendsto_subtype_rng.mpr (Metric.tendsto_nhds.mpr fun e he => ?_)
    obtain ⟨h, hn, hclose⟩ := exists_supportedOp_close P W f a (show 0 < e / 8 by positivity)
    have hlim : Tendsto (fun g => sectionMul P (liftedFunction P W f (g * h - h)) (secVal P W a))
        (unitFilter L) (𝓝 0) := by
      have h0 : Tendsto (fun g => ‖g * h - h‖ * ‖(secVal P W a)‖) (unitFilter L) (𝓝 0) := by
        have h1 := ((unitFilter_tendsto L h).sub_const h).norm.mul_const ‖(secVal P W a)‖
        rwa [sub_self, norm_zero, zero_mul] at h1
      exact squeeze_zero_norm (fun g => (norm_sectionMul_le P _ _).trans
        (mul_le_mul_of_nonneg_right (norm_liftedFunction_le P W f _) (norm_nonneg _))) h0
    filter_upwards [Metric.tendsto_nhds.mp hlim (e / 4) (by positivity), unitFilter_norm L]
      with g hg hg1
    rw [dist_zero_right] at hg
    rw [dist_eq_norm]
    change ‖sectionMul P (liftedFunction P W f g) (secVal P W a) - (secVal P W a)‖ < e
    set v := sectionMul P (liftedFunction P W f h) (secVal P W a) with hv
    have hvm : v ∈ supportedAlgebra P W := sectionMul_mem P W _ _ a.property
    have hB (w : C₀(Z, P.obj.alg.carrier)) :
        ‖sectionMul P (liftedFunction P W f g) w‖ ≤ ‖w‖ :=
      (norm_sectionMul_le P _ _).trans (mul_le_of_le_one_left (norm_nonneg w)
        ((norm_liftedFunction_le P W f g).trans hg1))
    have h6 : sectionMul P (liftedFunction P W f g) v - v =
        sectionMul P (liftedFunction P W f (g * h - h)) (secVal P W a) := by
      rw [sectionMul_liftedFunction P W f (g * h - h)
        (liftedFunction P W f h * liftedFunction P W f g - liftedFunction P W f h) (fun x => by
          change liftedFunction P W f h x * liftedFunction P W f g x -
            liftedFunction P W f h x = _
          rw [liftedFunction_apply, liftedFunction_apply, mul_comm]
          rfl) (secVal P W a) a.property]
      refine ZeroAtInftyContinuousMap.ext fun y => ?_
      change (secVal P W a) y * P.centerHom (slice y (liftedFunction P W f h)) *
          P.centerHom (slice y (liftedFunction P W f g)) -
        (secVal P W a) y * P.centerHom (slice y (liftedFunction P W f h)) =
        (secVal P W a) y * P.centerHom (slice y
          (liftedFunction P W f h * liftedFunction P W f g - liftedFunction P W f h))
      rw [map_sub, map_mul, map_sub, map_mul, mul_sub, mul_assoc]
    have h7 : sectionMul P (liftedFunction P W f g) (secVal P W a) - (secVal P W a) =
        sectionMul P (liftedFunction P W f g) ((secVal P W a) - v) +
          (sectionMul P (liftedFunction P W f g) v - v) + (v - (secVal P W a)) := by
      have h8 : sectionMul P (liftedFunction P W f g) ((secVal P W a) - v) =
          sectionMul P (liftedFunction P W f g) (secVal P W a) -
            sectionMul P (liftedFunction P W f g) v :=
        sub_mul (secVal P W a) v (centerSection P (liftedFunction P W f g))
      rw [h8]
      abel
    rw [h7, h6]
    have h9 : ‖(secVal P W a) - v‖ ≤ 2 * (e / 8) := by rwa [norm_sub_rev]
    refine lt_of_le_of_lt ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add ((hB _).trans h9) le_rfl)) hclose)) ?_
    linarith

def supportedCentral : CentralAction (supportedObj (Y := Z) P W) L :=
  (supportedData P W f).toAction

end Bost.Criterion.GammaLift
