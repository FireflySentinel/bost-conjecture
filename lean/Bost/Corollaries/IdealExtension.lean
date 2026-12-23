module

public import Bost.Corollaries.Envelope

@[expose] public section

noncomputable section
open Filter Topology
open scoped InnerProductSpace

namespace Bost.Corollaries

universe u

section Ext

variable {𝕜 : Type} [RCLike 𝕜] {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H] [NormedAddCommGroup V] [NormedSpace 𝕜 V]

theorem clm_ext_of_span_orth (S : Set H) {A B : H →L[𝕜] V} (hS : ∀ x ∈ S, A x = B x)
    (hperp : ∀ x, (∀ s ∈ S, ⟪s, x⟫_𝕜 = 0) → A x = B x) : A = B := by
  ext x
  let N : Submodule 𝕜 H := (Submodule.span 𝕜 S)ᗮ
  have hspan : ∀ y ∈ Submodule.span 𝕜 S, A y = B y := fun y hy => by
    induction hy using Submodule.span_induction with
    | mem y hy => exact hS y hy
    | zero => simp
    | add y z _ _ hy hz => simp [hy, hz]
    | smul c y _ hy => simp [hy]
  have hcl : Set.EqOn A B (closure (Submodule.span 𝕜 S : Set H)) :=
    Set.EqOn.closure hspan A.continuous B.continuous
  have h1 : x - N.starProjection x ∈ Nᗮ := N.sub_starProjection_mem_orthogonal x
  rw [Submodule.orthogonal_orthogonal_eq_closure] at h1
  have h2 : A (N.starProjection x) = B (N.starProjection x) := hperp _ fun s hs =>
    (Submodule.mem_orthogonal _ _).mp (N.starProjection_apply_mem x) s
      (Submodule.subset_span hs)
  calc A x = A (x - N.starProjection x) + A (N.starProjection x) := by
        rw [← map_add, sub_add_cancel]
    _ = B (x - N.starProjection x) + B (N.starProjection x) := by rw [hcl h1, h2]
    _ = B x := by rw [← map_add, sub_add_cancel]

end Ext

variable {𝕜 : Type} [RCLike 𝕜] {L L' : Type u} [NonUnitalNormedRing L] [StarRing L]
  [NormedSpace 𝕜 L] [NonUnitalNormedRing L'] [StarRing L'] [NormedSpace 𝕜 L']
  {i : L →⋆ₙₐ[𝕜] L'} (hi : ∀ a, ‖i a‖ = ‖a‖) {m : L' → L → L} (hm : ∀ b a, i (m b a) = b * i a)

section Multiplier

include hi in
theorem injective_of_norm_eq : Function.Injective i := fun a a' h => by
  have : ‖a - a'‖ = 0 := by rw [← hi, map_sub, h, sub_self, norm_zero]
  exact sub_eq_zero.mp (norm_eq_zero.mp this)

include hi hm

theorem m_mul_right (b : L') (a a' : L) : m b (a * a') = m b a * a' :=
  injective_of_norm_eq hi (by rw [hm, map_mul, map_mul, hm, mul_assoc])

theorem m_mul (b b' : L') (a : L) : m (b * b') a = m b (m b' a) :=
  injective_of_norm_eq hi (by rw [hm, hm, hm, mul_assoc])

theorem m_add (b b' : L') (a : L) : m (b + b') a = m b a + m b' a :=
  injective_of_norm_eq hi (by rw [hm, map_add, hm, hm, add_mul])

theorem m_smul [IsScalarTower 𝕜 L' L'] (c : 𝕜) (b : L') (a : L) : m (c • b) a = c • m b a :=
  injective_of_norm_eq hi (by rw [hm, map_smul, hm, smul_mul_assoc])

theorem m_zero (a : L) : m 0 a = 0 :=
  injective_of_norm_eq hi (by rw [hm, zero_mul, map_zero])

theorem m_sub_right (b : L') (a a' : L) : m b (a - a') = m b a - m b a' :=
  injective_of_norm_eq hi (by rw [hm, map_sub, map_sub, hm, hm, mul_sub])

theorem m_i (a a' : L) : m (i a) a' = a * a' :=
  injective_of_norm_eq hi (by rw [hm, map_mul])

theorem m_star (b : L') (a a' : L) : star a' * m b a = star (m (star b) a') * a :=
  injective_of_norm_eq hi (by
    rw [map_mul, map_mul, map_star, map_star, hm, hm, star_mul, star_star, mul_assoc])

theorem norm_m_le (b : L') (a : L) : ‖m b a‖ ≤ ‖b‖ * ‖a‖ := by
  rw [← hi, hm, ← hi a]
  exact norm_mul_le _ _

theorem continuous_m (b : L') : Continuous (m b) := by
  refine Metric.continuous_iff.mpr fun a ε hε => ⟨ε / (‖b‖ + 1), by positivity, fun a' ha' => ?_⟩
  rw [dist_eq_norm, ← m_sub_right hi hm]
  refine (norm_m_le hi hm _ _).trans_lt ?_
  rw [dist_eq_norm] at ha'
  calc ‖b‖ * ‖a' - a‖ ≤ (‖b‖ + 1) * ‖a' - a‖ := by gcongr; linarith
    _ < (‖b‖ + 1) * (ε / (‖b‖ + 1)) := by gcongr
    _ = ε := by field_simp

end Multiplier

section Extension

variable (F : Filter L) [F.NeBot] (hF1 : ∀ᶠ e in F, ‖e‖ ≤ 1)
  (hF : ∀ a, Tendsto (fun e => e * a) F (𝓝 a)) (r : Rep 𝕜 L)

local notation "π" => r.π

def repRange (r : Rep 𝕜 L) : Set r.H := {x | ∃ a ζ, x = r.π a ζ}

theorem continuous_rep (r : Rep 𝕜 L) : Continuous r.π :=
  AddMonoidHomClass.continuous_of_bound r.π 1 fun a => by rw [one_mul]; exact r.le a

theorem inner_rep_left (c : L) (x y : r.H) : ⟪π c x, y⟫_𝕜 = ⟪x, π (star c) y⟫_𝕜 := by
  rw [map_star, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]

theorem rep_mul_apply (c d : L) (x : r.H) : π c (π d x) = π (c * d) x := by
  rw [map_mul, mul_apply_eq_comp]

theorem rep_eq_zero_of_orth {ξ : r.H} (hξ : ∀ s ∈ repRange r, ⟪s, ξ⟫_𝕜 = 0) (c : L) :
    π c ξ = 0 := by
  have h := inner_rep_left r (star c) (π c ξ) ξ
  rw [star_star] at h
  apply (inner_self_eq_zero (𝕜 := 𝕜)).mp
  rw [← h]
  exact hξ _ ⟨_, _, rfl⟩

omit [F.NeBot] in
include hi hm hF1 in
theorem eventually_norm_rep_m_le (b : L') : ∀ᶠ e in F, ∀ ξ, ‖π (m b e) ξ‖ ≤ ‖b‖ * ‖ξ‖ := by
  filter_upwards [hF1] with e he ξ
  refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  refine (r.le _).trans ((norm_m_le hi hm _ _).trans ?_)
  exact mul_le_of_le_one_right (norm_nonneg _) he

variable (m) in
def convergent (b : L') : Submodule 𝕜 r.H where
  carrier := {ξ | ∃ η, Tendsto (fun e => π (m b e) ξ) F (𝓝 η)}
  add_mem' := by
    rintro ξ ξ' ⟨η, h⟩ ⟨η', h'⟩
    exact ⟨η + η', (h.add h').congr fun e => (map_add _ _ _).symm⟩
  zero_mem' := ⟨0, by simp⟩
  smul_mem' := by
    rintro c ξ ⟨η, h⟩
    exact ⟨c • η, (h.const_smul c).congr fun e => (map_smul _ _ _).symm⟩

include hi hm hF1 in
theorem isClosed_convergent (b : L') : IsClosed (convergent m F r b : Set r.H) := by
  refine isClosed_iff_clusterPt.mpr fun ξ hξ => ?_
  have hξ' : ξ ∈ closure (convergent m F r b : Set r.H) := mem_closure_iff_clusterPt.mpr hξ
  refine cauchy_map_iff_exists_tendsto.mp ?_
  rw [cauchy_map_iff]
  refine ⟨inferInstance, Metric.uniformity_basis_dist.tendsto_right_iff.mpr fun ε hε => ?_⟩
  set δ := ε / (4 * (‖b‖ + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨ξ', ⟨η, hη⟩, hd⟩ := Metric.mem_closure_iff.mp hξ' δ hδ0
  have hc := (cauchy_map_iff.mp hη.cauchy_map).2
  have hc' := Metric.uniformity_basis_dist.tendsto_right_iff.mp hc (ε / 2) (half_pos hε)
  have hb := eventually_norm_rep_m_le hi hm F hF1 r b
  filter_upwards [hc', hb.prod_inl F, hb.prod_inr F] with p hp h1 h2
  replace hp : dist (π (m b p.1) ξ') (π (m b p.2) ξ') < ε / 2 := hp
  show dist (π (m b p.1) ξ) (π (m b p.2) ξ) < ε
  have hbd : ‖b‖ * ‖ξ - ξ'‖ < ε / 4 := by
    rw [← dist_eq_norm]
    calc ‖b‖ * dist ξ ξ' ≤ (‖b‖ + 1) * dist ξ ξ' := by gcongr; linarith
      _ < (‖b‖ + 1) * δ := by gcongr
      _ = ε / 4 := by rw [hδ]; field_simp
  have e1 := h1 (ξ - ξ')
  have e2 := h2 (ξ - ξ')
  rw [map_sub] at e1 e2
  calc dist (π (m b p.1) ξ) (π (m b p.2) ξ)
      ≤ dist (π (m b p.1) ξ) (π (m b p.1) ξ') + dist (π (m b p.1) ξ') (π (m b p.2) ξ') +
        dist (π (m b p.2) ξ') (π (m b p.2) ξ) := dist_triangle4 _ _ _ _
    _ < ε / 4 + ε / 2 + ε / 4 := by
        refine add_lt_add (add_lt_add_of_le_of_lt ?_ hp) ?_
        · rw [dist_eq_norm]; exact e1.trans hbd.le
        · rw [dist_eq_norm, ← norm_neg, neg_sub]; exact e2.trans_lt hbd
    _ = ε := by ring

omit [F.NeBot] in
include hi hm hF in
theorem tendsto_rep_m_range (b : L') (a : L) (ζ : r.H) :
    Tendsto (fun e => π (m b e) (π a ζ)) F (𝓝 (π (m b a) ζ)) := by
  have h := (((continuous_rep r).comp (continuous_m hi hm b)).tendsto a).comp (hF a)
  have h' := (ContinuousLinearMap.apply 𝕜 r.H ζ).continuous.tendsto _ |>.comp h
  refine h'.congr fun e => ?_
  simp only [Function.comp_apply, ContinuousLinearMap.apply_apply, m_mul_right hi hm,
    map_mul, mul_apply_eq_comp]

include hi hm hF1 hF in
theorem mem_convergent (b : L') (ξ : r.H) : ξ ∈ convergent m F r b := by
  let N : Submodule 𝕜 r.H := (Submodule.span 𝕜 (repRange r))ᗮ
  have hspan : Submodule.span 𝕜 (repRange r) ≤ convergent m F r b :=
    Submodule.span_le.mpr fun x ⟨a, ζ, hx⟩ => hx ▸ ⟨_, tendsto_rep_m_range hi hm F hF r b a ζ⟩
  have hcl : (Submodule.span 𝕜 (repRange r)).topologicalClosure ≤ convergent m F r b :=
    Submodule.topologicalClosure_minimal _ hspan (isClosed_convergent hi hm F hF1 r b)
  have h1 : ξ - N.starProjection ξ ∈ Nᗮ := N.sub_starProjection_mem_orthogonal ξ
  rw [Submodule.orthogonal_orthogonal_eq_closure] at h1
  have h2 : N.starProjection ξ ∈ convergent m F r b := ⟨0, by
    have h0 : ∀ e, π (m b e) (N.starProjection ξ) = 0 := fun e =>
      rep_eq_zero_of_orth r (fun s hs => (Submodule.mem_orthogonal _ _).mp
        (N.starProjection_apply_mem ξ) s (Submodule.subset_span hs)) _
    simp only [h0]
    exact tendsto_const_nhds⟩
  have := (convergent m F r b).add_mem (hcl h1) h2
  rwa [sub_add_cancel] at this

variable (m) in
def extFun (b : L') (ξ : r.H) : r.H := limUnder F fun e => π (m b e) ξ

include hi hm hF1 hF in
theorem tendsto_extFun (b : L') (ξ : r.H) :
    Tendsto (fun e => π (m b e) ξ) F (𝓝 (extFun m F r b ξ)) :=
  tendsto_nhds_limUnder (mem_convergent hi hm F hF1 hF r b ξ)

include hi hm hF1 hF in
theorem norm_extFun_le (b : L') (ξ : r.H) : ‖extFun m F r b ξ‖ ≤ ‖b‖ * ‖ξ‖ :=
  le_of_tendsto (tendsto_extFun hi hm F hF1 hF r b ξ).norm
    ((eventually_norm_rep_m_le hi hm F hF1 r b).mono fun _ h => h ξ)

def extLin (b : L') : r.H →ₗ[𝕜] r.H where
  toFun := extFun m F r b
  map_add' ξ ξ' := by
    classical
    exact tendsto_nhds_unique (tendsto_extFun hi hm F hF1 hF r b (ξ + ξ'))
      (((tendsto_extFun hi hm F hF1 hF r b ξ).add (tendsto_extFun hi hm F hF1 hF r b ξ')).congr
        fun e => (map_add _ _ _).symm)
  map_smul' c ξ :=
    tendsto_nhds_unique (tendsto_extFun hi hm F hF1 hF r b (c • ξ))
      (((tendsto_extFun hi hm F hF1 hF r b ξ).const_smul c).congr fun e => (map_smul _ _ _).symm)

def extOp (b : L') : r.H →L[𝕜] r.H :=
  (extLin hi hm F hF1 hF r b).mkContinuous ‖b‖ (norm_extFun_le hi hm F hF1 hF r b)

theorem extOp_apply (b : L') (ξ : r.H) : extOp hi hm F hF1 hF r b ξ = extFun m F r b ξ := rfl

theorem norm_extOp_le (b : L') : ‖extOp hi hm F hF1 hF r b‖ ≤ ‖b‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg b) _

theorem extOp_range (b : L') (a : L) (ζ : r.H) :
    extOp hi hm F hF1 hF r b (π a ζ) = π (m b a) ζ :=
  tendsto_nhds_unique (tendsto_extFun hi hm F hF1 hF r b _) (tendsto_rep_m_range hi hm F hF r b a ζ)

theorem extOp_orth (b : L') {ξ : r.H} (hξ : ∀ s ∈ repRange r, ⟪s, ξ⟫_𝕜 = 0) :
    extOp hi hm F hF1 hF r b ξ = 0 := by
  refine tendsto_nhds_unique (tendsto_extFun hi hm F hF1 hF r b ξ) ?_
  simp only [rep_eq_zero_of_orth r hξ]
  exact tendsto_const_nhds

theorem inner_orth_extOp (b : L') {y : r.H} (hy : ∀ s ∈ repRange r, ⟪s, y⟫_𝕜 = 0) (x : r.H) :
    ⟪y, extOp hi hm F hF1 hF r b x⟫_𝕜 = 0 := by
  have h := ((innerSL 𝕜 y).continuous.tendsto _).comp (tendsto_extFun hi hm F hF1 hF r b x)
  have h0 : ∀ e, innerSL 𝕜 y (π (m b e) x) = 0 := fun e => by
    rw [innerSL_apply_apply, ← inner_conj_symm, inner_rep_left, rep_eq_zero_of_orth r hy,
      inner_zero_right, map_zero]
  have h2 : Tendsto (fun e => innerSL 𝕜 y (π (m b e) x)) F (𝓝 0) := by
    simp only [h0]
    exact tendsto_const_nhds
  have h3 := tendsto_nhds_unique h h2
  rwa [innerSL_apply_apply] at h3

variable [IsScalarTower 𝕜 L' L'] in
def extHom : L' →⋆ₙₐ[𝕜] (r.H →L[𝕜] r.H) where
  toFun := extOp hi hm F hF1 hF r
  map_smul' c b := clm_ext_of_span_orth (repRange r)
    (by
      rintro _ ⟨a, ζ, rfl⟩
      simp only [MonoidHom.id_apply, smul_apply, extOp_range, m_smul hi hm,
        map_smul])
    (fun ξ hξ => by
      simp only [MonoidHom.id_apply, smul_apply, extOp_orth hi hm F hF1 hF r _ hξ,
        smul_zero])
  map_zero' := clm_ext_of_span_orth (repRange r)
    (by
      rintro _ ⟨a, ζ, rfl⟩
      simp only [extOp_range, m_zero hi hm, map_zero, zero_apply])
    (fun ξ hξ => by simp only [extOp_orth hi hm F hF1 hF r _ hξ, zero_apply])
  map_add' b b' := clm_ext_of_span_orth (repRange r)
    (by
      rintro _ ⟨a, ζ, rfl⟩
      simp only [add_apply, extOp_range, m_add hi hm, map_add])
    (fun ξ hξ => by
      simp only [add_apply, extOp_orth hi hm F hF1 hF r _ hξ, add_zero])
  map_mul' b b' := clm_ext_of_span_orth (repRange r)
    (by
      rintro _ ⟨a, ζ, rfl⟩
      simp only [mul_apply_eq_comp, extOp_range, m_mul hi hm])
    (fun ξ hξ => by
      simp only [mul_apply_eq_comp, extOp_orth hi hm F hF1 hF r _ hξ, map_zero])
  map_star' b := by
    rw [ContinuousLinearMap.star_eq_adjoint]
    refine clm_ext_of_span_orth (repRange r) ?_ ?_
    · rintro _ ⟨a', η, rfl⟩
      refine ext_inner_right 𝕜 fun x => ?_
      rw [ContinuousLinearMap.adjoint_inner_left]
      have key : innerSL 𝕜 (extOp hi hm F hF1 hF r (star b) (π a' η)) =
          (innerSL 𝕜 (π a' η)).comp (extOp hi hm F hF1 hF r b) := by
        refine clm_ext_of_span_orth (repRange r) ?_ ?_
        · rintro _ ⟨a, ζ, rfl⟩
          rw [innerSL_apply_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
            extOp_range, extOp_range, inner_rep_left, inner_rep_left, rep_mul_apply,
            rep_mul_apply, m_star hi hm]
        · intro x hx
          rw [innerSL_apply_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
            extOp_range, extOp_orth hi hm F hF1 hF r _ hx, inner_zero_right, inner_rep_left,
            rep_eq_zero_of_orth r hx, inner_zero_right]
      have := DFunLike.congr_fun key x
      rwa [innerSL_apply_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply] at this
    · intro y hy
      rw [extOp_orth hi hm F hF1 hF r _ hy]
      refine (ext_inner_right 𝕜 fun x => ?_).symm
      rw [ContinuousLinearMap.adjoint_inner_left, inner_orth_extOp hi hm F hF1 hF r _ hy,
        inner_zero_left]

variable [IsScalarTower 𝕜 L' L'] in
theorem extHom_apply (b : L') : extHom hi hm F hF1 hF r b = extOp hi hm F hF1 hF r b := rfl

variable [IsScalarTower 𝕜 L' L'] in
theorem extHom_i (a : L) : extHom hi hm F hF1 hF r (i a) = π a :=
  clm_ext_of_span_orth (repRange r)
    (by
      rintro _ ⟨a', ζ, rfl⟩
      rw [extHom_apply, extOp_range, m_i hi hm, map_mul, mul_apply_eq_comp])
    (fun ξ hξ => by rw [extHom_apply, extOp_orth hi hm F hF1 hF r _ hξ, rep_eq_zero_of_orth r hξ])

variable [IsScalarTower 𝕜 L' L'] in
def extRep : Rep 𝕜 L' :=
  Rep.mk (H := r.H) (extHom hi hm F hF1 hF r) (norm_extOp_le hi hm F hF1 hF r)

variable [IsScalarTower 𝕜 L' L'] in
include hi hm hF1 hF in
theorem norm_toEnvelope_le_of_ideal (a : L) :
    ‖toEnvelope 𝕜 L a‖ ≤ ‖toEnvelope 𝕜 L' (i a)‖ := by
  change ‖univ 𝕜 L a‖ ≤ ‖univ 𝕜 L' (i a)‖
  refine lp.norm_le_of_forall_le (norm_nonneg _) fun r => ?_
  have h := lp.norm_apply_le_norm ENNReal.top_ne_zero (univ 𝕜 L' (i a)) (extRep hi hm F hF1 hF r)
  change ‖r.π a‖ ≤ _
  rwa [univ_apply, show (extRep hi hm F hF1 hF r).π (i a) = r.π a from
    extHom_i hi hm F hF1 hF r a] at h

end Extension

end Bost.Corollaries
