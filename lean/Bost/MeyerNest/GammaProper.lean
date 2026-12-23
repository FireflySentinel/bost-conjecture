module

public import Bost.KK.ProperSupportedObject
public import Bost.KK.Suspension
public import Bost.KK.SuspensionAlgebra
public import Bost.KK.Induction
public import Bost.KK.External.TensorObject
public import Bost.Almost.C0TensorIsomorphism
public import Mathlib.Topology.UrysohnsLemma

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace
open scoped ZeroAtInfty BoundedContinuousFunction

namespace Bost.MeyerNest

open Bost.KK Bost.KK.External Bost.Analytic Bost.Statement Bost.Lafforgue.Dirac
open Bost.Amenable.HigsonKasparov Bost.KK.External.ConstantTensor OAI.WeakPureInfiniteness

attribute [local irreducible] OAI.WeakPureInfiniteness.spatialAmbientCStar

universe u v

theorem properSMul_of_equivariant {G X W : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X]
    [TopologicalSpace W] [MulAction G X] [MulAction G W] [ContinuousSMul G W] [ProperSMul G X]
    (f : W → X) (hf : Continuous f) (he : ∀ (g : G) (w : W), f (g • w) = g • f w) [T2Space W] :
    ProperSMul G W := by
  rw [properSMul_iff_continuousSMul_ultrafilter_tendsto_t2]
  refine ⟨inferInstance, fun 𝒰 w₁ w₂ h => ?_⟩
  have h' : Tendsto (fun p : G × X => (p.1 • p.2, p.2))
      (𝒰.map (Prod.map id f)) (𝓝 (f w₁, f w₂)) := by
    refine tendsto_map'_iff.mpr ?_
    have h₁ : Tendsto (fun x : G × W => (f (x.1 • x.2), f x.2)) 𝒰 (𝓝 (f w₁, f w₂)) :=
      (((hf.comp continuous_fst).prodMk (hf.comp continuous_snd)).tendsto (w₁, w₂)).comp h
    change Tendsto (fun x : G × W => (x.1 • f x.2, f x.2)) 𝒰 (𝓝 (f w₁, f w₂))
    exact Filter.Tendsto.congr (f₁ := fun x : G × W => (f (x.1 • x.2), f x.2))
      (fun x => Prod.ext (he x.1 x.2) rfl) h₁
  obtain ⟨g, -, hg⟩ := (properSMul_iff_continuousSMul_ultrafilter_tendsto.mp inferInstance).2
    (𝒰.map (Prod.map id f)) (f w₁) (f w₂) h'
  exact ⟨g, tendsto_map'_iff.mp hg⟩

theorem exists_isCompact_image_superset {X Y : Type*} [TopologicalSpace X] [LocallyCompactSpace X]
    [TopologicalSpace Y] {f : X → Y} (ho : IsOpenMap f) (hs : Function.Surjective f) {E : Set Y}
    (hE : IsCompact E) : ∃ D : Set X, IsCompact D ∧ E ⊆ f '' D := by
  have h (y : Y) : ∃ V : Set X, IsCompact V ∧ y ∈ interior (f '' V) := by
    obtain ⟨x, rfl⟩ := hs y
    obtain ⟨V, hV, hxV⟩ := exists_compact_mem_nhds x
    exact ⟨V, hV, mem_interior_iff_mem_nhds.mpr (ho.image_mem_nhds hxV)⟩
  choose V hV hyV using h
  obtain ⟨t, ht⟩ := hE.elim_finite_subcover (fun y => interior (f '' V y))
    (fun _ => isOpen_interior) (fun y _ => mem_iUnion.mpr ⟨y, hyV y⟩)
  refine ⟨⋃ y ∈ t, V y, t.isCompact_biUnion fun y _ => hV y, fun z hz => ?_⟩
  obtain ⟨y, hyt, hzy⟩ := mem_iUnion₂.mp (ht hz)
  obtain ⟨x, hx, rfl⟩ := interior_subset hzy
  exact ⟨x, mem_iUnion₂.mpr ⟨y, hyt, hx⟩, rfl⟩

section Unit

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y]

theorem exists_c0_one (L : Set Y) (hL : IsCompact L) :
    ∃ φ : C₀(Y,ℂ), ‖φ‖ ≤ 1 ∧ EqOn φ 1 L := by
  obtain ⟨ψ, h1, -, hc, h01⟩ := exists_continuous_one_zero_of_isCompact hL isClosed_empty
    (disjoint_empty L)
  have hz : Tendsto (fun y => (ψ y : ℂ)) (cocompact Y) (𝓝 0) := by
    have h := (hc.comp_left (g := fun r : ℝ => (r : ℂ)) Complex.ofReal_zero).is_zero_at_infty
    exact h
  let φ : C₀(Y,ℂ) := ⟨⟨fun y => (ψ y : ℂ), Complex.continuous_ofReal.comp ψ.continuous⟩, hz⟩
  refine ⟨φ, ?_, fun y hy => ?_⟩
  · refine (BoundedContinuousFunction.norm_le zero_le_one).mpr fun y => ?_
    change ‖(ψ y : ℂ)‖ ≤ 1
    rw [Complex.norm_real, Real.norm_of_nonneg (h01 y).1]
    exact (h01 y).2
  · change (ψ y : ℂ) = 1
    rw [h1 hy]
    rfl

theorem exists_compactSupport_near (f : C₀(Y,ℂ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ f' : C₀(Y,ℂ), ‖f - f'‖ ≤ ε ∧ ∃ L : Set Y, IsCompact L ∧ ∀ y ∉ L, f' y = 0 := by
  have hK : IsCompact {y : Y | ε ≤ ‖f y‖} := isCompact_c0_superlevel f hε
  obtain ⟨ψ, h1, -, hc, h01⟩ := exists_continuous_one_zero_of_isCompact hK isClosed_empty
    (disjoint_empty _)
  let g : Y → ℂ := fun y => (ψ y : ℂ) * f y
  have hg : Continuous g := (Complex.continuous_ofReal.comp ψ.continuous).mul f.continuous
  have hle (y : Y) : ‖g y‖ ≤ ‖f y‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (h01 y).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (h01 y).2
  have hz : Tendsto g (cocompact Y) (𝓝 0) :=
    squeeze_zero_norm hle (tendsto_zero_iff_norm_tendsto_zero.mp (zero_at_infty f))
  refine ⟨⟨⟨g, hg⟩, hz⟩, ?_, tsupport ψ, hc.isCompact, fun y hy => ?_⟩
  · refine (BoundedContinuousFunction.norm_le hε.le).mpr fun y => ?_
    change ‖f y - (ψ y : ℂ) * f y‖ ≤ ε
    by_cases hy : ε ≤ ‖f y‖
    · rw [h1 hy, Pi.one_apply, Complex.ofReal_one, one_mul, sub_self, norm_zero]
      exact hε.le
    · rw [show f y - (ψ y : ℂ) * f y = ((1 - ψ y : ℝ) : ℂ) * f y by push_cast; ring, norm_mul,
        Complex.norm_real, Real.norm_of_nonneg (by linarith [(h01 y).2])]
      exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith [(h01 y).1])).trans (not_le.mp hy).le
  · change (ψ y : ℂ) * f y = 0
    rw [image_eq_zero_of_notMem_tsupport hy, Complex.ofReal_zero, zero_mul]

theorem exists_compact_unit {A : Type*} [NonUnitalCStarAlgebra A] (c : C₀(Y,ℂ) →⋆ₙₐ[ℂ] A)
    (hc : Dense {a : A | ∃ f b, c f * b = a}) {M : Set A} (hM : IsCompact M) {ε : ℝ} (hε : 0 < ε) :
    ∃ L : Set Y, IsCompact L ∧ ∀ φ : C₀(Y,ℂ), ‖φ‖ ≤ 1 → EqOn φ 1 L → ∀ x ∈ M, ‖c φ * x - x‖ < ε := by
  have hone (x : A) : ∃ L : Set Y, IsCompact L ∧ ∀ φ : C₀(Y,ℂ), ‖φ‖ ≤ 1 → EqOn φ 1 L →
      ‖c φ * x - x‖ ≤ ε / 2 := by
    obtain ⟨y, ⟨f, b, rfl⟩, hy⟩ := Metric.mem_closure_iff.mp (hc x) (ε / 8) (by positivity)
    obtain ⟨f', hf', L, hL, h0⟩ := exists_compactSupport_near f
      (ε := ε / (8 * (‖b‖ + 1))) (by positivity)
    have hclose : ‖x - c f' * b‖ ≤ ε / 4 := by
      have h₁ : ‖c f * b - c f' * b‖ ≤ ε / 8 := by
        rw [← sub_mul, ← map_sub]
        refine (norm_mul_le _ _).trans ?_
        have h₂ : ‖c (f - f')‖ ≤ ε / (8 * (‖b‖ + 1)) :=
          (NonUnitalStarAlgHom.norm_apply_le c _).trans hf'
        refine (mul_le_mul h₂ (show ‖b‖ ≤ ‖b‖ + 1 by linarith) (norm_nonneg _) (by positivity)).trans
          (le_of_eq ?_)
        have : ‖b‖ + 1 ≠ 0 := by positivity
        field_simp
      have h₃ := norm_sub_le_norm_sub_add_norm_sub x (c f * b) (c f' * b)
      rw [dist_eq_norm] at hy
      linarith
    refine ⟨L, hL, fun φ hφ h1 => ?_⟩
    have hfix : c φ * (c f' * b) = c f' * b := by
      rw [← mul_assoc, ← map_mul]
      congr 2
      refine ZeroAtInftyContinuousMap.ext fun y => ?_
      change φ y * f' y = f' y
      by_cases hy : y ∈ L
      · rw [h1 hy, Pi.one_apply, one_mul]
      · rw [h0 y hy, mul_zero]
    have h₄ : ‖c φ * (x - c f' * b)‖ ≤ ε / 4 := by
      refine (norm_mul_le _ _).trans ?_
      refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans hclose
      exact (NonUnitalStarAlgHom.norm_apply_le c _).trans hφ
    have he : c φ * x - x = c φ * (x - c f' * b) - (x - c f' * b) := by
      rw [mul_sub, hfix]
      abel
    rw [he]
    have h₅ := norm_sub_le (c φ * (x - c f' * b)) (x - c f' * b)
    linarith
  choose L hL h using hone
  obtain ⟨t, _, htf, htc⟩ := hM.finite_cover_balls (show 0 < ε / 8 by positivity)
  refine ⟨⋃ x ∈ t, L x, htf.isCompact_biUnion fun x _ => hL x, fun φ hφ h1 x hx => ?_⟩
  obtain ⟨y, hyt, hxy⟩ := mem_iUnion₂.mp (htc hx)
  have h₁ := h y φ hφ (h1.mono (subset_biUnion_of_mem (u := L) hyt))
  rw [Metric.mem_ball, dist_eq_norm] at hxy
  have h₂ : ‖c φ * (x - y)‖ ≤ ‖x - y‖ := (norm_mul_le _ _).trans
    (mul_le_of_le_one_left (norm_nonneg _) ((NonUnitalStarAlgHom.norm_apply_le c _).trans hφ))
  have he : c φ * x - x = c φ * (x - y) + (c φ * y - y) - (x - y) := by
    rw [mul_sub]
    abel
  rw [he]
  have h₃ := norm_sub_le (c φ * (x - y) + (c φ * y - y)) (x - y)
  have h₄ := norm_add_le (c φ * (x - y)) (c φ * y - y)
  linarith

end Unit

section Curry

variable {X Y V : Type*} [TopologicalSpace X] [TopologicalSpace Y] [NormedAddCommGroup V]

def c0Slice (f : C₀(X × Y,V)) (x : X) [T2Space X] : C₀(Y,V) :=
  f.comp ⟨⟨fun y => (x, y), continuous_const.prodMk continuous_id⟩,
    (show IsClosedEmbedding (fun y : Y => (x, y)) from
      ⟨isEmbedding_prodMkRight x, by
        have h : range (fun y : Y => (x, y)) = Prod.fst ⁻¹' {x} := by
          ext p
          exact ⟨fun ⟨y, hy⟩ => hy ▸ rfl, fun hp => ⟨p.2, Prod.ext (show p.1 = x from hp).symm rfl⟩⟩
        rw [h]
        exact isClosed_singleton.preimage continuous_fst⟩).tendsto_cocompact⟩

def c0Curry [T2Space X] (f : C₀(X × Y,V)) : C₀(X,C₀(Y,V)) where
  toFun x := c0Slice f x
  continuous_toFun := by
    refine continuous_iff_continuousAt.mpr fun x₀ => Metric.tendsto_nhds.mpr fun ε hε => ?_
    have hE : IsCompact {p : X × Y | ε / 3 ≤ ‖f p‖} := isCompact_c0_superlevel f (by positivity)
    have h : ∀ᶠ x in 𝓝 x₀, ∀ y ∈ Prod.snd '' {p : X × Y | ε / 3 ≤ ‖f p‖},
        dist (f (x, y)) (f (x₀, y)) < ε / 3 := by
      refine (hE.image continuous_snd).eventually_forall_of_forall_eventually fun y _ => ?_
      have hc : Continuous fun z : X × Y => dist (f (z.1, z.2)) (f (x₀, z.2)) :=
        f.continuous.dist (f.continuous.comp (continuous_const.prodMk continuous_snd))
      refine hc.continuousAt.eventually_lt continuousAt_const ?_
      rw [dist_self]
      positivity
    filter_upwards [h] with x hx
    rw [dist_eq_norm]
    refine lt_of_le_of_lt ((BoundedContinuousFunction.norm_le
      (show 0 ≤ 2 * ε / 3 by positivity)).mpr fun y => ?_) (by linarith)
    change ‖f (x, y) - f (x₀, y)‖ ≤ 2 * ε / 3
    by_cases hy : y ∈ Prod.snd '' {p : X × Y | ε / 3 ≤ ‖f p‖}
    · rw [← dist_eq_norm]
      linarith [hx y hy]
    · have h₁ : ‖f (x, y)‖ < ε / 3 := not_le.mp fun h => hy ⟨(x, y), h, rfl⟩
      have h₂ : ‖f (x₀, y)‖ < ε / 3 := not_le.mp fun h => hy ⟨(x₀, y), h, rfl⟩
      linarith [norm_sub_le (f (x, y)) (f (x₀, y))]
  zero_at_infty' := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    have hE : IsCompact {p : X × Y | ε / 2 ≤ ‖f p‖} := isCompact_c0_superlevel f (half_pos hε)
    filter_upwards [(hE.image continuous_fst).compl_mem_cocompact] with x hx
    rw [dist_zero_right]
    refine lt_of_le_of_lt ((BoundedContinuousFunction.norm_le (half_pos hε).le).mpr fun y => ?_)
      (half_lt_self hε)
    change ‖f (x, y)‖ ≤ ε / 2
    exact le_of_lt (not_le.mp fun h => hx ⟨(x, y), h, rfl⟩)

theorem c0Curry_apply [T2Space X] (f : C₀(X × Y,V)) (x : X) (y : Y) : c0Curry f x y = f (x, y) := rfl

def c0Uncurry (F : C₀(X,C₀(Y,V))) : C₀(X × Y,V) where
  toFun p := F p.1 p.2
  continuous_toFun := by
    have h : Continuous fun G : C₀(Y,V) => G.toBCF :=
      ZeroAtInftyContinuousMap.isometry_toBCF.continuous
    exact continuous_eval.comp ((h.comp (F.continuous.comp continuous_fst)).prodMk continuous_snd)
  zero_at_infty' := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    have hE : IsCompact {x : X | ε / 2 ≤ ‖F x‖} := isCompact_c0_superlevel F (half_pos hε)
    obtain ⟨t, _, htf, htc⟩ := (hE.image F.continuous).finite_cover_balls
      (show 0 < ε / 2 by positivity)
    let L : Set Y := ⋃ G ∈ t, {y | ε / 2 ≤ ‖G y‖}
    have hL : IsCompact L := htf.isCompact_biUnion fun G _ => isCompact_c0_superlevel G (half_pos hε)
    filter_upwards [(hE.prod hL).compl_mem_cocompact] with p hp
    rw [dist_zero_right]
    by_cases hx : ε / 2 ≤ ‖F p.1‖
    · have hy : p.2 ∉ L := fun hy => hp ⟨hx, hy⟩
      obtain ⟨G, hG, hb⟩ := mem_iUnion₂.mp (htc (mem_image_of_mem _ (show p.1 ∈ {x | ε / 2 ≤ ‖F x‖} from hx)))
      have h₁ : ‖G p.2‖ < ε / 2 := not_le.mp fun h => hy (mem_iUnion₂.mpr ⟨G, hG, h⟩)
      have h₂ : ‖F p.1 p.2 - G p.2‖ < ε / 2 := by
        rw [Metric.mem_ball, dist_eq_norm] at hb
        exact lt_of_le_of_lt ((F p.1 - G).toBCF.norm_coe_le_norm p.2) hb
      have h₃ := norm_le_norm_sub_add (F p.1 p.2) (G p.2)
      linarith
    · exact lt_of_le_of_lt ((F p.1).toBCF.norm_coe_le_norm p.2)
        ((not_le.mp hx).trans (half_lt_self hε))

end Curry

section Suspension

variable {K : Type v} [Group K] [TopologicalSpace K] (P : ProperSupportedObject.{u,v} K)

def suspFunction (f : C₀(openCube 1 × P.space,ℂ)) : C₀(openCube 1,P.obj.alg.carrier) :=
  ⟨⟨fun t => P.centerHom (c0Curry f t),
    (nonUnitalStarHom_continuous P.centerHom).comp (c0Curry f).continuous⟩, by
    have h := ((nonUnitalStarHom_continuous P.centerHom).tendsto 0).comp
      (c0Curry f).zero_at_infty'
    rwa [map_zero] at h⟩

theorem suspFunction_apply (f : C₀(openCube 1 × P.space,ℂ)) (t : openCube 1) :
    suspFunction P f t = P.centerHom (c0Curry f t) := rfl

def suspHomRaw : C₀(openCube 1 × P.space,ℂ) →⋆ₙₐ[ℂ] C₀(openCube 1,P.obj.alg.carrier) where
  toFun := suspFunction P
  map_zero' := ZeroAtInftyContinuousMap.ext fun t => by
    change P.centerHom (c0Curry 0 t) = 0
    rw [show c0Curry (0 : C₀(openCube 1 × P.space,ℂ)) t = 0 from rfl, map_zero]
  map_add' a b := ZeroAtInftyContinuousMap.ext fun t => by
    change P.centerHom (c0Curry (a + b) t) = P.centerHom (c0Curry a t) + P.centerHom (c0Curry b t)
    rw [show c0Curry (a + b) t = c0Curry a t + c0Curry b t from rfl, map_add]
  map_mul' a b := ZeroAtInftyContinuousMap.ext fun t => by
    change P.centerHom (c0Curry (a * b) t) = P.centerHom (c0Curry a t) * P.centerHom (c0Curry b t)
    rw [show c0Curry (a * b) t = c0Curry a t * c0Curry b t from rfl, map_mul]
  map_smul' r a := ZeroAtInftyContinuousMap.ext fun t => by
    change P.centerHom (c0Curry (r • a) t) = r • P.centerHom (c0Curry a t)
    rw [show c0Curry (r • a) t = r • c0Curry a t from rfl, map_smul]
  map_star' a := ZeroAtInftyContinuousMap.ext fun t => by
    change P.centerHom (c0Curry (star a) t) = star (P.centerHom (c0Curry a t))
    rw [show c0Curry (star a) t = star (c0Curry a t) from rfl, map_star]

def suspCenter : C₀(openCube 1 × P.space,ℂ) →⋆ₙₐ[ℂ] P.obj.susp.alg.carrier := suspHomRaw P

theorem suspCenter_dense : Dense {a : P.obj.susp.alg.carrier | ∃ f b, suspCenter P f * b = a} := by
  intro a
  rw [Metric.mem_closure_iff]
  intro ε hε
  let a' : C₀(openCube 1,P.obj.alg.carrier) := a
  have hT : IsCompact {t : openCube 1 | ε / 4 ≤ ‖a' t‖} := isCompact_c0_superlevel a' (by positivity)
  obtain ⟨L, hL, h⟩ := exists_compact_unit P.centerHom P.nondegenerate (hT.image a'.continuous)
    (show 0 < ε / 2 by positivity)
  obtain ⟨φ, hφ, h1⟩ := exists_c0_one L hL
  obtain ⟨ψ, hψ, h2⟩ := exists_c0_one _ hT
  let f : C₀(openCube 1 × P.space,ℂ) :=
    ⟨⟨fun z => ψ z.1 * φ z.2, (ψ.continuous.comp continuous_fst).mul (φ.continuous.comp continuous_snd)⟩, by
      change Tendsto (fun z : openCube 1 × P.space => ψ z.1 * φ z.2) (cocompact _) (𝓝 0)
      rw [← coprod_cocompact]
      refine Tendsto.sup ?_ ?_
      · refine squeeze_zero_norm (fun z => ?_) (tendsto_zero_iff_norm_tendsto_zero.mp
          ((zero_at_infty ψ).comp tendsto_comap))
        rw [norm_mul]
        exact mul_le_of_le_one_right (norm_nonneg _) ((φ.toBCF.norm_coe_le_norm _).trans hφ)
      · refine squeeze_zero_norm (fun z => ?_) (tendsto_zero_iff_norm_tendsto_zero.mp
          ((zero_at_infty φ).comp tendsto_comap))
        rw [norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) ((ψ.toBCF.norm_coe_le_norm _).trans hψ)⟩
  have hf (t : openCube 1) : c0Curry f t = ψ t • φ :=
    ZeroAtInftyContinuousMap.ext fun _ => rfl
  refine ⟨suspCenter P f * a, ⟨f, a, rfl⟩, ?_⟩
  rw [dist_eq_norm, norm_sub_rev]
  refine lt_of_le_of_lt ((BoundedContinuousFunction.norm_le (half_pos hε).le).mpr fun t => ?_)
    (half_lt_self hε)
  change ‖(suspHomRaw P f * a' - a') t‖ ≤ ε / 2
  rw [ZeroAtInftyContinuousMap.sub_apply, ZeroAtInftyContinuousMap.mul_apply]
  change ‖P.centerHom (c0Curry f t) * a' t - a' t‖ ≤ ε / 2
  rw [hf, map_smul, smul_mul_assoc]
  by_cases ht : ε / 4 ≤ ‖a' t‖
  · rw [h2 ht, Pi.one_apply, one_smul]
    exact (h φ hφ h1 _ ⟨t, ht, rfl⟩).le
  · have h₁ : ‖ψ t • (P.centerHom φ * a' t)‖ ≤ ‖a' t‖ := by
      rw [norm_smul]
      refine (mul_le_of_le_one_left (norm_nonneg _) ((ψ.toBCF.norm_coe_le_norm _).trans hψ)).trans ?_
      exact (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _)
        ((NonUnitalStarAlgHom.norm_apply_le P.centerHom _).trans hφ))
    have h₂ := norm_sub_le (ψ t • (P.centerHom φ * a' t)) (a' t)
    linarith [not_le.mp ht]

def suspProper : ProperSupportedObject.{u,v} K :=
  let act : MulAction K (openCube 1 × P.space) :=
    { smul := fun k z => (z.1, k • z.2)
      one_smul := fun z => Prod.ext rfl (one_smul K z.2)
      mul_smul := fun a b z => Prod.ext rfl (mul_smul a b z.2) }
  have cont : ContinuousSMul K (openCube 1 × P.space) :=
    ⟨(continuous_fst.comp continuous_snd).prodMk
      (continuous_fst.smul (continuous_snd.comp continuous_snd))⟩
  { obj := P.obj.susp
    space := openCube 1 × P.space
    lc := inferInstance
    action := act
    continuousAction := cont
    properAction := properSMul_of_equivariant (Prod.snd : openCube 1 × P.space → P.space)
      continuous_snd (fun _ _ => rfl)
    centerHom := suspCenter P
    central := fun f a => by
      change Commute (suspHomRaw P f) (show C₀(openCube 1,P.obj.alg.carrier) from a)
      refine ZeroAtInftyContinuousMap.ext fun t => ?_
      rw [ZeroAtInftyContinuousMap.mul_apply, ZeroAtInftyContinuousMap.mul_apply]
      exact (P.central (c0Curry f t) _).eq
    nondegenerate := suspCenter_dense P
    equivariant := fun g f f' hf => by
      change Bost.Statement.suspensionAction P.obj.alg.action 1 g (suspHomRaw P f) = suspHomRaw P f'
      refine ZeroAtInftyContinuousMap.ext fun t => ?_
      change P.obj.alg.action g (P.centerHom (c0Curry f t)) =
        P.centerHom (c0Curry f' t)
      exact P.equivariant g _ _ fun x => hf (t, x) }

end Suspension

section Tensor

variable {X Y : Type u} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y]

def c0Up : C₀(X,ℂ) →⋆ₙₐ[ℂ] C₀(X,CUnit.{u}) where
  toFun f := ⟨⟨fun x => ULift.up (f x), continuous_uliftUp.comp f.continuous⟩,
    (continuous_uliftUp.tendsto 0).comp f.zero_at_infty'⟩
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_smul' _ _ := rfl
  map_star' _ := rfl

omit [T2Space X] [LocallyCompactSpace X] in
theorem c0Up_bijective : Function.Bijective (c0Up (X := X)) := by
  refine ⟨fun f g h => ZeroAtInftyContinuousMap.ext fun x =>
    congrArg (fun F : C₀(X,CUnit.{u}) => (F x).down) h, fun F => ?_⟩
  exact ⟨⟨⟨fun x => (F x).down, continuous_uliftDown.comp F.continuous⟩,
    (continuous_uliftDown.tendsto 0).comp F.zero_at_infty'⟩, rfl⟩

def c0TensorFlat : MinimalTensor C₀(X,ℂ) C₀(Y,ℂ) →⋆ₙₐ[ℂ] C₀(X,MinimalTensor CUnit.{u} C₀(Y,ℂ)) :=
  (constantTensorHom (X := X) (N := CUnit.{u}) (D := C₀(Y,ℂ))).comp
    (minimalMapBoth (c0Up (X := X)) (NonUnitalStarAlgHom.id ℂ C₀(Y,ℂ)))

omit [T2Space Y] [LocallyCompactSpace Y] in
theorem c0TensorFlat_bijective : Function.Bijective (c0TensorFlat (X := X) (Y := Y)) := by
  let e : C₀(X,ℂ) ≃⋆ₐ[ℂ] C₀(X,CUnit.{u}) :=
    StarAlgEquiv.ofBijective (c0Up (X := X)) c0Up_bijective
  let d : C₀(X,CUnit.{u}) →⋆ₙₐ[ℂ] C₀(X,ℂ) := NonUnitalStarAlgHom.ofClass e.symm
  have h₁ : d.comp (c0Up (X := X)) = NonUnitalStarAlgHom.id ℂ C₀(X,ℂ) :=
    NonUnitalStarAlgHom.ext fun f => e.symm_apply_apply f
  have h₂ : (c0Up (X := X)).comp d = NonUnitalStarAlgHom.id ℂ C₀(X,CUnit.{u}) :=
    NonUnitalStarAlgHom.ext fun f => e.apply_symm_apply f
  let m := minimalMapBoth (c0Up (X := X)) (NonUnitalStarAlgHom.id ℂ C₀(Y,ℂ))
  let n := minimalMapBoth d (NonUnitalStarAlgHom.id ℂ C₀(Y,ℂ))
  have hl (z : MinimalTensor C₀(X,ℂ) C₀(Y,ℂ)) : n (m z) = z := by
    change (n.comp m) z = z
    rw [← minimalMapBoth_comp, h₁, NonUnitalStarAlgHom.id_comp, minimalMapBoth_id]
    rfl
  have hr (z : MinimalTensor C₀(X,CUnit.{u}) C₀(Y,ℂ)) : m (n z) = z := by
    change (m.comp n) z = z
    rw [← minimalMapBoth_comp, h₂, NonUnitalStarAlgHom.id_comp, minimalMapBoth_id]
    rfl
  have hm : Function.Bijective m := Function.bijective_iff_has_inverse.mpr ⟨n, hl, hr⟩
  have hc : Function.Bijective (constantTensorHom (X := X) (N := CUnit.{u}) (D := C₀(Y,ℂ))) :=
    ⟨constantTensorHom_injective, constantTensorHom_surjective⟩
  exact hc.comp hm

def c0ValueHom : MinimalTensor CUnit.{u} C₀(Y,ℂ) →⋆ₙₐ[ℂ] C₀(Y,ℂ) :=
  let e : C₀(Y,ℂ) ≃⋆ₐ[ℂ] MinimalTensor CUnit.{u} C₀(Y,ℂ) := StarAlgEquiv.ofBijective (unitElementary _)
    ⟨unitElementary_injective _, unitElementary_surjective _⟩
  NonUnitalStarAlgHom.ofClass e.symm

omit [T2Space Y] [LocallyCompactSpace Y] in
theorem c0ValueHom_unit (g : C₀(Y,ℂ)) : c0ValueHom (unitElementary C₀(Y,ℂ) g) = g := by
  let e : C₀(Y,ℂ) ≃⋆ₐ[ℂ] MinimalTensor CUnit.{u} C₀(Y,ℂ) := StarAlgEquiv.ofBijective (unitElementary _)
    ⟨unitElementary_injective _, unitElementary_surjective _⟩
  exact e.symm_apply_apply g

omit [T2Space Y] [LocallyCompactSpace Y] in
theorem c0ValueHom_injective : Function.Injective (c0ValueHom (Y := Y)) := by
  let e : C₀(Y,ℂ) ≃⋆ₐ[ℂ] MinimalTensor CUnit.{u} C₀(Y,ℂ) := StarAlgEquiv.ofBijective (unitElementary _)
    ⟨unitElementary_injective _, unitElementary_surjective _⟩
  exact e.symm.injective

def c0Curried (z : MinimalTensor C₀(X,ℂ) C₀(Y,ℂ)) : C₀(X,C₀(Y,ℂ)) :=
  ⟨⟨fun x => c0ValueHom (c0TensorFlat z x),
    (nonUnitalStarHom_continuous c0ValueHom).comp (c0TensorFlat z).continuous⟩, by
    have h := ((nonUnitalStarHom_continuous (c0ValueHom (Y := Y))).tendsto 0).comp
      (c0TensorFlat z).zero_at_infty'
    rwa [map_zero] at h⟩

def c0TensorToProduct : MinimalTensor C₀(X,ℂ) C₀(Y,ℂ) →⋆ₙₐ[ℂ] C₀(X × Y,ℂ) where
  toFun z := c0Uncurry (c0Curried z)
  map_zero' := ZeroAtInftyContinuousMap.ext fun p => by
    change c0ValueHom (c0TensorFlat 0 p.1) p.2 = 0
    rw [map_zero, ZeroAtInftyContinuousMap.zero_apply, map_zero]
    rfl
  map_add' a b := ZeroAtInftyContinuousMap.ext fun p => by
    change c0ValueHom (c0TensorFlat (a + b) p.1) p.2 =
      c0ValueHom (c0TensorFlat a p.1) p.2 + c0ValueHom (c0TensorFlat b p.1) p.2
    rw [map_add, ZeroAtInftyContinuousMap.add_apply, map_add]
    rfl
  map_mul' a b := ZeroAtInftyContinuousMap.ext fun p => by
    change c0ValueHom (c0TensorFlat (a * b) p.1) p.2 =
      c0ValueHom (c0TensorFlat a p.1) p.2 * c0ValueHom (c0TensorFlat b p.1) p.2
    rw [map_mul, ZeroAtInftyContinuousMap.mul_apply, map_mul]
    rfl
  map_smul' r a := ZeroAtInftyContinuousMap.ext fun p => by
    change c0ValueHom (c0TensorFlat (r • a) p.1) p.2 = r • c0ValueHom (c0TensorFlat a p.1) p.2
    rw [map_smul, ZeroAtInftyContinuousMap.smul_apply, map_smul]
    rfl
  map_star' a := ZeroAtInftyContinuousMap.ext fun p => by
    change c0ValueHom (c0TensorFlat (star a) p.1) p.2 = star (c0ValueHom (c0TensorFlat a p.1) p.2)
    rw [map_star, ZeroAtInftyContinuousMap.star_apply, map_star]
    rfl

omit [T2Space Y] [LocallyCompactSpace Y] in
theorem c0TensorToProduct_bijective : Function.Bijective (c0TensorToProduct (X := X) (Y := Y)) := by
  constructor
  · intro a b h
    apply c0TensorFlat_bijective.injective
    refine ZeroAtInftyContinuousMap.ext fun x => c0ValueHom_injective ?_
    refine ZeroAtInftyContinuousMap.ext fun y => ?_
    exact congrArg (fun F : C₀(X × Y,ℂ) => F (x, y)) h
  · intro F
    let G : C₀(X,MinimalTensor CUnit.{u} C₀(Y,ℂ)) :=
      ⟨⟨fun x => unitElementary C₀(Y,ℂ) (c0Curry F x),
        (nonUnitalStarHom_continuous (unitElementary C₀(Y,ℂ))).comp (c0Curry F).continuous⟩, by
        have h := ((nonUnitalStarHom_continuous (unitElementary C₀(Y,ℂ))).tendsto 0).comp
          (c0Curry F).zero_at_infty'
        rwa [map_zero] at h⟩
    obtain ⟨z, hz⟩ := c0TensorFlat_bijective.surjective G
    refine ⟨z, ZeroAtInftyContinuousMap.ext fun p => ?_⟩
    change c0ValueHom (c0TensorFlat z p.1) p.2 = F p
    rw [hz]
    change c0ValueHom (unitElementary C₀(Y,ℂ) (c0Curry F p.1)) p.2 = F p
    rw [c0ValueHom_unit]
    rfl

omit [T2Space X] [LocallyCompactSpace X] [T2Space Y] [LocallyCompactSpace Y] in
theorem c0TensorToProduct_elementary (f : C₀(X,ℂ)) (g : C₀(Y,ℂ)) (x : X) (y : Y) :
    c0TensorToProduct (minimalElementary f g) (x, y) = f x * g y := by
  change c0ValueHom (c0TensorFlat (minimalElementary f g) x) y = f x * g y
  have h : c0TensorFlat (minimalElementary f g) x = unitElementary C₀(Y,ℂ) (f x • g) := by
    change constantEval x (minimalMapBoth c0Up (NonUnitalStarAlgHom.id ℂ C₀(Y,ℂ))
      (minimalElementary f g)) = _
    rw [minimalMapBoth_elementary]
    change minimalMapBoth (c0EvalHom CUnit.{u} x) (NonUnitalStarAlgHom.id ℂ C₀(Y,ℂ))
      (minimalElementary (c0Up f) g) = _
    rw [minimalMapBoth_elementary]
    exact unitElementary_scalar _ _ _
  rw [h, c0ValueHom_unit]
  rfl

def c0ProductTensor : C₀(X × Y,ℂ) ≃⋆ₐ[ℂ] MinimalTensor C₀(X,ℂ) C₀(Y,ℂ) :=
  (StarAlgEquiv.ofBijective c0TensorToProduct c0TensorToProduct_bijective).symm

omit [T2Space Y] [LocallyCompactSpace Y] in
theorem c0ProductTensor_toProduct (z : MinimalTensor C₀(X,ℂ) C₀(Y,ℂ)) :
    c0ProductTensor (c0TensorToProduct z) = z :=
  (StarAlgEquiv.ofBijective c0TensorToProduct c0TensorToProduct_bijective).symm_apply_apply z

omit [T2Space Y] [LocallyCompactSpace Y] in
theorem c0TensorToProduct_productTensor (f : C₀(X × Y,ℂ)) :
    c0TensorToProduct (c0ProductTensor f) = f :=
  (StarAlgEquiv.ofBijective c0TensorToProduct c0TensorToProduct_bijective).apply_symm_apply f

end Tensor

theorem minimal_elementary_induction {A D : Type u} [NonUnitalCStarAlgebra A]
    [NonUnitalCStarAlgebra D] {S : Set (MinimalTensor A D)} (hS : IsClosed S) (h0 : (0 : MinimalTensor A D) ∈ S)
    (hadd : ∀ x ∈ S, ∀ y ∈ S, x + y ∈ S) (hsmul : ∀ (r : ℂ), ∀ x ∈ S, r • x ∈ S)
    (he : ∀ a d, minimalElementary a d ∈ S) (z : MinimalTensor A D) : z ∈ S := by
  have hs : (Submodule.span ℂ (Set.range fun p : A × D => minimalElementary p.1 p.2) :
      Set (MinimalTensor A D)) ⊆ S := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨⟨a, d⟩, rfl⟩ := hx
      exact he a d
    | zero => exact h0
    | add x y _ _ hx hy => exact hadd x hx y hy
    | smul r x _ hx => exact hsmul r x hx
  exact closure_minimal hs hS (dense_minimalElementary z)

section TensorProper

variable {K : Type v} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [LocallyCompactSpace K]
  (P : ProperSupportedObject.{u,v} K) (B : Obj.{u} ℂ K) {Y : Type u} [TopologicalSpace Y] [T2Space Y]
  [LocallyCompactSpace Y] [SecondCountableTopology Y] [MulAction K Y] [ContinuousSMul K Y]
  (c : C₀(Y,ℂ) →⋆ₙₐ[ℂ] B.alg.carrier)

local notation "𝔄" => P.obj.alg.carrier
local notation "𝔇" => B.alg.carrier

def tensorCenterRaw : MinimalTensor C₀(P.space,ℂ) C₀(Y,ℂ) →⋆ₙₐ[ℂ] MinimalTensor 𝔄 𝔇 :=
  minimalMapBoth P.centerHom c

def tensorCenter : C₀(P.space × Y,ℂ) →⋆ₙₐ[ℂ] (P.obj.tensor B).alg.carrier :=
  (shrinkUp : MinimalTensor 𝔄 𝔇 →⋆ₙₐ[ℂ] External.Tensor 𝔄 𝔇).comp
    ((tensorCenterRaw P B c).comp
      (NonUnitalStarAlgHom.ofClass (c0ProductTensor (X := P.space) (Y := Y))))

omit [IsTopologicalGroup K] [LocallyCompactSpace K] [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y] [MulAction K Y] [ContinuousSMul K Y] in
theorem tensorCenterRaw_commute (hc : ∀ (f : C₀(Y,ℂ)) (a : 𝔇), Commute (c f) a)
    (z : MinimalTensor C₀(P.space,ℂ) C₀(Y,ℂ)) (w : MinimalTensor 𝔄 𝔇) :
    Commute (tensorCenterRaw P B c z) w := by
  have hcont := nonUnitalStarHom_continuous (tensorCenterRaw P B c)
  have h₁ (f : C₀(P.space,ℂ)) (g : C₀(Y,ℂ)) (a : 𝔄) (d : 𝔇) :
      Commute (tensorCenterRaw P B c (minimalElementary f g)) (minimalElementary a d) := by
    change minimalMapBoth P.centerHom c (minimalElementary f g) * minimalElementary a d =
      minimalElementary a d * minimalMapBoth P.centerHom c (minimalElementary f g)
    rw [minimalMapBoth_elementary]
    refine Subtype.ext ?_
    change spatialElementary (P.centerHom f) (c g) * spatialElementary a d =
      spatialElementary a d * spatialElementary (P.centerHom f) (c g)
    rw [← spatialElementary_mul, ← spatialElementary_mul, (P.central f a).eq, (hc g d).eq]
  have h₂ (f : C₀(P.space,ℂ)) (g : C₀(Y,ℂ)) :
      Commute (tensorCenterRaw P B c (minimalElementary f g)) w := by
    refine minimal_elementary_induction (S := {w | Commute (tensorCenterRaw P B c (minimalElementary f g)) w})
      (isClosed_eq (continuous_const.mul continuous_id) (continuous_id.mul continuous_const))
      (Commute.zero_right _) (fun x hx y hy => hx.add_right hy) (fun r x hx => hx.smul_right r)
      (h₁ f g) w
  refine minimal_elementary_induction (S := {z | Commute (tensorCenterRaw P B c z) w})
    (isClosed_eq (hcont.mul continuous_const) (continuous_const.mul hcont)) ?_ ?_ ?_ h₂ z
  · change Commute (tensorCenterRaw P B c 0) w
    rw [map_zero]
    exact Commute.zero_left _
  · intro x hx y hy
    change Commute (tensorCenterRaw P B c (x + y)) w
    rw [map_add]
    exact Commute.add_left hx hy
  · intro r x hx
    change Commute (tensorCenterRaw P B c (r • x)) w
    rw [map_smul]
    exact Commute.smul_left hx r

omit [IsTopologicalGroup K] [LocallyCompactSpace K] [SecondCountableTopology Y] [MulAction K Y] [ContinuousSMul K Y] in
theorem tensorCenterRaw_dense (hd : Dense {a : 𝔇 | ∃ f b, c f * b = a}) :
    Dense {z : MinimalTensor 𝔄 𝔇 | ∃ f b, tensorCenterRaw P B c (c0ProductTensor f) * b = z} := by
  let SA : Set 𝔄 := {a | ∃ L : Set P.space, IsCompact L ∧ ∃ f b, (∀ x ∉ L, f x = 0) ∧ P.centerHom f * b = a}
  let SD : Set 𝔇 := {a | ∃ L : Set Y, IsCompact L ∧ ∃ f b, (∀ x ∉ L, f x = 0) ∧ c f * b = a}
  have hdense {Z : Type u} [TopologicalSpace Z] [T2Space Z] [LocallyCompactSpace Z] {E : Type u}
      [NonUnitalCStarAlgebra E] (e : C₀(Z,ℂ) →⋆ₙₐ[ℂ] E) (he : Dense {a : E | ∃ f b, e f * b = a}) :
      Dense {a : E | ∃ L : Set Z, IsCompact L ∧ ∃ f b, (∀ x ∉ L, f x = 0) ∧ e f * b = a} := by
    refine (Dense.mono (s₂ := closure _) ?_ he).of_closure
    rintro _ ⟨f, b, rfl⟩
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨f', hf', L, hL, h0⟩ := exists_compactSupport_near f
      (ε := ε / (2 * (‖b‖ + 1))) (by positivity)
    refine ⟨e f' * b, ⟨L, hL, f', b, h0, rfl⟩, ?_⟩
    rw [dist_eq_norm, ← sub_mul, ← map_sub]
    refine lt_of_le_of_lt ((norm_mul_le _ _).trans (mul_le_mul
      ((NonUnitalStarAlgHom.norm_apply_le e _).trans hf') (show ‖b‖ ≤ ‖b‖ + 1 by linarith)
      (norm_nonneg _) (by positivity))) ?_
    have : ‖b‖ + 1 ≠ 0 := by positivity
    rw [show ε / (2 * (‖b‖ + 1)) * (‖b‖ + 1) = ε / 2 by field_simp]
    exact half_lt_self hε
  have hSA : Dense SA := hdense P.centerHom P.nondegenerate
  have hSD : Dense SD := hdense c hd
  let T : Set (MinimalTensor 𝔄 𝔇) := Set.image2 (fun a d => minimalElementary a d) SA SD
  have hT : (Submodule.span ℂ T : Set (MinimalTensor 𝔄 𝔇)) ⊆
      {z | ∃ f b, tensorCenterRaw P B c (c0ProductTensor f) * b = z} := by
    intro z hz
    have h : ∃ L : Set P.space, IsCompact L ∧ ∃ M : Set Y, IsCompact M ∧
        ∀ (φ : C₀(P.space,ℂ)) (ψ : C₀(Y,ℂ)), EqOn φ 1 L → EqOn ψ 1 M →
          tensorCenterRaw P B c (minimalElementary φ ψ) * z = z := by
      induction hz using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨a, ⟨L, hL, f, a', hf, rfl⟩, d, ⟨M, hM, g, d', hg, rfl⟩, rfl⟩ := hz
        refine ⟨L, hL, M, hM, fun φ ψ hφ hψ => ?_⟩
        have h₁ : φ * f = f := by
          refine ZeroAtInftyContinuousMap.ext fun x => ?_
          change φ x * f x = f x
          by_cases hx : x ∈ L
          · rw [hφ hx, Pi.one_apply, one_mul]
          · rw [hf x hx, mul_zero]
        have h₂ : ψ * g = g := by
          refine ZeroAtInftyContinuousMap.ext fun x => ?_
          change ψ x * g x = g x
          by_cases hx : x ∈ M
          · rw [hψ hx, Pi.one_apply, one_mul]
          · rw [hg x hx, mul_zero]
        change minimalMapBoth P.centerHom c (minimalElementary φ ψ) *
          minimalElementary (P.centerHom f * a') (c g * d') = _
        rw [minimalMapBoth_elementary]
        refine Subtype.ext ?_
        change spatialElementary (P.centerHom φ) (c ψ) *
          spatialElementary (P.centerHom f * a') (c g * d') = _
        rw [← spatialElementary_mul, ← mul_assoc, ← map_mul, h₁, ← mul_assoc (c ψ), ← map_mul c, h₂]
        rfl
      | zero => exact ⟨∅, isCompact_empty, ∅, isCompact_empty, fun _ _ _ _ => mul_zero _⟩
      | add x y _ _ hx hy =>
        obtain ⟨L, hL, M, hM, h⟩ := hx
        obtain ⟨L', hL', M', hM', h'⟩ := hy
        refine ⟨L ∪ L', hL.union hL', M ∪ M', hM.union hM', fun φ ψ hφ hψ => ?_⟩
        rw [mul_add, h φ ψ (hφ.mono subset_union_left) (hψ.mono subset_union_left),
          h' φ ψ (hφ.mono subset_union_right) (hψ.mono subset_union_right)]
      | smul r x _ hx =>
        obtain ⟨L, hL, M, hM, h⟩ := hx
        refine ⟨L, hL, M, hM, fun φ ψ hφ hψ => ?_⟩
        rw [mul_smul_comm, h φ ψ hφ hψ]
    obtain ⟨L, hL, M, hM, h⟩ := h
    obtain ⟨φ, -, hφ⟩ := exists_c0_one L hL
    obtain ⟨ψ, -, hψ⟩ := exists_c0_one M hM
    refine ⟨c0TensorToProduct (minimalElementary φ ψ), z, ?_⟩
    rw [c0ProductTensor_toProduct]
    exact h φ ψ hφ hψ
  refine Dense.mono hT ?_
  intro z
  have hc : IsClosed (closure (Submodule.span ℂ T : Set (MinimalTensor 𝔄 𝔇))) := isClosed_closure
  have he (a : 𝔄) (d : 𝔇) : minimalElementary a d ∈
      closure (Submodule.span ℂ T : Set (MinimalTensor 𝔄 𝔇)) := by
    have hcont : Continuous fun p : 𝔄 × 𝔇 => minimalElementary p.1 p.2 :=
      (spatialBilinear 𝔄 𝔇).continuous₂.subtype_mk (fun p => spatialElementary_mem p.1 p.2)
    have hmem : (a, d) ∈ closure (SA ×ˢ SD) := by
      rw [closure_prod_eq]
      exact ⟨hSA a, hSD d⟩
    refine closure_mono ?_ (image_closure_subset_closure_image hcont ⟨_, hmem, rfl⟩)
    rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
    exact Submodule.subset_span ⟨x, hx, y, hy, rfl⟩
  refine minimal_elementary_induction hc (subset_closure (Submodule.zero_mem _)) ?_ ?_ he z
  · intro x hx y hy
    exact map_mem_closure₂ continuous_add hx hy fun a ha b hb => Submodule.add_mem _ ha hb
  · intro r x hx
    exact map_mem_closure (continuous_const_smul r) hx fun a ha => Submodule.smul_mem _ r ha

omit [IsTopologicalGroup K] [LocallyCompactSpace K] [T2Space Y] [LocallyCompactSpace Y]
  [SecondCountableTopology Y] in
theorem c0ProductTensor_translate (k : K) (f f' : C₀(P.space × Y,ℂ))
    (h : ∀ p : P.space × Y, f' p = f (k⁻¹ • p.1, k⁻¹ • p.2))
    (hc : ∀ (j : K) (g g' : C₀(Y,ℂ)), (∀ y, g' y = g (j⁻¹ • y)) → B.alg.action j (c g) = c g') :
    tensorCenterRaw P B c (c0ProductTensor f') =
      minimalAction P.obj.alg.action B.alg.action k (tensorCenterRaw P B c (c0ProductTensor f)) := by
  let αX : IsometricAction ℂ K C₀(P.space,ℂ) :=
    zeroAtInftyAction (𝕜 := ℂ) (G := K) (X := P.space) (A := ℂ)
  let αY : IsometricAction ℂ K C₀(Y,ℂ) := zeroAtInftyAction (𝕜 := ℂ) (G := K) (X := Y) (A := ℂ)
  have : αX.PreservesStar := ⟨fun _ _ => ZeroAtInftyContinuousMap.ext fun _ => rfl⟩
  have : αY.PreservesStar := ⟨fun _ _ => ZeroAtInftyContinuousMap.ext fun _ => rfl⟩
  let T := minimalMapBoth (actionHom αX k) (actionHom αY k)
  have hT (z : MinimalTensor C₀(P.space,ℂ) C₀(Y,ℂ)) (p : P.space × Y) :
      c0TensorToProduct (T z) p = c0TensorToProduct z (k⁻¹ • p.1, k⁻¹ • p.2) := by
    refine minimal_elementary_induction (S := {z | ∀ p : P.space × Y,
      c0TensorToProduct (T z) p = c0TensorToProduct z (k⁻¹ • p.1, k⁻¹ • p.2)}) ?_ ?_ ?_ ?_ ?_ z p
    · have hev (q : P.space × Y) : Continuous fun F : C₀(P.space × Y,ℂ) => F q :=
        (BoundedContinuousFunction.evalCLM ℂ q).continuous.comp
          ZeroAtInftyContinuousMap.isometry_toBCF.continuous
      refine (Set.ext fun z => mem_iInter.symm : _ = ⋂ q : P.space × Y,
        {z : MinimalTensor C₀(P.space,ℂ) C₀(Y,ℂ) |
          c0TensorToProduct (T z) q = c0TensorToProduct z (k⁻¹ • q.1, k⁻¹ • q.2)}) ▸
        isClosed_iInter fun q => isClosed_eq ((hev q).comp
        ((nonUnitalStarHom_continuous c0TensorToProduct).comp (nonUnitalStarHom_continuous T))) ?_
      exact (hev _).comp (nonUnitalStarHom_continuous c0TensorToProduct)
    · intro q
      rw [map_zero, map_zero]
      rfl
    · intro x hx y hy q
      rw [map_add, map_add, map_add, ZeroAtInftyContinuousMap.add_apply,
        ZeroAtInftyContinuousMap.add_apply, hx q, hy q]
    · intro r x hx q
      rw [map_smul, map_smul, map_smul, ZeroAtInftyContinuousMap.smul_apply,
        ZeroAtInftyContinuousMap.smul_apply, hx q]
    · intro a b q
      change c0TensorToProduct (minimalMapBoth (actionHom αX k) (actionHom αY k)
        (minimalElementary a b)) q = _
      rw [minimalMapBoth_elementary]
      change c0TensorToProduct (minimalElementary (αX k a) (αY k b)) (q.1, q.2) = _
      rw [c0TensorToProduct_elementary, c0TensorToProduct_elementary]
      rfl
  have hf : c0ProductTensor f' = T (c0ProductTensor f) := by
    have h₁ : c0TensorToProduct (T (c0ProductTensor f)) = f' := by
      refine ZeroAtInftyContinuousMap.ext fun p => ?_
      rw [hT, c0TensorToProduct_productTensor, h]
    rw [← h₁, c0ProductTensor_toProduct]
  rw [hf]
  have h₂ : P.centerHom.comp (actionHom αX k) = (actionHom P.obj.alg.action k).comp P.centerHom := by
    refine NonUnitalStarAlgHom.ext fun g => ?_
    exact (P.equivariant k g (αX k g) fun _ => rfl).symm
  have h₃ : c.comp (actionHom αY k) = (actionHom B.alg.action k).comp c := by
    refine NonUnitalStarAlgHom.ext fun g => ?_
    exact (hc k g (αY k g) fun _ => rfl).symm
  change (minimalMapBoth P.centerHom c).comp (minimalMapBoth (actionHom αX k) (actionHom αY k))
      (c0ProductTensor f) =
    (minimalMapBoth (actionHom P.obj.alg.action k) (actionHom B.alg.action k)).comp
      (minimalMapBoth P.centerHom c) (c0ProductTensor f)
  rw [← minimalMapBoth_comp, ← minimalMapBoth_comp, h₂, h₃]

def tensorProper (hc : ∀ (f : C₀(Y,ℂ)) (a : 𝔇), Commute (c f) a)
    (hd : Dense {a : 𝔇 | ∃ f b, c f * b = a})
    (he : ∀ (k : K) (g g' : C₀(Y,ℂ)), (∀ y, g' y = g (k⁻¹ • y)) → B.alg.action k (c g) = c g') :
    ProperSupportedObject.{u,v} K :=
  { obj := P.obj.tensor B
    space := P.space × Y
    properAction := properSMul_of_equivariant (Prod.fst : P.space × Y → P.space) continuous_fst
      (fun _ _ => rfl)
    centerHom := tensorCenter P B c
    central := fun f a => by
      have h := tensorCenterRaw_commute P B c hc (c0ProductTensor f) (shrinkDown a)
      have h' := h.map (shrinkUp : MinimalTensor 𝔄 𝔇 →⋆ₙₐ[ℂ] External.Tensor 𝔄 𝔇)
      rwa [show (shrinkUp : MinimalTensor 𝔄 𝔇 →⋆ₙₐ[ℂ] External.Tensor 𝔄 𝔇) (shrinkDown a) = a from
        Equiv.symm_apply_apply _ _] at h'
    nondegenerate := by
      intro a
      rw [Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨z, ⟨f, b, rfl⟩, hz⟩ := Metric.mem_closure_iff.mp
        (tensorCenterRaw_dense P B c hd (shrinkDown a)) ε hε
      refine ⟨tensorCenter P B c f * (show (P.obj.tensor B).alg.carrier from shrinkUp b),
        ⟨f, shrinkUp b, rfl⟩, ?_⟩
      have h : tensorCenter P B c f * (show (P.obj.tensor B).alg.carrier from shrinkUp b) =
          (shrinkUp (tensorCenterRaw P B c (c0ProductTensor f) * b) : External.Tensor 𝔄 𝔇) :=
        (map_mul (shrinkUp : MinimalTensor 𝔄 𝔇 →⋆ₙₐ[ℂ] External.Tensor 𝔄 𝔇) _ _).symm
      rw [h]
      change dist (show External.Tensor 𝔄 𝔇 from a)
        (shrinkUp (tensorCenterRaw P B c (c0ProductTensor f) * b)) < ε
      rw [dist_eq_norm]
      have he : (show External.Tensor 𝔄 𝔇 from a) -
          (shrinkUp (tensorCenterRaw P B c (c0ProductTensor f) * b) : External.Tensor 𝔄 𝔇) =
          (shrinkUp (shrinkDown a - tensorCenterRaw P B c (c0ProductTensor f) * b) :
            External.Tensor 𝔄 𝔇) := by
        rw [map_sub]
        congr 1
        exact (Equiv.symm_apply_apply _ _).symm
      rw [he, NonUnitalStarAlgHom.norm_map (shrinkUp : MinimalTensor 𝔄 𝔇 →⋆ₙₐ[ℂ] External.Tensor 𝔄 𝔇)
        (shrinkEquiv (X := MinimalTensor 𝔄 𝔇)).symm.injective, ← dist_eq_norm]
      exact hz
    equivariant := fun k f f' hf => by
      have h := c0ProductTensor_translate P B c k f f' hf he
      change shrinkUp (minimalAction P.obj.alg.action B.alg.action k
        (shrinkDown (shrinkUp (tensorCenterRaw P B c (c0ProductTensor f))))) =
        shrinkUp (tensorCenterRaw P B c (c0ProductTensor f'))
      rw [show shrinkDown (shrinkUp (tensorCenterRaw P B c (c0ProductTensor f))) =
        tensorCenterRaw P B c (c0ProductTensor f) from Equiv.apply_symm_apply _ _, h] }

end TensorProper

section InducedProper

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  (K : Subgroup G) [hK : IsClosed (K : Set G)]

local instance : LocallyCompactSpace K := hK.locallyCompactSpace

variable (Q : ProperSupportedObject.{max u v,v} K)

def Twisted : Type max u v := G × Q.space

instance : TopologicalSpace (Twisted K Q) := inferInstanceAs (TopologicalSpace (G × Q.space))
instance : T2Space (Twisted K Q) := inferInstanceAs (T2Space (G × Q.space))
instance : LocallyCompactSpace (Twisted K Q) := inferInstanceAs (LocallyCompactSpace (G × Q.space))
instance : SecondCountableTopology (Twisted K Q) :=
  inferInstanceAs (SecondCountableTopology (G × Q.space))

instance : MulAction K (Twisted K Q) where
  smul k p := (p.1 * (k : G)⁻¹, k • (show G × Q.space from p).2)
  one_smul p := Prod.ext (by
    change p.1 * ((1 : K) : G)⁻¹ = p.1
    rw [OneMemClass.coe_one, inv_one, mul_one]) (one_smul K _)
  mul_smul a b p := Prod.ext (by
    change p.1 * ((a * b : K) : G)⁻¹ = p.1 * (b : G)⁻¹ * (a : G)⁻¹
    rw [Subgroup.coe_mul, mul_inv_rev, mul_assoc]) (mul_smul a b _)

instance : ContinuousSMul K (Twisted K Q) := by
  refine ⟨?_⟩
  have h : Continuous fun x : K × (G × Q.space) => (x.2.1 * (x.1 : G)⁻¹, x.1 • x.2.2) :=
    ((continuous_fst.comp continuous_snd).mul (continuous_subtype_val.comp continuous_fst).inv).prodMk
      (continuous_fst.smul (continuous_snd.comp continuous_snd))
  exact h

instance : ProperSMul K (Twisted K Q) :=
  properSMul_of_equivariant (fun p : Twisted K Q => (show G × Q.space from p).2)
    (show Continuous (fun p : G × Q.space => p.2) from continuous_snd) (fun _ _ => rfl)

abbrev InducedSpace : Type max u v := Quotient (MulAction.orbitRel K (Twisted K Q))

def inducedPoint (g : G) (y : Q.space) : InducedSpace K Q := Quotient.mk _ (show Twisted K Q from (g, y))

omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] hK in
theorem inducedProjection_openQuotient :
    IsOpenQuotientMap (Quotient.mk (MulAction.orbitRel K (Twisted K Q))) :=
  ⟨Quotient.mk_surjective, continuous_quotient_mk', isOpenMap_quotient_mk'_mul⟩

instance : LocallyCompactSpace (InducedSpace K Q) :=
  (inducedProjection_openQuotient K Q).locallyCompactSpace

instance : SecondCountableTopology (InducedSpace K Q) :=
  (inducedProjection_openQuotient K Q).secondCountableTopology

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] hK in
theorem inducedPoint_smul (g : G) (k : K) (y : Q.space) :
    inducedPoint K Q (g * k) y = inducedPoint K Q g (k • y) := by
  refine Quotient.sound (MulAction.orbitRel_apply.mpr ⟨k⁻¹, ?_⟩)
  refine Prod.ext ?_ ?_
  · change g * ((k⁻¹ : K) : G)⁻¹ = g * (k : G)
    rw [Subgroup.coe_inv, inv_inv]
  · change k⁻¹ • k • y = y
    rw [inv_smul_smul]

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] hK in
theorem inducedPoint_eq {g g' : G} {y y' : Q.space} (h : inducedPoint K Q g y = inducedPoint K Q g' y') :
    ∃ k : K, g = g' * (k : G)⁻¹ ∧ y = k • y' := by
  have hr : MulAction.orbitRel K (Twisted K Q) (show Twisted K Q from (g, y))
      (show Twisted K Q from (g', y')) := Quotient.exact h
  obtain ⟨k, hk⟩ := MulAction.orbitRel_apply.mp hr
  exact ⟨k, (congrArg Prod.fst hk).symm, (congrArg Prod.snd hk).symm⟩

omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] hK in
theorem continuous_inducedPoint : Continuous fun p : G × Q.space => inducedPoint K Q p.1 p.2 :=
  (inducedProjection_openQuotient K Q).continuous

instance : MulAction G (InducedSpace K Q) where
  smul h w := Quotient.lift (fun p : Twisted K Q =>
    inducedPoint K Q (h * (show G × Q.space from p).1) (show G × Q.space from p).2) (fun a b hab => by
      obtain ⟨k, hk⟩ := MulAction.orbitRel_apply.mp hab
      subst hk
      change inducedPoint K Q (h * ((show G × Q.space from b).1 * (k : G)⁻¹))
        (k • (show G × Q.space from b).2) =
        inducedPoint K Q (h * (show G × Q.space from b).1) (show G × Q.space from b).2
      rw [← inducedPoint_smul, mul_assoc, inv_mul_cancel_right]) w
  one_smul w := by
    obtain ⟨p, rfl⟩ := Quotient.mk_surjective w
    change inducedPoint K Q (1 * (show G × Q.space from p).1) (show G × Q.space from p).2 = _
    rw [one_mul]
    rfl
  mul_smul a b w := by
    obtain ⟨p, rfl⟩ := Quotient.mk_surjective w
    change inducedPoint K Q (a * b * (show G × Q.space from p).1) (show G × Q.space from p).2 =
      inducedPoint K Q (a * (b * (show G × Q.space from p).1)) (show G × Q.space from p).2
    rw [mul_assoc]

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] hK in
theorem inducedSpace_smul_point (h g : G) (y : Q.space) :
    h • inducedPoint K Q g y = inducedPoint K Q (h * g) y := rfl

instance : ContinuousSMul G (InducedSpace K Q) := by
  refine ⟨?_⟩
  have hq : IsOpenQuotientMap (Prod.map (id : G → G)
      (Quotient.mk (MulAction.orbitRel K (Twisted K Q)))) :=
    IsOpenQuotientMap.id.prodMap (inducedProjection_openQuotient K Q)
  apply hq.continuous_comp_iff.mp
  have h : Continuous fun x : G × (G × Q.space) => inducedPoint K Q (x.1 * x.2.1) x.2.2 :=
    (continuous_inducedPoint K Q).comp ((continuous_fst.mul (continuous_fst.comp continuous_snd)).prodMk
      (continuous_snd.comp continuous_snd))
  exact h

instance : ProperSMul G (InducedSpace K Q) := by
  rw [properSMul_iff_continuousSMul_ultrafilter_tendsto_t2]
  refine ⟨inferInstance, fun 𝒰 w₁ w₂ h => ?_⟩
  let π := Quotient.mk (MulAction.orbitRel K (Twisted K Q))
  have hπ := inducedProjection_openQuotient K Q
  obtain ⟨p₁, hp₁⟩ := Quotient.mk_surjective w₁
  obtain ⟨p₂, hp₂⟩ := Quotient.mk_surjective w₂
  obtain ⟨C₁, hC₁, hn₁⟩ := exists_compact_mem_nhds p₁
  obtain ⟨C₂, hC₂, hn₂⟩ := exists_compact_mem_nhds p₂
  have h₁ : Tendsto (fun x : G × InducedSpace K Q => x.1 • x.2) 𝒰 (𝓝 w₁) :=
    (continuous_fst.tendsto (w₁, w₂)).comp h
  have h₂ : Tendsto (fun x : G × InducedSpace K Q => x.2) 𝒰 (𝓝 w₂) :=
    (continuous_snd.tendsto (w₁, w₂)).comp h
  have e₁ : ∀ᶠ x in (𝒰 : Filter (G × InducedSpace K Q)), x.1 • x.2 ∈ π '' C₁ :=
    h₁.eventually_mem (hp₁ ▸ hπ.isOpenMap.image_mem_nhds hn₁)
  have e₂ : ∀ᶠ x in (𝒰 : Filter (G × InducedSpace K Q)), x.2 ∈ π '' C₂ :=
    h₂.eventually_mem (hp₂ ▸ hπ.isOpenMap.image_mem_nhds hn₂)
  have hc (x : G × InducedSpace K Q) : ∃ c d : Twisted K Q, ∃ k : K,
      x.1 • x.2 ∈ π '' C₁ → x.2 ∈ π '' C₂ → c ∈ C₂ ∧ d ∈ C₁ ∧ π c = x.2 ∧
        (show G × Q.space from d).1 = x.1 * (show G × Q.space from c).1 * (k : G)⁻¹ ∧
        (show G × Q.space from d).2 = k • (show G × Q.space from c).2 := by
    by_cases hx : x.1 • x.2 ∈ π '' C₁ ∧ x.2 ∈ π '' C₂
    swap
    · exact ⟨p₂, p₁, 1, fun a b => absurd ⟨a, b⟩ hx⟩
    obtain ⟨⟨d, hd, hdx⟩, ⟨c, hc, hcx⟩⟩ := hx
    have he : inducedPoint K Q (show G × Q.space from d).1 (show G × Q.space from d).2 =
        inducedPoint K Q (x.1 * (show G × Q.space from c).1) (show G × Q.space from c).2 := by
      change π d = x.1 • π c
      rw [hcx]
      exact hdx
    obtain ⟨k, hk₁, hk₂⟩ := inducedPoint_eq K Q he
    exact ⟨c, d, k, fun _ _ => ⟨hc, hd, hcx, hk₁, hk₂⟩⟩
  choose c d k hcd using hc
  have hev : ∀ᶠ x in (𝒰 : Filter (G × InducedSpace K Q)), c x ∈ C₂ ∧ d x ∈ C₁ ∧ π (c x) = x.2 ∧
      (show G × Q.space from d x).1 = x.1 * (show G × Q.space from c x).1 * (k x : G)⁻¹ ∧
      (show G × Q.space from d x).2 = k x • (show G × Q.space from c x).2 := by
    filter_upwards [e₁, e₂] with x a b
    exact hcd x a b
  obtain ⟨c₀, -, hc₀⟩ := hC₂.ultrafilter_le_nhds (𝒰.map c)
    (le_principal_iff.mpr (hev.mono fun _ h => h.1))
  obtain ⟨d₀, -, hd₀⟩ := hC₁.ultrafilter_le_nhds (𝒰.map d)
    (le_principal_iff.mpr (hev.mono fun _ h => h.2.1))
  have tc : Tendsto c 𝒰 (𝓝 c₀) := hc₀
  have td : Tendsto d 𝒰 (𝓝 d₀) := hd₀
  have tc₁ : Tendsto (fun x => (show G × Q.space from c x).1) 𝒰
      (𝓝 (show G × Q.space from c₀).1) :=
    ((show Continuous (fun p : G × Q.space => p.1) from continuous_fst).tendsto _).comp tc
  have tc₂ : Tendsto (fun x => (show G × Q.space from c x).2) 𝒰
      (𝓝 (show G × Q.space from c₀).2) :=
    ((show Continuous (fun p : G × Q.space => p.2) from continuous_snd).tendsto _).comp tc
  have td₁ : Tendsto (fun x => (show G × Q.space from d x).1) 𝒰
      (𝓝 (show G × Q.space from d₀).1) :=
    ((show Continuous (fun p : G × Q.space => p.1) from continuous_fst).tendsto _).comp td
  have td₂ : Tendsto (fun x => (show G × Q.space from d x).2) 𝒰
      (𝓝 (show G × Q.space from d₀).2) :=
    ((show Continuous (fun p : G × Q.space => p.2) from continuous_snd).tendsto _).comp td
  have hk : Tendsto (fun y : K × Q.space => (y.1 • y.2, y.2))
      (𝒰.map fun x => (k x, (show G × Q.space from c x).2))
      (𝓝 ((show G × Q.space from d₀).2, (show G × Q.space from c₀).2)) := by
    refine tendsto_map'_iff.mpr ((td₂.prodMk_nhds tc₂).congr' ?_)
    exact hev.mono fun x h => Prod.ext h.2.2.2.2 rfl
  obtain ⟨k₀, -, hk₀⟩ := (properSMul_iff_continuousSMul_ultrafilter_tendsto.mp
    (inferInstance : ProperSMul K Q.space)).2 _ _ _ hk
  have tk : Tendsto (fun x => (k x : G)) 𝒰 (𝓝 (k₀ : G)) :=
    (continuous_subtype_val.tendsto k₀).comp (tendsto_map'_iff.mp hk₀)
  refine ⟨(show G × Q.space from d₀).1 * (k₀ : G) * ((show G × Q.space from c₀).1)⁻¹,
    ((td₁.mul tk).mul tc₁.inv).congr' ?_⟩
  refine hev.mono fun x h => ?_
  change (show G × Q.space from d x).1 * (k x : G) * ((show G × Q.space from c x).1)⁻¹ = x.1
  rw [h.2.2.2.1, inv_mul_cancel_right, mul_inv_cancel_right]

def inducedFibreMap (g : G) : CocompactMap Q.space (InducedSpace K Q) where
  toFun y := inducedPoint K Q g y
  continuous_toFun := (continuous_inducedPoint K Q).comp (continuous_const.prodMk continuous_id)
  cocompact_tendsto' := by
    refine (hasBasis_cocompact.tendsto_iff hasBasis_cocompact).mpr fun E hE => ?_
    obtain ⟨D, hD, hED⟩ := exists_isCompact_image_superset
      (inducedProjection_openQuotient K Q).isOpenMap (inducedProjection_openQuotient K Q).surjective hE
    let D' : Set (G × Q.space) := D
    have hD' : IsCompact D' := hD
    let J : Set K := {k | ∃ d ∈ Prod.fst '' D', (g : G)⁻¹ * d = (k : G)⁻¹}
    have hJ : IsCompact J := by
      have h : IsCompact ((fun d : G => (g⁻¹ * d)⁻¹) '' (Prod.fst '' D')) :=
        (hD'.image continuous_fst).image (continuous_const.mul continuous_id).inv
      have hJe : J = Subtype.val ⁻¹' ((fun d : G => (g⁻¹ * d)⁻¹) '' (Prod.fst '' D')) := by
        ext k
        constructor
        · rintro ⟨d, hd, he⟩
          exact ⟨d, hd, by change (g⁻¹ * d)⁻¹ = (k : G); rw [he, inv_inv]⟩
        · rintro ⟨d, hd, he⟩
          refine ⟨d, hd, ?_⟩
          change (g⁻¹ * d)⁻¹ = (k : G) at he
          rw [← he, inv_inv]
      rw [hJe]
      exact hK.isClosedEmbedding_subtypeVal.isCompact_preimage h
    refine ⟨(fun p : K × Q.space => p.1⁻¹ • p.2) '' J ×ˢ (Prod.snd '' D'),
      (hJ.prod (hD'.image continuous_snd)).image
        (continuous_fst.inv.smul continuous_snd), fun y hy hm => hy ?_⟩
    obtain ⟨d, hd, he⟩ := hED hm
    have he' : inducedPoint K Q (show G × Q.space from d).1 (show G × Q.space from d).2 =
        inducedPoint K Q g y := he
    obtain ⟨k, h₁, h₂⟩ := inducedPoint_eq K Q he'
    refine ⟨(k, (show G × Q.space from d).2), ⟨⟨_, ⟨d, hd, rfl⟩, ?_⟩, ⟨d, hd, rfl⟩⟩, ?_⟩
    · rw [h₁, inv_mul_cancel_left]
    · change k⁻¹ • (show G × Q.space from d).2 = y
      rw [h₂, inv_smul_smul]

def inducedRestrict (g : G) (f : C₀(InducedSpace K Q,ℂ)) : C₀(Q.space,ℂ) := f.comp (inducedFibreMap K Q g)

omit [T2Space G] [SecondCountableTopology G] in
theorem norm_inducedRestrict_le (g : G) (f : C₀(InducedSpace K Q,ℂ)) : ‖inducedRestrict K Q g f‖ ≤ ‖f‖ :=
  (BoundedContinuousFunction.norm_le (norm_nonneg f)).mpr fun _ => f.toBCF.norm_coe_le_norm _

omit [T2Space G] [SecondCountableTopology G] in
theorem continuous_inducedRestrict (f : C₀(InducedSpace K Q,ℂ)) :
    Continuous fun g : G => inducedRestrict K Q g f := by
  let β := zeroAtInftyAction (𝕜 := ℂ) (G := G) (X := InducedSpace K Q) (A := ℂ)
  have hβ : Continuous fun g : G => β g⁻¹ f :=
    (IsometricAction.StronglyContinuous.continuous_orbit (α := β) f).comp continuous_inv
  have he (g : G) : inducedRestrict K Q g f = inducedRestrict K Q 1 (β g⁻¹ f) := by
    refine ZeroAtInftyContinuousMap.ext fun y => ?_
    change f (inducedPoint K Q g y) = f ((g⁻¹)⁻¹ • inducedPoint K Q 1 y)
    rw [inv_inv, inducedSpace_smul_point, mul_one]
  have hl : LipschitzWith 1 (fun f : C₀(InducedSpace K Q,ℂ) => inducedRestrict K Q 1 f) := by
    refine LipschitzWith.of_dist_le_mul fun a b => ?_
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
    have h : inducedRestrict K Q 1 a - inducedRestrict K Q 1 b = inducedRestrict K Q 1 (a - b) :=
      ZeroAtInftyContinuousMap.ext fun _ => rfl
    rw [h]
    exact norm_inducedRestrict_le K Q 1 (a - b)
  exact (hl.continuous.comp hβ).congr fun g => (he g).symm

def inducedProjectionCoset : C(InducedSpace K Q, G ⧸ K) :=
  ⟨Quotient.lift (fun p : Twisted K Q => (QuotientGroup.mk (show G × Q.space from p).1 : G ⧸ K))
    (fun a b hab => by
      obtain ⟨k, hk⟩ := MulAction.orbitRel_apply.mp hab
      subst hk
      refine QuotientGroup.eq.mpr ?_
      change ((show G × Q.space from b).1 * (k : G)⁻¹)⁻¹ * (show G × Q.space from b).1 ∈ K
      rw [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one]
      exact k.2), by
    exact (show Continuous (fun p : G × Q.space => (QuotientGroup.mk p.1 : G ⧸ K)) from
      continuous_quotient_mk'.comp continuous_fst).quotient_lift _⟩

local instance : (inducedAction K Q.obj.alg.action).StronglyContinuous :=
  inferInstanceAs (inducedAction K Q.obj.alg.action).StronglyContinuous

omit [T2Space G] [SecondCountableTopology G] in
theorem inducedRestrict_center_equivariant (f : C₀(InducedSpace K Q,ℂ)) (g : G) (k : K) :
    Q.centerHom (inducedRestrict K Q (g * k) f) =
      Q.obj.alg.action k⁻¹ (Q.centerHom (inducedRestrict K Q g f)) := by
  refine (Q.equivariant k⁻¹ _ _ fun y => ?_).symm
  change f (inducedPoint K Q (g * k) y) = f (inducedPoint K Q g ((k⁻¹)⁻¹ • y))
  rw [inv_inv, inducedPoint_smul]

def inducedCenterSection (f : C₀(InducedSpace K Q,ℂ)) : Induced K Q.obj.alg.action :=
  ⟨BoundedContinuousFunction.ofNormedAddCommGroup (fun g => Q.centerHom (inducedRestrict K Q g f))
    ((nonUnitalStarHom_continuous Q.centerHom).comp (continuous_inducedRestrict K Q f)) ‖f‖
    (fun g => (NonUnitalStarAlgHom.norm_apply_le Q.centerHom _).trans (norm_inducedRestrict_le K Q g f)),
    fun g k => inducedRestrict_center_equivariant K Q f g k,
    fun ε hε => by
      have hE : IsCompact {w : InducedSpace K Q | ε / 2 ≤ ‖f w‖} :=
        isCompact_c0_superlevel f (half_pos hε)
      refine ⟨_, hE.image (inducedProjectionCoset K Q).continuous, fun g hg => ?_⟩
      refine lt_of_le_of_lt ((NonUnitalStarAlgHom.norm_apply_le Q.centerHom _).trans
        ((BoundedContinuousFunction.norm_le (half_pos hε).le).mpr fun y => ?_)) (half_lt_self hε)
      change ‖f (inducedPoint K Q g y)‖ ≤ ε / 2
      by_contra h
      exact hg ⟨inducedPoint K Q g y, (not_le.mp h).le, rfl⟩⟩

omit [T2Space G] [SecondCountableTopology G] in
theorem inducedCenterSection_apply (f : C₀(InducedSpace K Q,ℂ)) (g : G) :
    (inducedCenterSection K Q f : G →ᵇ Q.obj.alg.carrier) g = Q.centerHom (inducedRestrict K Q g f) :=
  by simp only [inducedCenterSection, BoundedContinuousFunction.coe_ofNormedAddCommGroup]

def inducedCenter : C₀(InducedSpace K Q,ℂ) →⋆ₙₐ[ℂ] Induced K Q.obj.alg.action where
  toFun := inducedCenterSection K Q
  map_zero' := Subtype.ext (BoundedContinuousFunction.ext fun g => by
    rw [inducedCenterSection_apply, ZeroMemClass.coe_zero, BoundedContinuousFunction.coe_zero,
      Pi.zero_apply]
    exact (congrArg Q.centerHom (show inducedRestrict K Q g 0 = 0 from
      ZeroAtInftyContinuousMap.ext fun _ => rfl)).trans (map_zero _))
  map_add' x y := Subtype.ext (BoundedContinuousFunction.ext fun g => by
    simp only [AddMemClass.coe_add, BoundedContinuousFunction.add_apply, inducedCenterSection_apply]
    exact (congrArg Q.centerHom (show inducedRestrict K Q g (x + y) =
      inducedRestrict K Q g x + inducedRestrict K Q g y from
        ZeroAtInftyContinuousMap.ext fun _ => rfl)).trans (map_add _ _ _))
  map_mul' x y := Subtype.ext (BoundedContinuousFunction.ext fun g => by
    simp only [MulMemClass.coe_mul, BoundedContinuousFunction.mul_apply, inducedCenterSection_apply]
    exact (congrArg Q.centerHom (show inducedRestrict K Q g (x * y) =
      inducedRestrict K Q g x * inducedRestrict K Q g y from
        ZeroAtInftyContinuousMap.ext fun _ => rfl)).trans (map_mul _ _ _))
  map_smul' r x := Subtype.ext (BoundedContinuousFunction.ext fun g => by
    simp only [MonoidHom.id_apply, SetLike.val_smul, BoundedContinuousFunction.smul_apply,
      inducedCenterSection_apply]
    exact (congrArg Q.centerHom (show inducedRestrict K Q g (r • x) = r • inducedRestrict K Q g x from
      ZeroAtInftyContinuousMap.ext fun _ => rfl)).trans (map_smul _ _ _))
  map_star' x := Subtype.ext (BoundedContinuousFunction.ext fun g => by
    simp only [StarMemClass.coe_star, BoundedContinuousFunction.star_apply, inducedCenterSection_apply]
    exact (congrArg Q.centerHom (show inducedRestrict K Q g (star x) = star (inducedRestrict K Q g x) from
      ZeroAtInftyContinuousMap.ext fun _ => rfl)).trans (map_star _ _))

omit [T2Space G] [SecondCountableTopology G] in
theorem inducedCenter_apply (f : C₀(InducedSpace K Q,ℂ)) (g : G) :
    (inducedCenter K Q f : G →ᵇ Q.obj.alg.carrier) g = Q.centerHom (inducedRestrict K Q g f) :=
  inducedCenterSection_apply K Q f g

omit [SecondCountableTopology G] in
theorem inducedCenter_dense :
    Dense {a : Induced K Q.obj.alg.action | ∃ f b, inducedCenter K Q f * b = a} := by
  intro a
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨C, hC, hsmall⟩ := a.vanishes (ε / 8) (by positivity)
  obtain ⟨C', hC', hCC'⟩ := exists_isCompact_image_superset (f := (QuotientGroup.mk : G → G ⧸ K))
    QuotientGroup.isOpenMap_coe QuotientGroup.mk_surjective hC
  obtain ⟨L, hL, h⟩ := exists_compact_unit Q.centerHom Q.nondegenerate
    (hC'.image a.val.continuous) (show 0 < ε / 4 by positivity)
  have hE : IsCompact ((fun p : G × Q.space => inducedPoint K Q p.1 p.2) '' C' ×ˢ L) :=
    (hC'.prod hL).image (continuous_inducedPoint K Q)
  obtain ⟨φ, hφ, h1⟩ := exists_c0_one _ hE
  refine ⟨inducedCenter K Q φ * a, ⟨φ, a, rfl⟩, ?_⟩
  have hbound (g : G) : ‖Q.centerHom (inducedRestrict K Q g φ)‖ ≤ 1 :=
    (NonUnitalStarAlgHom.norm_apply_le Q.centerHom _).trans ((norm_inducedRestrict_le K Q g φ).trans hφ)
  have hnear (g : G) (hg : g ∈ C') :
      ‖Q.centerHom (inducedRestrict K Q g φ) * a.val g - a.val g‖ < ε / 4 := by
    refine h _ ((norm_inducedRestrict_le K Q g φ).trans hφ) (fun y hy => ?_) _ (mem_image_of_mem _ hg)
    exact h1 ⟨(g, y), ⟨hg, hy⟩, rfl⟩
  rw [dist_eq_norm, norm_sub_rev]
  refine lt_of_le_of_lt ((BoundedContinuousFunction.norm_le (half_pos hε).le).mpr fun g => ?_)
    (half_lt_self hε)
  have hval (x : G) : (inducedCenter K Q φ * a - a).val x =
      Q.centerHom (inducedRestrict K Q x φ) * a.val x - a.val x := by
    simp only [AddSubgroupClass.coe_sub, MulMemClass.coe_mul, BoundedContinuousFunction.sub_apply,
      BoundedContinuousFunction.mul_apply, inducedCenter_apply]
  change ‖(inducedCenter K Q φ * a - a).val g‖ ≤ ε / 2
  rw [hval]
  by_cases hg : (QuotientGroup.mk g : G ⧸ K) ∈ C
  · obtain ⟨g', hg', he⟩ := hCC' hg
    let k : K := ⟨g'⁻¹ * g, QuotientGroup.eq.mp he⟩
    have hk : g = g' * (k : G) := (mul_inv_cancel_left g' g).symm
    rw [← hval, hk, (inducedCenter K Q φ * a - a).apply_mul, IsometricAction.norm_apply, hval]
    exact (hnear g' hg').le.trans (by linarith)
  · have h₁ := hsmall g hg
    have h₂ : ‖Q.centerHom (inducedRestrict K Q g φ) * a.val g‖ ≤ ‖a.val g‖ :=
      (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (hbound g))
    have h₃ := norm_sub_le (Q.centerHom (inducedRestrict K Q g φ) * a.val g) (a.val g)
    linarith

def inducedProper : ProperSupportedObject.{max u v,v} G :=
  { obj := Q.obj.ind K
    space := InducedSpace K Q
    centerHom := inducedCenter K Q
    central := fun f a => by
      change Commute (inducedCenter K Q f) (show Induced K Q.obj.alg.action from a)
      refine Subtype.ext (BoundedContinuousFunction.ext fun g => ?_)
      exact (Q.central (inducedRestrict K Q g f) _).eq
    nondegenerate := inducedCenter_dense K Q
    equivariant := fun g f f' hf => by
      change Bost.Lafforgue.Dirac.inducedAction K Q.obj.alg.action g (inducedCenter K Q f) =
        inducedCenter K Q f'
      refine Subtype.ext (BoundedContinuousFunction.ext fun h => ?_)
      rw [Bost.Lafforgue.Dirac.inducedAction_apply, inducedCenter_apply, inducedCenter_apply]
      congr 1
      refine ZeroAtInftyContinuousMap.ext fun y => ?_
      change f (inducedPoint K Q (g⁻¹ * h) y) = f' (inducedPoint K Q h y)
      rw [hf]
      rfl }

end InducedProper

end Bost.MeyerNest
