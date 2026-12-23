module

public import Bost.Criterion.Gamma.DescentData
public import Bost.Analytic.HilbertModuleApproximateUnit
public import Mathlib.Analysis.CStarAlgebra.ApproximateUnit

@[expose] public noncomputable section

open Set Filter Topology
open scoped ZeroAtInfty CStarAlgebra MultiplierAlgebra

namespace Bost.Criterion.GammaLift

open KK Analytic Criterion.Gamma

section Operator

variable {D : Type*} [NonUnitalCStarAlgebra D]
  (N : HilbertModule ℂ D) (m : 𝓜(ℂ, D)) (hm : ∀ d, m.fst d = m.snd d)

include hm

theorem multiplier_left (a b : D) : m.fst a * b = a * m.fst b := by
  have h := m.central a b
  rwa [← hm a] at h

omit hm in
theorem multiplier_assoc' (a b : D) : m.fst (a * b) = m.fst a * b := by
  have h (c : D) : c * m.fst (a * b) = c * (m.fst a * b) := by
    rw [← m.central c (a * b), ← mul_assoc, m.central c a, mul_assoc]
  refine sub_eq_zero.mp (star_mul_self_eq_zero.mp ?_)
  rw [mul_sub, h, sub_self]

theorem multiplier_assoc (a b : D) : m.fst (a * b) = a * m.fst b :=
  (multiplier_assoc' m a b).trans (multiplier_left m hm a b)

theorem multiplier_star_fst (d : D) : (star m).fst d = star (m.fst (star d)) := by
  rw [DoubleCentralizer.star_fst, ← hm]

theorem multiplier_star_central (d : D) : (star m).fst d = (star m).snd d := by
  rw [DoubleCentralizer.star_fst, DoubleCentralizer.star_snd, hm]

omit hm in
theorem multiplier_norm_le (d : D) : ‖m.fst d‖ ≤ ‖m‖ * ‖d‖ := by
  rw [← DoubleCentralizer.norm_fst]
  exact m.fst.le_opNorm d

omit hm in
theorem norm_right_sq (d : D) (x : N.V) :
    ‖N.right d x‖ ^ 2 = ‖star d * N.inner x x * d‖ := by
  have h : N.inner (N.right d x) (N.right d x) = star d * N.inner x x * d := by
    rw [N.inner_right, ← N.inner_star x (N.right d x), N.inner_right, star_mul, N.inner_star]
  rw [← h, N.inner_norm]

theorem norm_right_multiplier_le (d : D) (x : N.V) :
    ‖N.right (m.fst d) x‖ ≤ ‖m‖ * ‖N.right d x‖ := by
  obtain ⟨s, hs⟩ := N.inner_positive x
  have h (e : D) : ‖N.right e x‖ = ‖s * e‖ := by
    have h2 : star e * N.inner x x * e = star (s * e) * (s * e) := by
      rw [hs, star_mul]
      simp only [mul_assoc]
    have h3 : ‖N.right e x‖ ^ 2 = ‖s * e‖ ^ 2 := by
      rw [norm_right_sq, h2, CStarRing.norm_star_mul_self, sq]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h3
  rw [h, h, ← multiplier_assoc m hm]
  exact multiplier_norm_le m _

theorem cauchy_multiplier [PartialOrder D] [StarOrderedRing D] (x : N.V) :
    ∃ y, Tendsto (fun e => N.right (m.fst e) x) (CStarAlgebra.approximateUnit D) (𝓝 y) := by
  have h := CStarAlgebra.increasingApproximateUnit D
  have : NeBot (CStarAlgebra.approximateUnit D) := h.neBot
  have hx : Tendsto (fun e => N.right e x) (CStarAlgebra.approximateUnit D) (𝓝 x) :=
    N.tendsto_right_of_approximateUnit _ id
      ((h.eventually_nonneg.and h.eventually_norm).mono fun d hd =>
        ⟨hd.1.isSelfAdjoint.star_eq, hd.2⟩) x (h.tendsto_mul_left (N.inner x x))
  refine cauchy_map_iff_exists_tendsto.mp (Metric.cauchy_iff.mpr ⟨inferInstance, fun ε hε => ?_⟩)
  have hd : 0 < ε / (2 * (‖m‖ + 1)) := by positivity
  refine ⟨_, image_mem_map (Metric.tendsto_nhds.mp hx _ hd), ?_⟩
  rintro _ ⟨e, he, rfl⟩ _ ⟨e', he', rfl⟩
  have h1 : N.right (m.fst e) x - N.right (m.fst e') x = N.right (m.fst (e - e')) x := by
    rw [map_sub, map_sub, sub_apply]
  have h2 : ‖N.right (e - e') x‖ < 2 * (ε / (2 * (‖m‖ + 1))) := by
    rw [map_sub, sub_apply, ← dist_eq_norm, two_mul]
    exact (dist_triangle_right _ _ x).trans_lt (add_lt_add he he')
  rw [dist_eq_norm, h1]
  calc ‖N.right (m.fst (e - e')) x‖ ≤ ‖m‖ * ‖N.right (e - e') x‖ :=
        norm_right_multiplier_le N m hm _ x
    _ ≤ (‖m‖ + 1) * ‖N.right (e - e') x‖ :=
        mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    _ < (‖m‖ + 1) * (2 * (ε / (2 * (‖m‖ + 1)))) := mul_lt_mul_of_pos_left h2 (by positivity)
    _ = ε := by field_simp

end Operator

section Module

variable {D : Type*} [NonUnitalCStarAlgebra D]
  (N : HilbertModule ℂ D) (m : 𝓜(ℂ, D)) (hm : ∀ d, m.fst d = m.snd d)

theorem exists_multiplier_operator (hm : ∀ d, m.fst d = m.snd d) :
    ∃ T : N.V →L[ℂ] N.V, ∀ (d : D) (x : N.V), T (N.right d x) = N.right (m.fst d) x := by
  let : PartialOrder D := CStarAlgebra.spectralOrder _
  let : StarOrderedRing D := CStarAlgebra.spectralOrderedRing _
  have h := CStarAlgebra.increasingApproximateUnit D
  have : NeBot (CStarAlgebra.approximateUnit D) := h.neBot
  choose T hT using cauchy_multiplier N m hm
  let L : N.V →ₗ[ℂ] N.V :=
    { toFun := T
      map_add' := fun x y => tendsto_nhds_unique (hT (x + y))
        (((hT x).add (hT y)).congr fun e => (map_add _ x y).symm)
      map_smul' := fun r x => tendsto_nhds_unique (hT (r • x))
        (((hT x).const_smul r).congr fun e => (map_smul _ r x).symm) }
  have hL (x : N.V) : ‖L x‖ ≤ ‖m‖ * ‖x‖ := by
    refine le_of_tendsto (hT x).norm (h.eventually_norm.mono fun e he => ?_)
    exact (norm_right_multiplier_le N m hm e x).trans (mul_le_mul_of_nonneg_left
      ((N.right_bound e x).trans (mul_le_of_le_one_left (norm_nonneg x) he)) (norm_nonneg _))
  refine ⟨L.mkContinuous ‖m‖ hL, fun d x => ?_⟩
  refine tendsto_nhds_unique (hT (N.right d x)) ?_
  have hc : Continuous fun e : D => N.right (m.fst e) x :=
    (ContinuousLinearMap.apply ℂ N.V x).continuous.comp
      (N.right.continuous.comp m.fst.continuous)
  refine ((hc.tendsto d).comp (h.tendsto_mul_left d)).congr fun e => ?_
  change N.right (m.fst (d * e)) x = N.right (m.fst e) (N.right d x)
  rw [multiplier_assoc m hm, N.right_mul]

def multiplierOperator : N.V →L[ℂ] N.V := (exists_multiplier_operator N m hm).choose

theorem multiplierOperator_right (d : D) (x : N.V) :
    multiplierOperator N m hm (N.right d x) = N.right (m.fst d) x :=
  (exists_multiplier_operator N m hm).choose_spec d x

theorem dense_right_range : DenseRange fun p : D × N.V => N.right p.1 p.2 := by
  let : PartialOrder D := CStarAlgebra.spectralOrder _
  let : StarOrderedRing D := CStarAlgebra.spectralOrderedRing _
  intro x
  refine closure_mono ?_ (N.mem_closure_right_range x)
  rintro _ ⟨d, rfl⟩
  exact ⟨(d, x), rfl⟩

theorem isAdjoint_multiplierOperator :
    N.IsAdjoint (multiplierOperator N m hm)
      (multiplierOperator N (star m) (multiplier_star_central m hm)) := by
  have hc : Continuous fun p : N.V × N.V => N.inner p.1 p.2 :=
    Metric.continuous_iff.mpr fun q ε hε => by
      have hcont : Continuous fun p : N.V × N.V =>
          ‖p.1 - q.1‖ * ‖p.2‖ + ‖q.1‖ * ‖p.2 - q.2‖ := by fun_prop
      have h0 := Metric.continuous_iff.mp hcont q ε hε
      obtain ⟨δ, hδ, h⟩ := h0
      refine ⟨δ, hδ, fun p hp => ?_⟩
      have h1 := h p hp
      rw [Real.dist_eq, sub_self, norm_zero, zero_mul, sub_self, norm_zero, mul_zero, add_zero,
        sub_zero] at h1
      have h2 : N.inner p.1 p.2 - N.inner q.1 q.2 =
          N.inner (p.1 - q.1) p.2 + N.inner q.1 (p.2 - q.2) := by
        have hs (a b y : N.V) : N.inner (a - b) y = N.inner a y - N.inner b y := by
          rw [← N.inner_star, ← N.inner_star y a, ← N.inner_star y b, ← star_sub]
          exact congrArg star (map_sub (N.innerLinear y) a b)
        have hr : N.inner q.1 (p.2 - q.2) = N.inner q.1 p.2 - N.inner q.1 q.2 :=
          map_sub (N.innerLinear q.1) _ _
        rw [hs, hr]
        abel
      rw [dist_eq_norm, h2]
      exact ((norm_add_le _ _).trans (add_le_add (N.inner_bound _ _)
        (N.inner_bound _ _))).trans_lt ((le_abs_self _).trans_lt h1)
  have key (d e : D) (x y : N.V) :
      N.inner (multiplierOperator N m hm (N.right d x)) (N.right e y) =
        N.inner (N.right d x)
          (multiplierOperator N (star m) (multiplier_star_central m hm) (N.right e y)) := by
    have hl (a b : D) : N.inner (N.right a x) (N.right b y) = star a * N.inner x y * b := by
      rw [N.inner_right, ← N.inner_star y (N.right a x), N.inner_right, star_mul, N.inner_star]
    rw [multiplierOperator_right, multiplierOperator_right, hl, hl]
    apply star_injective
    simp only [star_mul, star_star]
    rw [multiplier_star_fst m hm, star_star, ← mul_assoc, ← mul_assoc,
      ← multiplier_left m hm, multiplier_assoc' m]
  intro x y
  refine (dense_right_range N).induction_on (p := fun x => ∀ y,
    N.inner (multiplierOperator N m hm x) y = N.inner x
      (multiplierOperator N (star m) (multiplier_star_central m hm) y)) x ?_ (fun x => ?_) y
  · simp only [ofPred_forall]
    exact isClosed_iInter fun y => isClosed_eq
      (hc.comp ((multiplierOperator N m hm).continuous.prodMk continuous_const))
      (hc.comp (continuous_id.prodMk continuous_const))
  · obtain ⟨d, x⟩ := x
    intro y
    refine (dense_right_range N).induction_on (p := fun y =>
      N.inner (multiplierOperator N m hm (N.right d x)) y = N.inner (N.right d x)
        (multiplierOperator N (star m) (multiplier_star_central m hm) y)) y ?_ (fun p => ?_)
    · exact isClosed_eq (hc.comp (continuous_const.prodMk continuous_id))
        (hc.comp (continuous_const.prodMk (multiplierOperator N _ _).continuous))
    · exact key d p.1 x p.2

def moduleMultiplier : N.adjointable :=
  ⟨multiplierOperator N m hm, _, isAdjoint_multiplierOperator N m hm⟩

theorem star_moduleMultiplier :
    star (moduleMultiplier N m hm) =
      moduleMultiplier N (star m) (multiplier_star_central m hm) :=
  Subtype.ext ((N.isAdjoint_star (moduleMultiplier N m hm)).unique
    (isAdjoint_multiplierOperator N m hm))

theorem moduleMultiplier_right (d : D) (x : N.V) :
    (moduleMultiplier N m hm).val (N.right d x) = N.right (m.fst d) x :=
  multiplierOperator_right N m hm d x

theorem adjointable_ext_right {S T : N.V →L[ℂ] N.V}
    (h : ∀ (d : D) (x : N.V), S (N.right d x) = T (N.right d x)) : S = T :=
  ContinuousLinearMap.ext fun x => (dense_right_range N).induction_on
    (p := fun z => S z = T z) x (isClosed_eq S.continuous T.continuous) fun p => h p.1 p.2

theorem moduleMultiplier_commute (T : N.adjointable) :
    moduleMultiplier N m hm * T = T * moduleMultiplier N m hm := by
  refine Subtype.ext (adjointable_ext_right N fun d x => ?_)
  have hr := (N.isAdjoint_star T).rightLinear
  change (moduleMultiplier N m hm).val (T.val (N.right d x)) =
    T.val ((moduleMultiplier N m hm).val (N.right d x))
  rw [hr, moduleMultiplier_right, moduleMultiplier_right, hr]

end Module

section Central

variable {G : Type*} [Group G] [TopologicalSpace G] {D : Obj ℂ G}
  {Y : Type*} [TopologicalSpace Y] [MulAction G Y] (θ : CentralAction D Y)
  (N : HilbertModule ℂ D.alg.carrier)

def moduleCentral : C₀(Y, ℂ) →⋆ₙₐ[ℂ] N.adjointable where
  toFun f := moduleMultiplier N (θ.hom f) (θ.central f)
  map_smul' r f := Subtype.ext (adjointable_ext_right N fun d x => by
    change (moduleMultiplier N _ _).val (N.right d x) =
      r • (moduleMultiplier N _ _).val (N.right d x)
    have h : (θ.hom (r • f)).fst d = r • (θ.hom f).fst d := by rw [map_smul]; rfl
    rw [moduleMultiplier_right, moduleMultiplier_right, h, map_smul,
      smul_apply])
  map_zero' := Subtype.ext (adjointable_ext_right N fun d x => by
    change (moduleMultiplier N _ _).val (N.right d x) = 0
    have h : (θ.hom 0).fst d = 0 := by rw [map_zero]; rfl
    rw [moduleMultiplier_right, h, map_zero, zero_apply])
  map_add' f f' := Subtype.ext (adjointable_ext_right N fun d x => by
    change (moduleMultiplier N _ _).val (N.right d x) =
      (moduleMultiplier N _ _).val (N.right d x) + (moduleMultiplier N _ _).val (N.right d x)
    have h : (θ.hom (f + f')).fst d = (θ.hom f).fst d + (θ.hom f').fst d := by
      rw [map_add]; rfl
    rw [moduleMultiplier_right, moduleMultiplier_right, moduleMultiplier_right, h, map_add,
      add_apply])
  map_mul' f f' := Subtype.ext (adjointable_ext_right N fun d x => by
    change (moduleMultiplier N _ _).val (N.right d x) =
      (moduleMultiplier N _ _).val ((moduleMultiplier N _ _).val (N.right d x))
    have h : (θ.hom (f * f')).fst d = (θ.hom f).fst ((θ.hom f').fst d) := by
      rw [map_mul]; rfl
    rw [moduleMultiplier_right, moduleMultiplier_right, moduleMultiplier_right, h])
  map_star' f := by
    refine Eq.trans ?_ (star_moduleMultiplier N (θ.hom f) (θ.central f)).symm
    refine Subtype.ext (adjointable_ext_right N fun d x => ?_)
    change (moduleMultiplier N _ _).val (N.right d x) =
      (moduleMultiplier N (star (θ.hom f)) (multiplier_star_central _ (θ.central f))).val
        (N.right d x)
    have h : (θ.hom (star f)).fst d = (star (θ.hom f)).fst d := by rw [map_star]
    rw [moduleMultiplier_right, moduleMultiplier_right, h]

theorem moduleCentral_right (f : C₀(Y, ℂ)) (d : D.alg.carrier) (x : N.V) :
    (moduleCentral θ N f).val (N.right d x) = N.right ((θ.hom f).fst d) x :=
  moduleMultiplier_right N _ _ d x

theorem moduleCentral_commute (f : C₀(Y, ℂ)) (T : N.adjointable) :
    moduleCentral θ N f * T = T * moduleCentral θ N f :=
  moduleMultiplier_commute N _ _ T

end Central

end Bost.Criterion.GammaLift
