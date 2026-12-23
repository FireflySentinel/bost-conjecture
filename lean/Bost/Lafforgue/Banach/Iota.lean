module

public import Bost.Lafforgue.Banach.Functor
public import Bost.Lafforgue.Banach.Source
public import Bost.KK.Homomorphism
public import Bost.LocallyCompact.KasparovLeftCoefficientFunctor
public import Bost.Lafforgue.Banach.Conj
public import Bost.LocallyCompact.KasparovGroupRestriction
public import Bost.LocallyCompact.KasparovHomotopyClassesZero
public import Bost.Analytic.HilbertModuleComplete
public import Bost.Analytic.BanachApproximateSurjection
public import Mathlib.Analysis.CStarAlgebra.ApproximateUnit
public import Bost.KK.RealCStar.Positive

@[expose] public section

noncomputable section
open scoped unitInterval
open Filter Topology Bost.Analytic Bost.Analytic.BanachPair Bost.LocallyCompact

namespace Bost.Lafforgue

universe w


class ContractiveApproxUnit (B : Type*) [NonUnitalNormedRing B] : Prop where
  exists_uniform {K : Set B} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ e : B, ‖e‖ ≤ 1 ∧ ∀ b ∈ K, ‖b - b * e‖ ≤ ε

instance ContractiveApproxUnit.ofCStar (B : Type*) [NonUnitalCStarAlgebra B] [PartialOrder B]
    [StarOrderedRing B] : ContractiveApproxUnit B where
  exists_uniform {K} hK {ε} hε := by
    obtain ⟨t, -, htf, hcover⟩ := finite_cover_balls_of_compact hK (show 0 < ε / 4 by positivity)
    have hl := CStarAlgebra.increasingApproximateUnit B
    have h1 : ∀ᶠ e in CStarAlgebra.approximateUnit B, ∀ m ∈ t, ‖m - m * e‖ < ε / 2 := by
      rw [htf.eventually_all]
      intro m _
      filter_upwards [(hl.tendsto_mul_left m).eventually
        (Metric.ball_mem_nhds m (show 0 < ε / 2 by positivity))] with e he
      rw [dist_eq_norm, norm_sub_rev] at he
      exact he
    obtain ⟨e, he1, he2⟩ := (h1.and hl.eventually_norm).exists
    refine ⟨e, he2, fun b hb => ?_⟩
    obtain ⟨m, hm, hbm⟩ := Set.mem_iUnion₂.mp (hcover hb)
    rw [Metric.mem_ball, dist_eq_norm] at hbm
    have key : b - b * e = (b - m) + (m - m * e) - (b - m) * e := by noncomm_ring
    have h3 : ‖(b - m) * e‖ ≤ ‖b - m‖ :=
      (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) he2)
    have h4 := norm_sub_le ((b - m) + (m - m * e)) ((b - m) * e)
    have h5 := norm_add_le (b - m) (m - m * e)
    have h6 := he1 m hm
    rw [key]
    linarith

instance ContractiveApproxUnit.path (B : Type*) [NonUnitalNormedRing B] [ContractiveApproxUnit B] :
    ContractiveApproxUnit C(I, B) where
  exists_uniform {K} hK {ε} hε := by
    let K' : Set B := (fun p : C(I, B) × I => p.1 p.2) '' (K ×ˢ Set.univ)
    have hK' : IsCompact K' := (hK.prod isCompact_univ).image continuous_eval
    obtain ⟨e, he1, he2⟩ := ContractiveApproxUnit.exists_uniform hK' hε
    refine ⟨ContinuousMap.const I e, (ContinuousMap.norm_le _ zero_le_one).mpr fun _ => he1,
      fun f hf => (ContinuousMap.norm_le _ hε.le).mpr fun s => ?_⟩
    exact he2 (f s) ⟨(f, s), ⟨hf, Set.mem_univ _⟩, rfl⟩

theorem ContractiveApproxUnit.of_finset {B : Type*} [NonUnitalNormedRing B]
    (h : ∀ (t : Finset B) {δ : ℝ}, 0 < δ → ∃ e : B, ‖e‖ ≤ 1 ∧ ∀ b ∈ t, ‖b - b * e‖ ≤ δ) :
    ContractiveApproxUnit B where
  exists_uniform {K} hK {ε} hε := by
    obtain ⟨t, -, htf, hcover⟩ := finite_cover_balls_of_compact hK (show 0 < ε / 4 by positivity)
    obtain ⟨e, he2, he1⟩ := h htf.toFinset (show 0 < ε / 2 by positivity)
    refine ⟨e, he2, fun b hb => ?_⟩
    obtain ⟨m, hm, hbm⟩ := Set.mem_iUnion₂.mp (hcover hb)
    rw [Metric.mem_ball, dist_eq_norm] at hbm
    have key : b - b * e = (b - m) + (m - m * e) - (b - m) * e := by noncomm_ring
    have h3 : ‖(b - m) * e‖ ≤ ‖b - m‖ :=
      (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) he2)
    have h4 := norm_sub_le ((b - m) + (m - m * e)) ((b - m) * e)
    have h5 := norm_add_le (b - m) (m - m * e)
    have h6 := he1 m (htf.mem_toFinset.mpr hm)
    rw [key]
    linarith

section RealApprox

open Bost.KK.RealCStar

variable {A : Type*} [NonUnitalNormedRing A] [StarRing A] [CStarRing A] [NormedSpace ℝ A]
  [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [StarModule ℝ A] [CompleteSpace A]

theorem real_approx_finset (hA : Statement.IsCStar ℝ A) (t : Finset A) {δ : ℝ} (hδ : 0 < δ) :
    ∃ e : A, ‖e‖ ≤ 1 ∧ ∀ b ∈ t, ‖b - b * e‖ ≤ δ := by
  classical
  have hR := specReal_unitization hA
  set n : ℝ := 2 / δ ^ 2 with hn_def
  have hn : 0 < n := by positivity
  set h : A := ∑ b ∈ t, star b * b with hh_def
  have hinr_sum : ((h : A) : Unitization ℝ A) = ∑ b ∈ t, ((star b * b : A) : Unitization ℝ A) :=
    map_sum (Unitization.inrNonUnitalAlgHom ℝ A) _ _
  have hpos0 : Pos (0 : Unitization ℝ A) := by
    simpa using pos_algebraMap (R := Unitization ℝ A) (le_refl (0 : ℝ))
  have hHpos : Pos ((h : A) : Unitization ℝ A) := by
    rw [hinr_sum]
    exact Finset.sum_induction _ Pos (fun _ _ ha hb => ha.add hR hb) hpos0
      fun b _ => pos_inr_star_mul_self hA b
  set K : Unitization ℝ A := ((n • h : A) : Unitization ℝ A) with hK_def
  have hKs : K = n • ((h : A) : Unitization ℝ A) := Unitization.inr_smul ℝ n h
  have hKpos : Pos K := by
    rw [hKs]
    exact hHpos.smul hR hn.le
  have hunit : IsUnit (1 + K) := by
    have hm : (-1 : ℝ) ∉ spectrum ℝ K := fun hm => absurd (hKpos.2 hm) (by norm_num)
    have h1 := spectrum.notMem_iff.mp hm
    have h2 : algebraMap ℝ (Unitization ℝ A) (-1) - K = -(1 + K) := by
      rw [map_neg, map_one]
      abel
    rw [h2] at h1
    simpa using h1.neg
  obtain ⟨U, hU⟩ := hunit
  set u : Unitization ℝ A := ((U⁻¹ : (Unitization ℝ A)ˣ) : Unitization ℝ A) with hu_def
  have hu1 : u * (1 + K) = 1 := by rw [← hU]; exact U.inv_mul
  have hu2 : (1 + K) * u = 1 := by rw [← hU]; exact U.mul_inv
  have hcommK : Commute u K := by
    have h1 : u * (1 + K) = (1 + K) * u := hu1.trans hu2.symm
    rw [mul_add, add_mul, mul_one, one_mul] at h1
    exact add_left_cancel h1
  have hstar1 : star (1 : Unitization ℝ A) = 1 :=
    Unitization.ext (by change star (1 : ℝ) = 1; rfl) (by change star (0 : A) = 0; exact star_zero _)
  have hsa : IsSelfAdjoint u := by
    have h1 : star u * (1 + K) = 1 := by
      calc star u * (1 + K) = star u * star (1 + K) := by
            rw [star_add, hstar1, hKpos.1.star_eq]
        _ = star ((1 + K) * u) := (star_mul (1 + K) u).symm
        _ = 1 := by rw [hu2, hstar1]
    show star u = u
    calc star u = star u * ((1 + K) * u) := by rw [hu2, mul_one]
      _ = (star u * (1 + K)) * u := (mul_assoc _ _ _).symm
      _ = u := by rw [h1, one_mul]
  have key1 : u - u * u = u * K * u := by
    have h1 : u = u * u + u * K * u := by
      calc u = u * ((1 + K) * u) := by rw [hu2, mul_one]
        _ = u * u + u * K * u := by noncomm_ring
    calc u - u * u = (u * u + u * K * u) - u * u := by rw [← h1]
      _ = u * K * u := by abel
  obtain ⟨s, hspos, hss, hscomm⟩ := hKpos.sqrt hR
  have hus : Commute u s := hscomm u hcommK
  have hsu : IsSelfAdjoint (s * u) := by
    show star (s * u) = s * u
    calc star (s * u) = star u * star s := star_mul s u
      _ = u * s := congrArg₂ (· * ·) hsa.star_eq hspos.1.star_eq
      _ = s * u := hus.eq
  have huKu : Pos (u * K * u) := by
    have h1 : (s * u) * (s * u) = u * K * u := by
      calc (s * u) * (s * u) = s * (u * s) * u := by noncomm_ring
        _ = s * (s * u) * u := by rw [hus.eq]
        _ = K * u * u := by rw [← hss]; noncomm_ring
        _ = u * K * u := by rw [hcommK.eq]
    rw [← h1]
    exact pos_mul_self hR hsu
  have hnorm_sq (x : Unitization ℝ A) (hx : IsSelfAdjoint x) : ‖x * x‖ = ‖x‖ * ‖x‖ := by
    have h1 := CStarRing.norm_star_mul_self (x := x)
    rwa [hx.star_eq] at h1
  have hu_le : ‖u‖ ≤ 1 := by
    have h1 := (pos_mul_self hR hsa).norm_le hR (key1 ▸ huKu)
    rw [hnorm_sq u hsa] at h1
    nlinarith [norm_nonneg u]
  have hsv : IsSelfAdjoint (1 - u) := by
    show star (1 - u) = 1 - u
    rw [star_sub, hstar1, hsa.star_eq]
  have hv_le : ‖1 - u‖ ≤ 1 := by
    have h2 : (1 - u) - (1 - u) * (1 - u) = u - u * u := by simp only [sub_mul, mul_sub, one_mul, mul_one]; abel
    have h1 := (pos_mul_self hR hsv).norm_le hR (h2 ▸ key1 ▸ huKu)
    rw [hnorm_sq _ hsv] at h1
    nlinarith [norm_nonneg (1 - u)]
  have hufst : u.fst = 1 := by
    have := congrArg (fun x : Unitization ℝ A => x.fst) hu1
    simpa [K] using this
  have hv : (((1 - u).snd : A) : Unitization ℝ A) = 1 - u :=
    Unitization.ext (by simp [hufst]) (by simp)
  refine ⟨(1 - u).snd, ?_, fun b hb => ?_⟩
  · rw [← Unitization.norm_inr (𝕜 := ℝ), hv]
    exact hv_le
  have hbu : (((b - b * (1 - u).snd : A)) : Unitization ℝ A) = (b : Unitization ℝ A) * u := by
    rw [Unitization.inr_sub, Unitization.inr_mul, hv]
    rw [mul_sub, mul_one, sub_sub_cancel]
  have hz (y : A) : ((y : Unitization ℝ A) * u) = ((((y : Unitization ℝ A) * u).snd : A) : Unitization ℝ A) :=
    Unitization.ext (by simp) rfl
  have hf (y : A) : u * ((star y * y : A) : Unitization ℝ A) * u =
      ((star (((y : Unitization ℝ A) * u).snd) * ((y : Unitization ℝ A) * u).snd : A) : Unitization ℝ A) := by
    rw [Unitization.inr_mul, Unitization.inr_star, Unitization.inr_mul, Unitization.inr_star,
      ← hz y]
    rw [show star ((y : Unitization ℝ A) * u) = star u * star (y : Unitization ℝ A) from
      star_mul (y : Unitization ℝ A) u, hsa.star_eq]
    simp only [mul_assoc]
  have hfpos (y : A) : Pos (u * ((star y * y : A) : Unitization ℝ A) * u) := by
    rw [hf]
    exact pos_inr_star_mul_self hA _
  have hsplit : u * ((h : A) : Unitization ℝ A) * u =
      ∑ y ∈ t, u * ((star y * y : A) : Unitization ℝ A) * u := by
    rw [hinr_sum, Finset.mul_sum, Finset.sum_mul]
  have hrest : Pos (u * ((h : A) : Unitization ℝ A) * u - u * ((star b * b : A) : Unitization ℝ A) * u) := by
    rw [hsplit, ← Finset.add_sum_erase t _ hb, add_sub_cancel_left]
    exact Finset.sum_induction _ Pos (fun _ _ ha hc => ha.add hR hc) hpos0 fun y _ => hfpos y
  have hb1 := (hfpos b).norm_le hR hrest
  have hb2 : ‖u * ((star b * b : A) : Unitization ℝ A) * u‖ = ‖b - b * (1 - u).snd‖ * ‖b - b * (1 - u).snd‖ := by
    rw [← Unitization.norm_inr (𝕜 := ℝ) (b - b * (1 - u).snd), hbu, ← CStarRing.norm_star_mul_self,
      star_mul, hsa.star_eq, Unitization.inr_mul, Unitization.inr_star]
    simp only [mul_assoc]
  have hb3 : n * ‖u * ((h : A) : Unitization ℝ A) * u‖ ≤ 2 := by
    have hcoeff : ∀ a : A, (u * (a : Unitization ℝ A) * u).snd =
        a + u.snd * a + (a + u.snd * a) * u.snd := fun a => by
      rw [Unitization.snd_mul, Unitization.fst_mul, Unitization.snd_mul]
      simp [hufst]
    have h1 : n • (u * ((h : A) : Unitization ℝ A) * u) = u - u * u := by
      rw [key1, hK_def]
      apply Unitization.ext
      · simp [Unitization.fst_mul]
      · rw [Unitization.snd_smul, hcoeff h, hcoeff (n • h), mul_smul_comm n u.snd h,
          ← smul_add, smul_mul_assoc, ← smul_add]
    let z : Unitization ℝ A := u * ((h : A) : Unitization ℝ A) * u
    have hz0 : z.fst = 0 := by simp [z, Unitization.fst_mul]
    have hz' : ((z.snd : A) : Unitization ℝ A) = z :=
      Unitization.ext (by simpa using hz0.symm) rfl
    have h2 : n * ‖z‖ = ‖u - u * u‖ := by
      calc n * ‖z‖ = ‖n • z‖ := by
            rw [← hz', ← Unitization.inr_smul, Unitization.norm_inr, Unitization.norm_inr,
              norm_smul, Real.norm_of_nonneg hn.le]
        _ = ‖u - u * u‖ := congrArg norm h1
    change n * ‖u * ((h : A) : Unitization ℝ A) * u‖ = ‖u - u * u‖ at h2
    rw [h2]
    calc ‖u - u * u‖ ≤ ‖u‖ + ‖u * u‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := by
        rw [hnorm_sq u hsa]
        gcongr
        nlinarith [norm_nonneg u]
      _ = 2 := by norm_num
  have hb4 : ‖u * ((h : A) : Unitization ℝ A) * u‖ ≤ δ ^ 2 := by
    have h1 : ‖u * ((h : A) : Unitization ℝ A) * u‖ ≤ 2 / n := (le_div_iff₀ hn).mpr (by linarith)
    have h2 : 2 / n = δ ^ 2 := by
      rw [hn_def]
      field_simp
    linarith
  have hb5 := hb2 ▸ hb1.trans hb4
  nlinarith [norm_nonneg (b - b * (1 - u).snd)]

theorem ContractiveApproxUnit.of_isCStar_real (hA : Statement.IsCStar ℝ A) : ContractiveApproxUnit A :=
  ContractiveApproxUnit.of_finset fun t _ hδ => real_approx_finset hA t hδ

end RealApprox

theorem ContractiveApproxUnit.of_isCStar {𝕜 : Type} [RCLike 𝕜] {B : Type*} [NonUnitalNormedRing B]
    [StarRing B] [CStarRing B] [NormedSpace 𝕜 B] [StarModule 𝕜 B] [IsScalarTower 𝕜 B B]
    [SMulCommClass 𝕜 B B] [CompleteSpace B] [NormedSpace ℝ B] [IsScalarTower ℝ 𝕜 B]
    [IsScalarTower ℝ B B] [SMulCommClass ℝ B B] (h : Statement.IsCStar 𝕜 B) :
    ContractiveApproxUnit B :=
  haveI : StarModule ℝ B := KK.RealCStar.starModule_real (𝕜 := 𝕜)
  ContractiveApproxUnit.of_isCStar_real (KK.RealCStar.isCStar_real (𝕜 := 𝕜) h)

section HilbertLemmas

variable {𝕜 : Type} [RCLike 𝕜] {B : Type*} [NonUnitalNormedRing B] [StarRing B] [CStarRing B] [NormedSpace 𝕜 B]

theorem hilbert_inner_sub_left (M : HilbertModule 𝕜 B) (x y z : M.V) :
    M.inner (x - y) z = M.inner x z - M.inner y z := by
  rw [← M.inner_star, M.inner_sub_right, star_sub, M.inner_star, M.inner_star]

theorem hilbert_inner_sub_right_self (M : HilbertModule 𝕜 B) (x : M.V) (c : B) :
    M.inner (x - M.right c x) (x - M.right c x) =
      (M.inner x x - M.inner x x * c) - star c * (M.inner x x - M.inner x x * c) := by
  rw [hilbert_inner_sub_left, M.inner_sub_right, M.inner_sub_right, M.inner_right,
    M.inner_right_left, M.inner_right_left, M.inner_right]
  noncomm_ring

theorem hilbert_norm_sub_right_sq_le (M : HilbertModule 𝕜 B) (x : M.V) (c : B) :
    ‖x - M.right c x‖ ^ 2 ≤ (1 + ‖c‖) * ‖M.inner x x - M.inner x x * c‖ := by
  rw [← M.inner_norm, hilbert_inner_sub_right_self]
  calc _ ≤ ‖M.inner x x - M.inner x x * c‖ + ‖star c * (M.inner x x - M.inner x x * c)‖ :=
        norm_sub_le _ _
    _ ≤ ‖M.inner x x - M.inner x x * c‖ + ‖c‖ * ‖M.inner x x - M.inner x x * c‖ := by
        gcongr
        exact (norm_mul_le _ _).trans_eq (by rw [norm_star])
    _ = _ := by ring

theorem hilbert_dense_right [ContractiveApproxUnit B] (M : HilbertModule 𝕜 B) :
    Dense (Submodule.span 𝕜 {z | ∃ b ∈ (Set.univ : Set B), ∃ y, M.right b y = z} : Set M.V) := by
  intro x
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨e, he1, he2⟩ := ContractiveApproxUnit.exists_uniform (isCompact_singleton (x := M.inner x x))
    (show 0 < ε ^ 2 / 4 by positivity)
  refine ⟨M.right e x, Submodule.subset_span ⟨e, Set.mem_univ _, x, rfl⟩, ?_⟩
  rw [dist_eq_norm]
  have h := hilbert_norm_sub_right_sq_le M x e
  have h2 := he2 _ rfl
  have h3 : ‖x - M.right e x‖ ^ 2 < ε ^ 2 := by
    calc _ ≤ (1 + ‖e‖) * ‖M.inner x x - M.inner x x * e‖ := h
      _ ≤ 2 * (ε ^ 2 / 4) := by
        gcongr
        · linarith
      _ < ε ^ 2 := by nlinarith
  exact lt_of_pow_lt_pow_left₀ 2 hε.le h3

end HilbertLemmas

section Fiber

variable {𝕜 : Type} [RCLike 𝕜] {B : Type*} [NonUnitalNormedRing B] [StarRing B] [CStarRing B] [NormedSpace 𝕜 B]
  [SMulCommClass 𝕜 B B] [ContractiveApproxUnit B]

theorem hilbert_fiber_approx (P : HilbertModule 𝕜 C(I, B)) (t : I) (x : P.V) {η : ℝ} (hη : 0 < η) :
    ∃ k ∈ Submodule.span 𝕜 {z | ∃ b ∈ {b : C(I, B) | b t = 0}, ∃ y, P.right b y = z},
      ‖x - k‖ ^ 2 ≤ 2 * ‖P.inner x x t‖ + 4 * η := by
  set a := P.inner x x with ha
  obtain ⟨r, hr, hU⟩ := Metric.continuous_iff.mp a.continuous t η hη
  obtain ⟨e, he1, he2⟩ := ContractiveApproxUnit.exists_uniform (isCompact_range a.continuous) hη
  let φ : I → ℝ := fun s => min 1 (dist s t / r)
  have hφc : Continuous φ := continuous_const.min ((continuous_id.dist continuous_const).div_const r)
  have hφ0 (s : I) : 0 ≤ φ s := le_min zero_le_one (div_nonneg dist_nonneg hr.le)
  have hφ1 (s : I) : φ s ≤ 1 := min_le_left _ _
  let c : C(I, B) := ⟨fun s => ((φ s : ℝ) : 𝕜) • e, (RCLike.continuous_ofReal.comp hφc).smul continuous_const⟩
  have hct : c t = 0 := by
    change ((φ t : ℝ) : 𝕜) • e = 0
    simp [φ]
  refine ⟨P.right c x, Submodule.subset_span ⟨c, hct, x, rfl⟩, ?_⟩
  rw [← P.inner_norm, hilbert_inner_sub_right_self]
  have hat : 0 ≤ ‖a t‖ := norm_nonneg _
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro s
  have hcs : ‖c s‖ ≤ 1 := by
    change ‖((φ s : ℝ) : 𝕜) • e‖ ≤ 1
    rw [norm_smul, RCLike.norm_of_nonneg (hφ0 s)]
    exact (mul_le_mul (hφ1 s) he1 (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have hdec : a s - a s * c s = (((1 - φ s : ℝ) : 𝕜)) • a s + ((φ s : ℝ) : 𝕜) • (a s - a s * e) := by
    change a s - a s * (((φ s : ℝ) : 𝕜) • e) = _
    rw [mul_smul_comm, smul_sub, RCLike.ofReal_sub, RCLike.ofReal_one, sub_smul, one_smul]
    abel
  have hfar : (1 - φ s) * ‖a s‖ ≤ ‖a t‖ + η := by
    by_cases hs : dist s t < r
    · have h1 : ‖a s‖ ≤ ‖a t‖ + η := by
        have := hU s hs
        rw [dist_eq_norm] at this
        have := norm_le_insert' (a s) (a t)
        linarith [norm_sub_rev (a s) (a t)]
      nlinarith [hφ0 s, norm_nonneg (a s)]
    · have : φ s = 1 := by
        apply min_eq_left
        rw [le_div_iff₀ hr, one_mul]
        exact not_lt.mp hs
      rw [this, sub_self, zero_mul]
      linarith
  have hd : ‖a s - a s * c s‖ ≤ ‖a t‖ + 2 * η := by
    rw [hdec]
    have h1 := norm_add_le ((((1 - φ s : ℝ) : 𝕜)) • a s) (((φ s : ℝ) : 𝕜) • (a s - a s * e))
    rw [norm_smul, norm_smul, RCLike.norm_of_nonneg (sub_nonneg.mpr (hφ1 s)),
      RCLike.norm_of_nonneg (hφ0 s)] at h1
    have h2 : φ s * ‖a s - a s * e‖ ≤ η :=
      (mul_le_of_le_one_left (norm_nonneg _) (hφ1 s)).trans (he2 _ ⟨s, rfl⟩)
    linarith
  change ‖(a s - a s * c s) - star (c s) * (a s - a s * c s)‖ ≤ 2 * ‖a t‖ + 4 * η
  calc _ ≤ ‖a s - a s * c s‖ + ‖star (c s) * (a s - a s * c s)‖ := norm_sub_le _ _
    _ ≤ ‖a s - a s * c s‖ + 1 * ‖a s - a s * c s‖ := by
        gcongr
        exact (norm_mul_le _ _).trans (by rw [norm_star]; gcongr)
    _ ≤ 2 * ‖a t‖ + 4 * η := by linarith

end Fiber

section Pair

variable {𝕜 : Type} [RCLike 𝕜] {B : Type*} [NonUnitalNormedRing B] [StarRing B] [CStarRing B] [NormedSpace 𝕜 B]
  [StarModule 𝕜 B]

def hilbertLeft (M : HilbertModule.{_, _, w} 𝕜 B) : B →L[𝕜] (Conj M.V →L[𝕜] Conj M.V) :=
  LinearMap.mkContinuous
    { toFun := fun b => Conj.map (M.right (star b))
      map_add' := fun b c => by rw [star_add, map_add, Conj.map_add_eq]
      map_smul' := fun r b => by
        rw [star_smul, map_smul, Conj.map_smul_eq, RingHom.id_apply]
        simp }
    1 (fun b => by
      change ‖Conj.map (M.right (star b))‖ ≤ 1 * ‖b‖
      rw [one_mul, Conj.norm_map_eq]
      exact (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => M.right_bound _ x).trans_eq
        (norm_star b))

@[simp] theorem hilbertLeft_apply (M : HilbertModule.{_, _, w} 𝕜 B) (b : B) (ξ : Conj M.V) :
    hilbertLeft M b ξ = Conj.toConj (M.right (star b) (Conj.ofConj ξ)) := rfl

def hilbertPairing (M : HilbertModule.{_, _, w} 𝕜 B) : Conj M.V →L[𝕜] M.V →L[𝕜] B :=
  LinearMap.mkContinuous
    { toFun := fun ξ => M.innerCLM (Conj.ofConj ξ)
      map_add' := fun ξ ζ => ContinuousLinearMap.ext fun y => M.inner_add_left _ _ y
      map_smul' := fun r ξ => ContinuousLinearMap.ext fun y => by
        change M.inner ((starRingEnd 𝕜) r • Conj.ofConj ξ) y = r • M.inner (Conj.ofConj ξ) y
        rw [M.inner_smul_left]
        simp }
    1 (fun ξ => by
      rw [one_mul]
      exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y => M.inner_bound (Conj.ofConj ξ) y)

def hilbertPair (M : HilbertModule.{_, _, w} 𝕜 B) : BanachPair.{0, _, w, w} 𝕜 B where
  Left := Conj M.V
  Right := M.V
  left := hilbertLeft M
  right := M.right
  pairing := hilbertPairing M
  left_mul a b ξ := by
    change Conj.toConj (M.right (star (a * b)) (Conj.ofConj ξ)) =
      Conj.toConj (M.right (star a) (M.right (star b) (Conj.ofConj ξ)))
    rw [star_mul, M.right_mul]
  right_mul := M.right_mul
  pairing_left a ξ y := by
    change M.inner (M.right (star a) (Conj.ofConj ξ)) y = a * M.inner (Conj.ofConj ξ) y
    rw [M.inner_right_left, star_star]
  pairing_right a ξ y := M.inner_right _ _ _
  pairing_bound ξ y := M.inner_bound _ _

theorem toConj_mem_leftSpan (M : HilbertModule.{_, _, w} 𝕜 B) {S : Set B} (hS : ∀ b ∈ S, star b ∈ S)
    {k : M.V} (hk : k ∈ Submodule.span 𝕜 {z | ∃ b ∈ S, ∃ y, M.right b y = z}) :
    Conj.toConj k ∈ leftSpan (hilbertPair M) S := by
  induction hk using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨b, hb, y, rfl⟩ := hz
    refine Submodule.subset_span ⟨star b, hS b hb, Conj.toConj y, ?_⟩
    change Conj.toConj (M.right (star (star b)) y) = _
    rw [star_star]
  | zero => exact Submodule.zero_mem _
  | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
  | smul r x _ hx =>
    rw [Conj.toConj_smul]
    exact Submodule.smul_mem _ _ hx

def hilbertOperator (M : HilbertModule.{_, _, w} 𝕜 B) : M.adjointable →L[𝕜] (hilbertPair M).Operator :=
  LinearMap.mkContinuous
    { toFun := fun T => (Conj.map (V := M.V) (W := M.V) (star T).val, T.val)
      map_add' := fun T S => by
        rw [star_add]
        rfl
      map_smul' := fun r T => by
        rw [star_smul]
        refine Prod.ext ?_ rfl
        change Conj.map (star r • (star T).val) = r • Conj.map (star T).val
        rw [Conj.map_smul_eq]
        simp }
    1 (fun T => by
      rw [one_mul]
      change max ‖Conj.map (star T).val‖ ‖T.val‖ ≤ ‖T‖
      rw [Conj.norm_map_eq]
      exact max_le (le_of_eq (norm_star T)) le_rfl)

@[simp] theorem hilbertOperator_apply (M : HilbertModule.{_, _, w} 𝕜 B) (T : M.adjointable) :
    hilbertOperator M T = (Conj.map (V := M.V) (W := M.V) (star T).val, T.val) := rfl

theorem compose_hilbertOperator (M : HilbertModule.{_, _, w} 𝕜 B) (T S : M.adjointable) :
    composeOperator (hilbertOperator M T) (hilbertOperator M S) = hilbertOperator M (T * S) := by
  refine Prod.ext ?_ rfl
  change Conj.map (star S).val * Conj.map (star T).val = Conj.map (star (T * S)).val
  rw [star_mul, ← Conj.map_mul_eq]
  rfl

theorem hilbertOperator_one (M : HilbertModule.{_, _, w} 𝕜 B) :
    hilbertOperator M 1 = operatorId (hilbertPair M) := by
  refine Prod.ext ?_ rfl
  change Conj.map (star (1 : M.adjointable)).val = ContinuousLinearMap.id 𝕜 _
  rw [star_one]
  rfl

theorem hilbertOperator_sub (M : HilbertModule.{_, _, w} 𝕜 B) (T S : M.adjointable) :
    hilbertOperator M (T - S) = hilbertOperator M T - hilbertOperator M S := by
  refine Prod.ext ?_ rfl
  change Conj.map (V := M.V) (W := M.V) (star (T - S)).val =
    Conj.map (V := M.V) (W := M.V) (star T).val - Conj.map (V := M.V) (W := M.V) (star S).val
  rw [star_sub]
  rfl

theorem hilbertOperator_neg (M : HilbertModule.{_, _, w} 𝕜 B) (T : M.adjointable) :
    hilbertOperator M (-T) = -hilbertOperator M T := by
  refine Prod.ext ?_ rfl
  change Conj.map (V := M.V) (W := M.V) (star (-T)).val = -Conj.map (V := M.V) (W := M.V) (star T).val
  rw [star_neg]
  rfl

theorem isModuleOperator_hilbertOperator (M : HilbertModule.{_, _, w} 𝕜 B) (T : M.adjointable) :
    (hilbertPair M).IsModuleOperator (hilbertOperator M T) where
  left_linear b ξ := by
    change Conj.toConj ((star T).val (M.right (star b) (Conj.ofConj ξ))) =
      Conj.toConj (M.right (star b) ((star T).val (Conj.ofConj ξ)))
    rw [(M.isAdjoint_star T).symm.rightLinear]
  right_linear b y := (M.isAdjoint_star T).rightLinear y b
  pairing ξ y := (M.isAdjoint_star T).symm (Conj.ofConj ξ) y

theorem hilbertOperator_rankOne (M : HilbertModule.{_, _, w} 𝕜 B) (x y : M.V) :
    hilbertOperator M (M.adjointableRankOne x y) = (hilbertPair M).rankOne x (Conj.toConj y) := by
  have hs : star (M.adjointableRankOne x y) = M.adjointableRankOne y x :=
    Subtype.ext ((M.isAdjoint_star _).unique (M.isAdjoint_rankOne x y))
  refine Prod.ext ?_ rfl
  apply ContinuousLinearMap.ext
  intro ξ
  change Conj.toConj ((star (M.adjointableRankOne x y)).val (Conj.ofConj ξ)) =
    Conj.toConj (M.right (star (M.inner (Conj.ofConj ξ) x)) y)
  rw [hs, M.inner_star]
  rfl

theorem hilbertOperator_mem_compact (M : HilbertModule.{_, _, w} 𝕜 B) {T : M.adjointable}
    (hT : T.val ∈ M.compactOperators) : hilbertOperator M T ∈ (hilbertPair M).compactOperators := by
  have hspan : Submodule.span 𝕜 (Set.range fun p : M.V × M.V => M.adjointableRankOne p.1 p.2) ≤
      (hilbertPair M).compactOperators.comap (hilbertOperator M).toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨x, y⟩, rfl⟩
    change hilbertOperator M (M.adjointableRankOne x y) ∈ (hilbertPair M).compactOperators
    rw [hilbertOperator_rankOne]
    exact (hilbertPair M).rankOne_mem_compact _ _
  have hclosed : IsClosed ((hilbertOperator M) ⁻¹' ((hilbertPair M).compactOperators : Set _)) :=
    (hilbertPair M).isClosed_compactOperators.preimage (hilbertOperator M).continuous
  exact closure_minimal hspan hclosed ((M.mem_closure_adjointableRankOne T).mpr hT)

theorem hilbertPair_dense_left [ContractiveApproxUnit B] (M : HilbertModule.{_, _, w} 𝕜 B) :
    Dense ((leftSpan (hilbertPair M) Set.univ : Submodule 𝕜 (hilbertPair M).Left) :
      Set (hilbertPair M).Left) := by
  intro ξ
  exact map_mem_closure Conj.continuous_toConj (hilbert_dense_right M (Conj.ofConj ξ))
    fun k hk => toConj_mem_leftSpan M (fun _ _ => Set.mem_univ _) hk

end Pair

section Covariance

variable {𝕜 : Type} [RCLike 𝕜] {G A B : Type*} [Group G] [TopologicalSpace G]
  [NonUnitalNormedRing A] [StarRing A] [CStarRing A] [NormedSpace 𝕜 A] [StarModule 𝕜 A]
  [NonUnitalNormedRing B] [StarRing B] [CStarRing B] [NormedSpace 𝕜 B] [StarModule 𝕜 B]
  {α : IsometricAction 𝕜 G A} {β : IsometricAction 𝕜 G B}

def actHom (E : EquivariantHilbertModule.{w} β) : G →* (E.hilbert.V ≃L[𝕜] E.hilbert.V) where
  toFun g := (E.act g).toContinuousLinearEquiv
  map_one' := ContinuousLinearEquiv.ext (funext E.act_one)
  map_mul' g h := ContinuousLinearEquiv.ext (funext (E.act_mul g h))

def conjActHom (E : EquivariantHilbertModule.{w} β) :
    G →* (Conj E.hilbert.V ≃L[𝕜] Conj E.hilbert.V) where
  toFun g := Conj.mapEquiv (actHom E g)
  map_one' := ContinuousLinearEquiv.ext (funext fun ξ => congrArg Conj.toConj (E.act_one (Conj.ofConj ξ)))
  map_mul' g h := ContinuousLinearEquiv.ext
    (funext fun ξ => congrArg Conj.toConj (E.act_mul g h (Conj.ofConj ξ)))

def hilbertWeighted (E : EquivariantHilbertModule.{w} β) (hc : ∀ v, Continuous fun g => E.act g v)
    (L : ContinuousLength G) : WeightedAction (𝕜 := 𝕜) L E.hilbert.V where
  action := actHom E
  continuous_orbit := hc
  growth g v := by
    change ‖E.act g v‖ ≤ L.weight g * ‖v‖
    rw [LinearIsometryEquiv.norm_map]
    exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp_iff.mpr (L.nonneg g))

def conjWeighted (E : EquivariantHilbertModule.{w} β) (hc : ∀ v, Continuous fun g => E.act g v)
    (L : ContinuousLength G) : WeightedAction (𝕜 := 𝕜) L (Conj E.hilbert.V) where
  action := conjActHom E
  continuous_orbit v := Conj.continuous_toConj.comp (hc (Conj.ofConj v))
  growth g v := (hilbertWeighted E hc L).growth g (Conj.ofConj v)

def repAdj (c : KasparovCycle.{w} α β) (a : A) : c.E.hilbert.adjointable :=
  ⟨c.representation a, c.representation (star a), c.representation_star a⟩

omit [TopologicalSpace G] [CStarRing A] [StarModule 𝕜 A] in
theorem star_repAdj (c : KasparovCycle.{w} α β) (a : A) : star (repAdj c a) = repAdj c (star a) :=
  Subtype.ext ((c.E.hilbert.isAdjoint_star _).unique (c.representation_star a))

omit [TopologicalSpace G] in
theorem star_translate (E : EquivariantHilbertModule.{w} β) (g : G) (T : E.hilbert.adjointable) :
    star (E.translate g T) = E.translate g (star T) :=
  Subtype.ext ((E.hilbert.isAdjoint_star _).unique (E.translate_isAdjoint g (E.hilbert.isAdjoint_star T)))

omit [TopologicalSpace G] [CStarRing A] [StarModule 𝕜 A] in
theorem representation_star_translate (c : KasparovCycle.{w} α β) (g : G) (a : A) :
    c.representation (star (α g a)) = c.E.translateMap g (c.representation (star a)) :=
  (c.representation_star (α g a)).unique (by
    rw [← c.representation_equivariant]
    exact c.E.translate_isAdjoint g (c.representation_star a))

omit [TopologicalSpace G] [StarModule 𝕜 B] in
theorem act_inv_act (E : EquivariantHilbertModule.{w} β) (g : G) (v : E.hilbert.V) :
    E.act g⁻¹ (E.act g v) = v := by
  rw [← E.act_mul, inv_mul_cancel, E.act_one]

def hilbertSourceLeft (c : KasparovCycle.{w} α β) : A →L[𝕜] (Conj c.E.hilbert.V →L[𝕜] Conj c.E.hilbert.V) :=
  LinearMap.mkContinuous
    { toFun := fun a => Conj.map (c.representation (star a))
      map_add' := fun a b => by rw [star_add, map_add, Conj.map_add_eq]
      map_smul' := fun r a => by
        rw [star_smul, map_smul, Conj.map_smul_eq, RingHom.id_apply]
        simp }
    1 (fun a => by
      change ‖Conj.map (c.representation (star a))‖ ≤ 1 * ‖a‖
      rw [one_mul, Conj.norm_map_eq]
      exact (c.representation_bound (star a)).trans_eq (norm_star a))

omit [TopologicalSpace G] in
theorem hilbertSource_pair (c : KasparovCycle.{w} α β) (a : A) :
    ((hilbertSourceLeft c a, c.representation a) : (hilbertPair c.E.hilbert).Operator) =
      hilbertOperator c.E.hilbert (repAdj c a) := by
  refine Prod.ext ?_ rfl
  change Conj.map (c.representation (star a)) = Conj.map (star (repAdj c a)).val
  exact congrArg (fun T : c.E.hilbert.adjointable => Conj.map T.val) (star_repAdj c a).symm

omit [TopologicalSpace G] in
theorem hilbertSource_module (c : KasparovCycle.{w} α β) (a : A) :
    (hilbertPair c.E.hilbert).IsModuleOperator (hilbertSourceLeft c a, c.representation a) := by
  rw [hilbertSource_pair]
  exact isModuleOperator_hilbertOperator _ _

omit [TopologicalSpace G] in
theorem hilbertSourceLeft_covariance (c : KasparovCycle.{w} α β) (g : G) (a : A) (ξ : Conj c.E.hilbert.V) :
    conjActHom c.E g (hilbertSourceLeft c a ξ) = hilbertSourceLeft c (α g a) (conjActHom c.E g ξ) := by
  change Conj.toConj (c.E.act g (c.representation (star a) (Conj.ofConj ξ))) =
    Conj.toConj (c.representation (star (α g a)) (c.E.act g (Conj.ofConj ξ)))
  rw [representation_star_translate, c.E.translateMap_apply]
  exact congrArg (fun v => Conj.toConj (c.E.act g (c.representation (star a) v)))
    (act_inv_act c.E g (Conj.ofConj ξ)).symm

omit [TopologicalSpace G] [CStarRing A] [StarModule 𝕜 A] in
theorem hilbertRepresentation_covariance (c : KasparovCycle.{w} α β) (g : G) (a : A) (v : c.E.hilbert.V) :
    c.E.act g (c.representation a v) = c.representation (α g a) (c.E.act g v) := by
  rw [← c.representation_equivariant g a, c.E.translateMap_apply]
  exact congrArg (fun u => c.E.act g (c.representation a u)) (act_inv_act c.E g v).symm

def hilbertRightRep (c : ContinuousKasparovCycle.{_, _, _, _, w} α β) (L : ContinuousLength G) :
    WeightedCovariantRepresentation α L c.E.hilbert.V where
  action := hilbertWeighted c.E c.continuous_module.continuous_orbit L
  representation := c.representation
  representation_bound := c.representation_bound
  covariant g a v := hilbertRepresentation_covariance c.toKasparovCycle g a v

variable [β.PreservesStar]

def hilbertPairAction (c : ContinuousKasparovCycle.{_, _, _, _, w} α β) (L : ContinuousLength G) :
    WeightedBanachPairAction L (hilbertPair c.E.hilbert) β.toMonoidHom where
  leftAction := conjWeighted c.E c.continuous_module.continuous_orbit L
  rightAction := hilbertWeighted c.E c.continuous_module.continuous_orbit L
  left_compatible g b ξ := by
    change Conj.toConj (c.E.act g (c.E.hilbert.right (star b) (Conj.ofConj ξ))) =
      Conj.toConj (c.E.hilbert.right (star (β g b)) (c.E.act g (Conj.ofConj ξ)))
    rw [c.E.act_right, IsometricAction.PreservesStar.map_star]
  right_compatible g b v := c.E.act_right g v b
  pairing_compatible g ξ v := c.E.act_inner g (Conj.ofConj ξ) v

def hilbertCovariance (c : ContinuousKasparovCycle.{_, _, _, _, w} α β) (L : ContinuousLength G) :
    WeightedPairedCovariance α β L (hilbertPair c.E.hilbert) where
  group := hilbertPairAction c L
  right := hilbertRightRep c L
  right_group := rfl
  left := hilbertSourceLeft c.toKasparovCycle
  left_bound a := by
    change ‖Conj.map (c.representation (star a))‖ ≤ ‖a‖
    rw [Conj.norm_map_eq]
    exact (c.representation_bound (star a)).trans_eq (norm_star a)
  left_mul a b ξ := by
    change Conj.toConj (c.representation (star (a * b)) (Conj.ofConj ξ)) =
      Conj.toConj (c.representation (star b) (c.representation (star a) (Conj.ofConj ξ)))
    rw [star_mul, map_mul]
    rfl
  left_covariance g a ξ := hilbertSourceLeft_covariance c.toKasparovCycle g a ξ
  module_operator a := hilbertSource_module c.toKasparovCycle a

theorem hilbertCovariance_source (c : ContinuousKasparovCycle.{_, _, _, _, w} α β) (L : ContinuousLength G)
    (a : A) : (hilbertCovariance c L).sourceOperator a = hilbertOperator c.E.hilbert (repAdj c.toKasparovCycle a) :=
  hilbertSource_pair c.toKasparovCycle a

theorem hilbertCovariance_translate (c : ContinuousKasparovCycle.{_, _, _, _, w} α β) (L : ContinuousLength G)
    (g : G) (T : c.E.hilbert.adjointable) :
    (hilbertCovariance c L).group.translate g (hilbertOperator c.E.hilbert T) =
      hilbertOperator c.E.hilbert (c.E.translate g T) := by
  refine Prod.ext ?_ rfl
  apply ContinuousLinearMap.ext
  intro ξ
  change Conj.toConj (c.E.act g ((star T).val (c.E.act g⁻¹ (Conj.ofConj ξ)))) =
    Conj.toConj ((star (c.E.translate g T)).val (Conj.ofConj ξ))
  rw [star_translate]
  rfl

end Covariance

section Iota

variable {𝕜 : Type} [RCLike 𝕜] {G A B : Type*} [Group G] [TopologicalSpace G]
  [NonUnitalNormedRing A] [StarRing A] [CStarRing A] [NormedSpace 𝕜 A] [StarModule 𝕜 A]
  [NonUnitalNormedRing B] [StarRing B] [CStarRing B] [NormedSpace 𝕜 B] [StarModule 𝕜 B]
  {α : IsometricAction 𝕜 G A} {β : IsometricAction 𝕜 G B} [β.PreservesStar]

variable [ContractiveApproxUnit B] (L : ContinuousLength G) (c : ContinuousKasparovCycle.{_, _, _, _, w} α β)

omit [ContractiveApproxUnit B] in
theorem iota_grading_source (a : A) :
    composeOperator (hilbertOperator c.E.hilbert c.grading) ((hilbertCovariance c L).sourceOperator a) =
      composeOperator ((hilbertCovariance c L).sourceOperator a) (hilbertOperator c.E.hilbert c.grading) := by
  rw [hilbertCovariance_source, compose_hilbertOperator c.E.hilbert, compose_hilbertOperator]
  exact congrArg (hilbertOperator c.E.hilbert) (Subtype.ext (c.representation_even a))

omit [CStarRing A] [StarModule 𝕜 A] [β.PreservesStar] [ContractiveApproxUnit B] in
theorem iota_op_odd :
    composeOperator (hilbertOperator c.E.hilbert c.grading) (hilbertOperator c.E.hilbert c.operator) =
      -composeOperator (hilbertOperator c.E.hilbert c.operator) (hilbertOperator c.E.hilbert c.grading) := by
  rw [compose_hilbertOperator c.E.hilbert, compose_hilbertOperator c.E.hilbert, c.operator_odd, hilbertOperator_neg c.E.hilbert]

omit [ContractiveApproxUnit B] in
theorem iota_defects : (hilbertCovariance c L).HasCompactDefects (hilbertOperator c.E.hilbert c.operator) where
  commutator a := by
    rw [hilbertCovariance_source, compose_hilbertOperator c.E.hilbert, compose_hilbertOperator c.E.hilbert, ← hilbertOperator_sub]
    exact hilbertOperator_mem_compact c.E.hilbert (c.compact_commutator a)
  localizedConjugate g a := by
    rw [hilbertCovariance_source, hilbertCovariance_translate, ← hilbertOperator_sub c.E.hilbert,
      compose_hilbertOperator]
    exact hilbertOperator_mem_compact c.E.hilbert (c.compact_equivariance g a)
  continuous_localizedConjugate a := by
    have h : Continuous fun g => (c.E.translate g c.operator - c.operator) * repAdj c.toKasparovCycle a :=
      continuous_induced_rng.mpr (c.continuous_equivariance_defect a)
    refine ((hilbertOperator c.E.hilbert).continuous.comp h).congr fun g => ?_
    rw [hilbertCovariance_source, hilbertCovariance_translate, ← hilbertOperator_sub c.E.hilbert,
      compose_hilbertOperator]
    rfl

omit [ContractiveApproxUnit B] in
theorem iota_square (a : A) :
    composeOperator (composeOperator (hilbertOperator c.E.hilbert c.operator) (hilbertOperator c.E.hilbert c.operator) -
      operatorId (hilbertPair c.E.hilbert)) ((hilbertCovariance c L).sourceOperator a) ∈
        (hilbertPair c.E.hilbert).compactOperators := by
  rw [hilbertCovariance_source, compose_hilbertOperator c.E.hilbert, ← hilbertOperator_one c.E.hilbert, ← hilbertOperator_sub c.E.hilbert,
    compose_hilbertOperator]
  exact hilbertOperator_mem_compact c.E.hilbert (c.compact_square a)

def iota : BanachCycle.{w} α β L where
  E := hilbertPair c.E.hilbert
  cov := hilbertCovariance c L
  dense_left := hilbertPair_dense_left c.E.hilbert
  dense_right := hilbert_dense_right c.E.hilbert
  grading := hilbertOperator c.E.hilbert c.grading
  grading_module := isModuleOperator_hilbertOperator c.E.hilbert _
  grading_sq := by rw [compose_hilbertOperator c.E.hilbert, c.grading_square, hilbertOperator_one]
  grading_source := iota_grading_source L c
  grading_translate g := by rw [hilbertCovariance_translate, c.grading_equivariant]
  op := hilbertOperator c.E.hilbert c.operator
  op_module := isModuleOperator_hilbertOperator c.E.hilbert _
  op_odd := iota_op_odd c
  defects := iota_defects L c
  square := iota_square L c

end Iota

section Fiber

variable {𝕜 : Type} [RCLike 𝕜] {G A B : Type*} [Group G]
  [NonUnitalNormedRing A] [StarRing A] [CStarRing A] [NormedSpace 𝕜 A]
  [NonUnitalNormedRing B] [StarRing B] [CStarRing B] [NormedSpace 𝕜 B] [StarModule 𝕜 B]
  [SMulCommClass 𝕜 B B] [ContractiveApproxUnit B]
  {α : IsometricAction 𝕜 G A} {β : IsometricAction 𝕜 G B}
  {P : KasparovCycle.{w} α (sectionAction (J := I) β)} {t : I} {c : KasparovCycle.{w} α β}
  (e : KasparovFiberEvaluation P t c)

omit [CStarRing A] [SMulCommClass 𝕜 B B] [ContractiveApproxUnit B] in
include e in
theorem fiber_map_span {k : P.E.hilbert.V}
    (hk : k ∈ Submodule.span 𝕜 {z | ∃ b ∈ {b : C(I, B) | b t = 0}, ∃ y, P.E.hilbert.right b y = z}) :
    e.map k = 0 := by
  induction hk using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨b, hb, y, rfl⟩ := hz
    rw [e.right y b, show b t = 0 from hb, map_zero]
    rfl
  | zero => exact map_zero _
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | smul r x _ hx => rw [map_smul, hx, smul_zero]

include e in
omit [CStarRing A] in
theorem fiber_lift (x : P.E.hilbert.V) {η : ℝ} (hη : 0 < η) :
    ∃ x', e.map x' = e.map x ∧ ‖x'‖ ^ 2 ≤ 2 * ‖e.map x‖ ^ 2 + 4 * η := by
  obtain ⟨k, hk, hb⟩ := hilbert_fiber_approx P.E.hilbert t x hη
  exact ⟨x - k, by rw [map_sub, fiber_map_span e hk, sub_zero], by rw [e.norm_sq]; exact hb⟩

include e in
omit [CStarRing A] in
theorem fiber_surjective : Function.Surjective e.map := by
  let T : P.E.hilbert.V →L[𝕜] c.E.hilbert.V := e.map.comp ((4 : 𝕜) • ContinuousLinearMap.id 𝕜 _)
  have hT (x : P.E.hilbert.V) : T x = e.map ((4 : 𝕜) • x) := rfl
  have h : ∀ y, ∃ x, ‖x‖ ≤ ‖y‖ ∧ ‖y - T x‖ ≤ 1 / 2 * ‖y‖ := by
    intro y
    rcases eq_or_ne y 0 with rfl | hy
    · exact ⟨0, by simp, by simp⟩
    have hy' : 0 < ‖y‖ := norm_pos_iff.mpr hy
    obtain ⟨x₀, hx₀⟩ := e.dense.exists_dist_lt y (show 0 < 1 / 2 * ‖y‖ by positivity)
    rw [dist_eq_norm] at hx₀
    obtain ⟨x₁, hx₁, hn⟩ := fiber_lift e x₀ (η := ‖y‖ ^ 2) (by positivity)
    have hm : ‖e.map x₀‖ ≤ 3 / 2 * ‖y‖ := by
      have := norm_le_insert' (e.map x₀) y
      rw [norm_sub_rev] at this
      linarith
    have hx1 : ‖x₁‖ ≤ 4 * ‖y‖ := by
      have h0 : ‖x₁‖ ^ 2 ≤ (4 * ‖y‖) ^ 2 := by nlinarith [norm_nonneg (e.map x₀)]
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp h0
    refine ⟨(1 / 4 : 𝕜) • x₁, ?_, ?_⟩
    · rw [norm_smul, norm_div, norm_one, RCLike.norm_ofNat]
      linarith
    · rw [hT, smul_smul]
      norm_num
      rw [hx₁]
      exact hx₀.le
  intro y
  obtain ⟨x, hx, -⟩ := exists_preimage_of_approx T h y
  exact ⟨(4 : 𝕜) • x, hx⟩

include e in
omit [CStarRing A] in
theorem fiber_ker (x : P.E.hilbert.V) (hx : e.map x = 0) :
    x ∈ (Submodule.span 𝕜 {z | ∃ b ∈ {b : C(I, B) | b t = 0}, ∃ y, P.E.hilbert.right b y = z}).topologicalClosure := by
  have h0 : ‖P.E.hilbert.inner x x t‖ = 0 := by
    rw [← e.norm_sq, hx, norm_zero]
    ring
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨k, hk, hb⟩ := hilbert_fiber_approx P.E.hilbert t x (η := ε ^ 2 / 8) (by positivity)
  refine ⟨k, hk, ?_⟩
  rw [dist_eq_norm]
  rw [h0] at hb
  have : ‖x - k‖ ^ 2 < ε ^ 2 := by nlinarith
  exact lt_of_pow_lt_pow_left₀ 2 hε.le this

omit [CStarRing A] [SMulCommClass 𝕜 B B] [ContractiveApproxUnit B] in
include e in
theorem fiber_map_adjoint {T S : P.E.hilbert.V →L[𝕜] P.E.hilbert.V}
    {T' S' : c.E.hilbert.V →L[𝕜] c.E.hilbert.V} (hT : P.E.hilbert.IsAdjoint T S)
    (hT' : c.E.hilbert.IsAdjoint T' S') (h : ∀ x, e.map (T x) = T' (e.map x)) (x : P.E.hilbert.V) :
    e.map (S x) = S' (e.map x) := by
  apply c.E.hilbert.eq_of_inner_eq
  intro v
  have hfun := e.dense.equalizer (c.E.hilbert.continuous_inner_left (e.map (S x)))
    (c.E.hilbert.continuous_inner_left (S' (e.map x))) (funext fun u => by
      change c.E.hilbert.inner (e.map u) (e.map (S x)) = c.E.hilbert.inner (e.map u) (S' (e.map x))
      rw [e.inner, ← hT, ← hT', ← h, e.inner])
  exact congrFun hfun v

end Fiber

section Homotopy

variable {𝕜 : Type} [RCLike 𝕜] {G A B : Type*} [Group G] [TopologicalSpace G]
  [NonUnitalNormedRing A] [StarRing A] [CStarRing A] [NormedSpace 𝕜 A] [StarModule 𝕜 A]
  [NonUnitalNormedRing B] [StarRing B] [CStarRing B] [NormedSpace 𝕜 B] [StarModule 𝕜 B]
  [SMulCommClass 𝕜 B B] [ContractiveApproxUnit B]
  {α : IsometricAction 𝕜 G A} {β : IsometricAction 𝕜 G B} [β.PreservesStar]

def iotaEvaluation (L : ContinuousLength G) {P : ContinuousKasparovCycle.{_, _, _, _, w} α (sectionAction (J := I) β)}
    {t : I} {c : ContinuousKasparovCycle.{_, _, _, _, w} α β}
    (e : KasparovFiberEvaluation P.toKasparovCycle t c.toKasparovCycle) :
    (iota L P).Evaluation t (iota L c) where
  left := Conj.map (V := P.E.hilbert.V) (W := c.E.hilbert.V) e.map
  right := e.map
  left_surjective ξ := by
    obtain ⟨x, hx⟩ := fiber_surjective e (Conj.ofConj ξ)
    exact ⟨Conj.toConj x, congrArg Conj.toConj hx⟩
  right_surjective := fiber_surjective e
  left_ker ξ hξ := by
    have h := fiber_ker e (Conj.ofConj ξ) (congrArg Conj.ofConj hξ)
    rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe] at h ⊢
    exact map_mem_closure Conj.continuous_toConj h fun k hk =>
      toConj_mem_leftSpan P.E.hilbert (fun b hb => by
        change star (b t) = 0
        rw [show b t = 0 from hb, star_zero]) hk
  right_ker y hy := fiber_ker e y hy
  left_coeff b ξ := by
    change Conj.toConj (e.map (P.E.hilbert.right (star b) (Conj.ofConj ξ))) =
      Conj.toConj (c.E.hilbert.right (star (b t)) (e.map (Conj.ofConj ξ)))
    rw [e.right]
    rfl
  right_coeff b y := e.right y b
  pairing ξ y := e.inner (Conj.ofConj ξ) y
  left_group g ξ := congrArg Conj.toConj (e.action g (Conj.ofConj ξ))
  right_group g y := e.action g y
  left_source a ξ := congrArg Conj.toConj (e.representation (star a) (Conj.ofConj ξ))
  right_source a y := e.representation a y
  left_grading ξ := by
    change Conj.toConj (e.map ((star P.grading).val (Conj.ofConj ξ))) =
      Conj.toConj ((star c.grading).val (e.map (Conj.ofConj ξ)))
    rw [P.grading_star, c.grading_star, e.grading]
  right_grading y := e.grading y
  left_op ξ := congrArg Conj.toConj (fiber_map_adjoint e (P.E.hilbert.isAdjoint_star P.operator)
    (c.E.hilbert.isAdjoint_star c.operator) e.operator (Conj.ofConj ξ))
  right_op y := e.operator y

def iotaHomotopy (L : ContinuousLength G) {c d : ContinuousKasparovCycle.{_, _, _, _, w} α β}
    (h : ContinuousKasparovHomotopy c d) : BanachHomotopy (iota L c) (iota L d) where
  path := iota L h.pathCycle
  start := iotaEvaluation L h.start
  finish := iotaEvaluation L h.finish

def iotaKK (L : ContinuousLength G) :
    ContinuousKasparovHomotopyClasses.{_, _, _, _, w} α β → BanachKK.{w} α β L :=
  Quotient.lift (fun c : ContinuousKasparovCycle.{_, _, _, _, w} α β => (iota L c).toKK) fun c d h => by
    change Relation.EqvGen _ c d at h
    induction h with
    | rel x y hxy => exact BanachCycle.toKK_eq_of_homotopy (iotaHomotopy L hxy.some)
    | refl => rfl
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ h₁ h₂ => exact h₁.trans h₂

@[simp] theorem iotaKK_mk (L : ContinuousLength G) (c : ContinuousKasparovCycle.{_, _, _, _, w} α β) :
    iotaKK L (Quotient.mk (continuousKasparovHomotopySetoid α β) c) = (iota L c).toKK :=
  rfl

end Homotopy

section Pullback

variable {𝕜 : Type} [RCLike 𝕜] {G H A B : Type*} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
  [NonUnitalNormedRing A] [StarRing A] [CStarRing A] [NormedSpace 𝕜 A] [StarModule 𝕜 A]
  [NonUnitalNormedRing B] [StarRing B] [CStarRing B] [NormedSpace 𝕜 B] [StarModule 𝕜 B]
  [SMulCommClass 𝕜 B B] [ContractiveApproxUnit B]
  {α : IsometricAction 𝕜 G A} {β : IsometricAction 𝕜 G B} [β.PreservesStar]

instance pullbackGroup_preservesStar (q : H →* G) : (β.pullbackGroup q).PreservesStar :=
  ⟨fun g b => IsometricAction.PreservesStar.map_star (α := β) (q g) b⟩

def iota_pullbackAs (L : ContinuousLength G) (c : ContinuousKasparovCycle.{_, _, _, _, w} α β)
    (q : H →* G) (hq : Continuous q) (β' : IsometricAction 𝕜 H B) [β'.PreservesStar]
    (hβ : ∀ g b, β' g b = β (q g) b) :
    (iota (L.pullback q hq) (c.pullbackGroupAs q hq β' hβ)).Iso
      ((iota L c).pullbackAs q hq (fun _ _ => rfl) hβ) where
  left := ContinuousLinearEquiv.refl 𝕜 _
  right := ContinuousLinearEquiv.refl 𝕜 _
  left_coeff _ _ := rfl
  right_coeff _ _ := rfl
  pairing _ _ := rfl
  left_group _ _ := rfl
  right_group _ _ := rfl
  left_source _ _ := rfl
  right_source _ _ := rfl
  left_grading _ := rfl
  right_grading _ := rfl
  left_op _ := rfl
  right_op _ := rfl

def iota_pullback (L : ContinuousLength G) (c : ContinuousKasparovCycle.{_, _, _, _, w} α β)
    (q : H →* G) (hq : Continuous q) :
    (iota (L.pullback q hq) (c.pullbackGroup q hq)).Iso ((iota L c).pullback q hq) :=
  iota_pullbackAs L c q hq _ fun _ _ => rfl

omit [SMulCommClass 𝕜 B B] in
theorem iota_pullbackAs_toKK (L : ContinuousLength G) (c : ContinuousKasparovCycle.{_, _, _, _, w} α β)
    (q : H →* G) (hq : Continuous q) (β' : IsometricAction 𝕜 H B) [β'.PreservesStar]
    (hβ : ∀ g b, β' g b = β (q g) b) :
    (iota (L.pullback q hq) (c.pullbackGroupAs q hq β' hβ)).toKK =
      BanachKK.pullbackAs q hq (fun _ _ => rfl) hβ (iota L c).toKK :=
  BanachCycle.toKK_eq_of_iso (iota_pullbackAs L c q hq β' hβ)

theorem iotaKK_pullback (L : ContinuousLength G) (c : ContinuousKasparovCycle.{_, _, _, _, w} α β)
    (q : H →* G) (hq : Continuous q) :
    iotaKK (L.pullback q hq) (Quotient.mk _ (c.pullbackGroup q hq)) =
      BanachKK.pullback q hq (iotaKK L (Quotient.mk _ c)) :=
  BanachCycle.toKK_eq_of_iso (iota_pullback L c q hq)

end Pullback

section Zero

variable {𝕜 : Type} [RCLike 𝕜] {G A B : Type*} [Group G] [TopologicalSpace G]
  [NonUnitalNormedRing A] [StarRing A] [CStarRing A] [NormedSpace 𝕜 A] [StarModule 𝕜 A]
  [NonUnitalNormedRing B] [StarRing B] [CStarRing B] [NormedSpace 𝕜 B] [StarModule 𝕜 B]
  [SMulCommClass 𝕜 B B] [ContractiveApproxUnit B]
  {α : IsometricAction 𝕜 G A} {β : IsometricAction 𝕜 G B} [β.PreservesStar]

def iota_iso_zero (L : ContinuousLength G) (c : ContinuousKasparovCycle.{_, _, _, _, w} α β)
    (hV : Subsingleton c.E.hilbert.V) : (iota L c).Iso (BanachCycle.zero.{w} α β L) where
  left :=
    { toFun := fun _ => 0
      invFun := fun _ => 0
      left_inv := fun _ => @Subsingleton.elim c.E.hilbert.V hV _ _
      right_inv := fun _ => @Subsingleton.elim PUnit.{w + 1} _ _ _
      map_add' := fun _ _ => @Subsingleton.elim PUnit.{w + 1} _ _ _
      map_smul' := fun _ _ => @Subsingleton.elim PUnit.{w + 1} _ _ _
      continuous_toFun := continuous_const
      continuous_invFun := continuous_const }
  right :=
    { toFun := fun _ => 0
      invFun := fun _ => 0
      left_inv := fun _ => @Subsingleton.elim c.E.hilbert.V hV _ _
      right_inv := fun _ => @Subsingleton.elim PUnit.{w + 1} _ _ _
      map_add' := fun _ _ => @Subsingleton.elim PUnit.{w + 1} _ _ _
      map_smul' := fun _ _ => @Subsingleton.elim PUnit.{w + 1} _ _ _
      continuous_toFun := continuous_const
      continuous_invFun := continuous_const }
  left_coeff _ _ := @Subsingleton.elim PUnit.{w + 1} _ _ _
  right_coeff _ _ := @Subsingleton.elim PUnit.{w + 1} _ _ _
  pairing ξ v := by
    obtain rfl : ξ = Conj.toConj 0 := @Subsingleton.elim c.E.hilbert.V hV _ _
    change (0 : B) = c.E.hilbert.inner 0 v
    exact (c.E.hilbert.inner_zero_left v).symm
  left_group _ _ := @Subsingleton.elim PUnit.{w + 1} _ _ _
  right_group _ _ := @Subsingleton.elim PUnit.{w + 1} _ _ _
  left_source _ _ := @Subsingleton.elim PUnit.{w + 1} _ _ _
  right_source _ _ := @Subsingleton.elim PUnit.{w + 1} _ _ _
  left_grading _ := @Subsingleton.elim PUnit.{w + 1} _ _ _
  right_grading _ := @Subsingleton.elim PUnit.{w + 1} _ _ _
  left_op _ := @Subsingleton.elim PUnit.{w + 1} _ _ _
  right_op _ := @Subsingleton.elim PUnit.{w + 1} _ _ _

theorem iotaKK_mk_of_subsingleton (L : ContinuousLength G) (c : ContinuousKasparovCycle.{_, _, _, _, w} α β)
    (hV : Subsingleton c.E.hilbert.V) :
    iotaKK L (Quotient.mk (continuousKasparovHomotopySetoid α β) c) = (BanachCycle.zero.{w} α β L).toKK :=
  BanachCycle.toKK_eq_of_iso (iota_iso_zero L c hV)

end Zero

section ZeroComplex

variable {G A B : Type*} [Group G] [TopologicalSpace G]
  [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  (α : IsometricAction ℂ G A) (β : IsometricAction ℂ G B) [β.PreservesStar]
  [α.StronglyContinuous] [β.StronglyContinuous]

def iota_zero (L : ContinuousLength G) :
    (iota L (ContinuousKasparovCycle.zeroCycle.{w} α β)).Iso (BanachCycle.zero.{w} α β L) :=
  iota_iso_zero L _ ⟨fun _ _ => rfl⟩

theorem iotaKK_mk_zeroCycle (L : ContinuousLength G) :
    iotaKK L (Quotient.mk (continuousKasparovHomotopySetoid α β) (ContinuousKasparovCycle.zeroCycle.{w} α β)) =
      (BanachCycle.zero.{w} α β L).toKK :=
  BanachCycle.toKK_eq_of_iso (iota_zero α β L)

theorem iotaKK_zero [TopologicalSpace.SeparableSpace B] (L : ContinuousLength G) :
    iotaKK L (0 : ContinuousKasparovHomotopyClasses.{_, _, _, _, w} α β) =
      (BanachCycle.zero.{w} α β L).toKK :=
  BanachCycle.toKK_eq_of_iso (iota_zero α β L)

end ZeroComplex


section Coefficients

variable {𝕜 : Type} [RCLike 𝕜] {G A B D : Type*} [Group G] [TopologicalSpace G]
  [NonUnitalNormedRing A] [StarRing A] [CStarRing A] [NormedSpace 𝕜 A] [StarModule 𝕜 A]
  [NonUnitalNormedRing B] [StarRing B] [CStarRing B] [NormedSpace 𝕜 B] [StarModule 𝕜 B]
  [NonUnitalNormedRing D] [StarRing D] [CStarRing D] [NormedSpace 𝕜 D] [StarModule 𝕜 D]
  [SMulCommClass 𝕜 B B] [ContractiveApproxUnit B]
  {α : IsometricAction 𝕜 G A} {β : IsometricAction 𝕜 G B} {δ : IsometricAction 𝕜 G D}
  [β.PreservesStar] [δ.StronglyContinuous]

def iota_pullbackCoefficients (L : ContinuousLength G) (c : ContinuousKasparovCycle.{_, _, _, _, w} α β)
    (φ : D →⋆ₙₐ[𝕜] A) (hφ : ∀ x, ‖φ x‖ ≤ ‖x‖) (hφG : ∀ g x, φ (δ g x) = α g (φ x)) :
    (iota L (c.pullbackCoefficients φ hφ hφG)).Iso ((iota L c).comapSource φ hφ hφG) where
  left := ContinuousLinearEquiv.refl 𝕜 _
  right := ContinuousLinearEquiv.refl 𝕜 _
  left_coeff _ _ := rfl
  right_coeff _ _ := rfl
  pairing _ _ := rfl
  left_group _ _ := rfl
  right_group _ _ := rfl
  left_source a ξ := by
    change Conj.toConj (c.representation (φ (star a)) (Conj.ofConj ξ)) =
      Conj.toConj (c.representation (star (φ a)) (Conj.ofConj ξ))
    rw [map_star]
  right_source _ _ := rfl
  left_grading _ := rfl
  right_grading _ := rfl
  left_op _ := rfl
  right_op _ := rfl

theorem iotaKK_pullbackCoefficients (L : ContinuousLength G)
    (c : ContinuousKasparovCycle.{_, _, _, _, w} α β) (φ : D →⋆ₙₐ[𝕜] A) (hφ : ∀ x, ‖φ x‖ ≤ ‖x‖)
    (hφG : ∀ g x, φ (δ g x) = α g (φ x)) :
    iotaKK L (Quotient.mk (continuousKasparovHomotopySetoid δ β) (c.pullbackCoefficients φ hφ hφG)) =
      BanachKK.comapSource φ hφ hφG (iotaKK L (Quotient.mk (continuousKasparovHomotopySetoid α β) c)) :=
  BanachCycle.toKK_eq_of_iso (iota_pullbackCoefficients L c φ hφ hφG)

theorem iotaKK_classes_pullbackCoefficients (L : ContinuousLength G)
    (x : ContinuousKasparovHomotopyClasses.{_, _, _, _, w} α β) (φ : D →⋆ₙₐ[𝕜] A)
    (hφ : ∀ x, ‖φ x‖ ≤ ‖x‖) (hφG : ∀ g x, φ (δ g x) = α g (φ x)) :
    iotaKK L (ContinuousKasparovHomotopyClasses.pullbackCoefficients φ hφ hφG x) =
      BanachKK.comapSource φ hφ hφG (iotaKK L x) := by
  induction x using Quotient.inductionOn with
  | h c => exact iotaKK_pullbackCoefficients L c φ hφ hφG

end Coefficients

section SelfHomomorphism

variable {𝕜 : Type} [RCLike 𝕜] {G B : Type*} [Group G] [TopologicalSpace G]
  [NonUnitalNormedRing B] [StarRing B] [CStarRing B] [NormedSpace 𝕜 B] [StarModule 𝕜 B]
  [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B]

variable (𝕜 B) in
def conjStarEquiv : Conj B ≃L[𝕜] B where
  toFun ξ := star (Conj.ofConj ξ)
  invFun y := Conj.toConj (star y)
  left_inv ξ := by simp
  right_inv y := star_star y
  map_add' ξ ζ := star_add (Conj.ofConj ξ) (Conj.ofConj ζ)
  map_smul' r ξ := by
    change star ((starRingEnd 𝕜) r • Conj.ofConj ξ) = r • star (Conj.ofConj ξ)
    rw [star_smul]
    simp
  continuous_toFun := continuous_star.comp Conj.continuous_ofConj
  continuous_invFun := Conj.continuous_toConj.comp continuous_star

omit [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] in
@[simp] theorem conjStarEquiv_apply (ξ : Conj B) : conjStarEquiv 𝕜 B ξ = star (Conj.ofConj ξ) := rfl

variable [ContractiveApproxUnit B] [TopologicalSpace.SeparableSpace B]
  (β : IsometricAction 𝕜 G B) [β.PreservesStar] [β.StronglyContinuous]

def iota_selfHomomorphism (L : ContinuousLength G)
    (hn : ∀ a, ‖(NonUnitalStarAlgHom.id 𝕜 B) a‖ ≤ ‖a‖)
    (he : ∀ g a, (NonUnitalStarAlgHom.id 𝕜 B) (β g a) = β g ((NonUnitalStarAlgHom.id 𝕜 B) a))
    (hB : ∀ b : B, b ∈ closure (Submodule.span 𝕜 (Set.range fun p : B × B => p.1 * star p.2) : Set B))
    (hl : ∀ (b : B) {ε : ℝ}, 0 < ε → ∃ e : B, ‖e‖ ≤ 1 ∧ ‖e * b - b‖ < ε)
    (hr : ∀ (b : B) {ε : ℝ}, 0 < ε → ∃ e : B, ‖e‖ ≤ 1 ∧ ‖b * e - b‖ < ε) :
    (iota L (continuousSelfHomomorphismCycle β (NonUnitalStarAlgHom.id 𝕜 B) hn he hB)).Iso
      (BanachCycle.unit β L hl hr) :=
  { left := conjStarEquiv 𝕜 B
    right := ContinuousLinearEquiv.refl 𝕜 B
    left_coeff := fun b ξ => by
      change star (Conj.ofConj (V := B) ξ * star b) = b * star (Conj.ofConj (V := B) ξ)
      rw [star_mul, star_star]
    right_coeff := fun _ _ => rfl
    pairing := fun _ _ => rfl
    left_group := fun g ξ => by
      change star (β g (Conj.ofConj (V := B) ξ)) = β g (star (Conj.ofConj (V := B) ξ))
      rw [IsometricAction.PreservesStar.map_star]
    right_group := fun _ _ => rfl
    left_source := fun a ξ => by
      change star (star a * Conj.ofConj (V := B) ξ) = star (Conj.ofConj (V := B) ξ) * a
      rw [star_mul, star_star]
    right_source := fun _ _ => rfl
    left_grading := fun ξ => by
      change (conjStarEquiv 𝕜 B) ((hilbertOperator (selfHilbertModule (𝕜 := 𝕜) (B := B)) 1).1 ξ) =
        (conjStarEquiv 𝕜 B) ξ
      rw [hilbertOperator_one]
      rfl
    right_grading := fun _ => rfl
    left_op := fun ξ => by
      change (conjStarEquiv 𝕜 B) ((hilbertOperator (selfHilbertModule (𝕜 := 𝕜) (B := B)) 0).1 ξ) = 0
      rw [map_zero]
      exact (conjStarEquiv 𝕜 B).map_zero
    right_op := fun _ => rfl }

theorem iotaKK_selfHomomorphism (L : ContinuousLength G)
    (hn : ∀ a, ‖(NonUnitalStarAlgHom.id 𝕜 B) a‖ ≤ ‖a‖)
    (he : ∀ g a, (NonUnitalStarAlgHom.id 𝕜 B) (β g a) = β g ((NonUnitalStarAlgHom.id 𝕜 B) a))
    (hB : ∀ b : B, b ∈ closure (Submodule.span 𝕜 (Set.range fun p : B × B => p.1 * star p.2) : Set B))
    (hl : ∀ (b : B) {ε : ℝ}, 0 < ε → ∃ e : B, ‖e‖ ≤ 1 ∧ ‖e * b - b‖ < ε)
    (hr : ∀ (b : B) {ε : ℝ}, 0 < ε → ∃ e : B, ‖e‖ ≤ 1 ∧ ‖b * e - b‖ < ε) :
    iotaKK L (Quotient.mk (continuousKasparovHomotopySetoid β β)
      (continuousSelfHomomorphismCycle β (NonUnitalStarAlgHom.id 𝕜 B) hn he hB)) =
      (BanachCycle.unit β L hl hr).toKK :=
  BanachCycle.toKK_eq_of_iso (iota_selfHomomorphism β L hn he hB hl hr)

end SelfHomomorphism

end Bost.Lafforgue
