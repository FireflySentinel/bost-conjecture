module

public import Bost.KK.ProperSupportedObject
public import Bost.Analytic.HilbertModuleApproximateUnit
public import Bost.Analytic.HilbertModuleComplete
public import Bost.Analytic.HilbertModuleCompact
public import Bost.Analytic.KasparovCycle
public import Mathlib.Topology.UrysohnsLemma

@[expose] public noncomputable section

open Set Filter Topology
open scoped ZeroAtInfty CStarAlgebra ComplexOrder

namespace Bost.Criterion.GammaLift

open KK Analytic Statement Bost.Amenable.HigsonKasparov

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] (P : ProperSupportedObject.{u,v} G)
  (E : HilbertModule ℂ P.obj.alg.carrier)

theorem norm_centerHom_le (h : C₀(P.space, ℂ)) : ‖P.centerHom h‖ ≤ ‖h‖ :=
  NonUnitalStarAlgHom.norm_apply_le P.centerHom h

theorem isAdjoint_central (h : C₀(P.space, ℂ)) :
    E.IsAdjoint (E.right (P.centerHom h)) (E.right (P.centerHom (star h))) := by
  intro x y
  have hl : E.inner (E.right (P.centerHom h) x) y = star (P.centerHom h) * E.inner x y := by
    rw [← E.inner_star, E.inner_right, star_mul, E.inner_star]
  rw [hl, E.inner_right, ← map_star]
  exact P.central (star h) (E.inner x y)

def central (h : C₀(P.space, ℂ)) : E.adjointable :=
  ⟨E.right (P.centerHom h), E.right (P.centerHom (star h)), isAdjoint_central P E h⟩

theorem central_val (h : C₀(P.space, ℂ)) (x : E.V) :
    (central P E h).val x = E.right (P.centerHom h) x := rfl

theorem norm_central_le (h : C₀(P.space, ℂ)) : ‖central P E h‖ ≤ ‖h‖ := by
  change ‖E.right (P.centerHom h)‖ ≤ ‖h‖
  exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg h) fun x =>
    (E.right_bound _ x).trans (mul_le_mul_of_nonneg_right (norm_centerHom_le P h) (norm_nonneg x))

theorem central_mul (h k : C₀(P.space, ℂ)) :
    central P E (h * k) = central P E h * central P E k := by
  refine Subtype.ext (ContinuousLinearMap.ext fun x => ?_)
  change E.right (P.centerHom (h * k)) x = E.right (P.centerHom h) (E.right (P.centerHom k) x)
  rw [mul_comm h k, map_mul, E.right_mul]

theorem central_commute (h : C₀(P.space, ℂ)) (T : E.adjointable) :
    central P E h * T = T * central P E h := by
  refine Subtype.ext (ContinuousLinearMap.ext fun x => ?_)
  change E.right (P.centerHom h) (T.val x) = T.val (E.right (P.centerHom h) x)
  exact ((E.isAdjoint_star T).rightLinear x (P.centerHom h)).symm

theorem exists_right_central_small (x : E.V) {e : ℝ} (he : 0 < e) :
    ∃ K : Set P.space, IsCompact K ∧ ∀ h : C₀(P.space, ℂ), ‖h‖ ≤ 1 → (∀ t ∈ K, h t = 0) →
      ‖E.right (P.centerHom h) x‖ ≤ e := by
  let : PartialOrder P.obj.alg.carrier := CStarAlgebra.spectralOrder _
  let : StarOrderedRing P.obj.alg.carrier := CStarAlgebra.spectralOrderedRing _
  have he3 : 0 < e / 3 := by positivity
  obtain ⟨_, ⟨a, rfl⟩, ha⟩ := Metric.mem_closure_iff.mp (E.mem_closure_right_range x) _ he3
  rw [dist_eq_norm] at ha
  have hd : 0 < e / 3 / (‖x‖ + 1) := by positivity
  obtain ⟨b, ⟨f, b', rfl⟩, hb⟩ := Metric.mem_closure_iff.mp (P.nondegenerate a) _ hd
  rw [dist_eq_norm] at hb
  have hd' : 0 < e / 3 / (‖x‖ * ‖b'‖ + 1) := by positivity
  have hcs : ∃ f' : C₀(P.space, ℂ), ‖f - f'‖ ≤ e / 3 / (‖x‖ * ‖b'‖ + 1) ∧
      ∃ K : Set P.space, IsCompact K ∧ ∀ t ∉ K, f' t = 0 := by
    have h := (ZeroAtInftyContinuousMapClass.zero_at_infty f).eventually
      (Metric.ball_mem_nhds (0 : ℂ) hd')
    obtain ⟨K, hK, hsub⟩ := mem_cocompact.mp h
    obtain ⟨c, hc1, -, hc, hcb⟩ := exists_continuous_one_zero_of_isCompact hK isClosed_empty
      (disjoint_empty K)
    let w : C₀(P.space, ℂ) := ⟨⟨fun t => (c t : ℂ), Complex.continuous_ofReal.comp c.continuous⟩,
      (hc.comp_left (g := fun r : ℝ => (r : ℂ)) Complex.ofReal_zero).is_zero_at_infty⟩
    refine ⟨w * f, ?_, tsupport c, hc, fun t ht => ?_⟩
    · rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
      refine (BoundedContinuousFunction.norm_le hd'.le).mpr fun t => ?_
      change ‖f t - (c t : ℂ) * f t‖ ≤ _
      by_cases ht : t ∈ K
      · rw [hc1 ht, Pi.one_apply, Complex.ofReal_one, one_mul, sub_self, norm_zero]
        exact hd'.le
      · have h0 : dist (f t) 0 < e / 3 / (‖x‖ * ‖b'‖ + 1) := hsub ht
        rw [dist_zero_right] at h0
        have h2 : f t - (c t : ℂ) * f t = ((1 - c t : ℝ) : ℂ) * f t := by
          rw [Complex.ofReal_sub, Complex.ofReal_one, sub_mul, one_mul]
        rw [h2, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr (hcb t).2)]
        exact (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ (hcb t).1)).trans h0.le
    · change (c t : ℂ) * f t = 0
      rw [image_eq_zero_of_notMem_tsupport ht, Complex.ofReal_zero, zero_mul]
  obtain ⟨f', hf', K, hK, hz⟩ := hcs
  refine ⟨K, hK, fun h hh hhK => ?_⟩
  have h0 : f' * h = 0 := ZeroAtInftyContinuousMap.ext fun t => by
    change f' t * h t = 0
    by_cases ht : t ∈ K
    · rw [hhK t ht, mul_zero]
    · rw [hz t ht, zero_mul]
  have hzero : E.right (P.centerHom h) (E.right (P.centerHom f' * b') x) = 0 := by
    rw [← E.right_mul, mul_assoc, ← (P.central h b').eq, ← mul_assoc, ← map_mul, h0, map_zero,
      zero_mul, map_zero, zero_apply]
  have hn (y : E.V) : ‖E.right (P.centerHom h) y‖ ≤ ‖y‖ :=
    (E.right_bound _ y).trans (mul_le_of_le_one_left (norm_nonneg _)
      ((norm_centerHom_le P h).trans hh))
  have h1 : ‖E.right a x - E.right (P.centerHom f' * b') x‖ ≤ e / 3 + e / 3 := by
    have h2 : E.right a x - E.right (P.centerHom f' * b') x =
        E.right (a - P.centerHom f * b') x + E.right (P.centerHom (f - f') * b') x := by
      rw [map_sub, map_sub, sub_mul, map_sub, sub_apply, sub_apply, sub_add_sub_cancel]
    rw [h2]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (E.right_bound _ x).trans ((mul_le_mul hb.le (le_add_of_nonneg_right zero_le_one)
        (norm_nonneg _) hd.le).trans_eq ?_)
      exact div_mul_cancel₀ _ (by positivity)
    · have h3 : ‖P.centerHom (f - f') * b'‖ ≤ e / 3 / (‖x‖ * ‖b'‖ + 1) * ‖b'‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
          ((norm_centerHom_le P _).trans hf') (norm_nonneg _))
      refine (E.right_bound _ x).trans ((mul_le_mul_of_nonneg_right h3 (norm_nonneg x)).trans ?_)
      rw [mul_assoc, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      refine mul_le_mul_of_nonneg_left ?_ he3.le
      rw [mul_comm]
      exact le_add_of_nonneg_right zero_le_one
  have h4 : E.right (P.centerHom h) x = E.right (P.centerHom h) (x - E.right a x) +
      E.right (P.centerHom h) (E.right a x - E.right (P.centerHom f' * b') x) := by
    rw [map_sub, map_sub, hzero, sub_zero, sub_add_cancel]
  rw [h4]
  refine (norm_add_le _ _).trans ((add_le_add ((hn _).trans ha.le) ((hn _).trans h1)).trans ?_)
  linarith

theorem exists_compact_central_small (R : E.V →L[ℂ] E.V) (hR : R ∈ E.compactOperators) {e : ℝ}
    (he : 0 < e) : ∃ K : Set P.space, IsCompact K ∧ ∀ h : C₀(P.space, ℂ), ‖h‖ ≤ 1 →
      (∀ t ∈ K, h t = 0) → ‖R * (central P E h).val‖ ≤ e := by
  let Small (T : E.V →L[ℂ] E.V) : Prop := ∀ e : ℝ, 0 < e → ∃ K : Set P.space, IsCompact K ∧
    ∀ h : C₀(P.space, ℂ), ‖h‖ ≤ 1 → (∀ t ∈ K, h t = 0) → ‖T * (central P E h).val‖ ≤ e
  have hM (h : C₀(P.space, ℂ)) (hh : ‖h‖ ≤ 1) : ‖(central P E h).val‖ ≤ 1 :=
    (norm_central_le P E h).trans hh
  let S : Submodule ℂ (E.V →L[ℂ] E.V) :=
    { carrier := {T | Small T}
      zero_mem' := fun e he => ⟨∅, isCompact_empty, fun h _ _ => by
        rw [zero_mul, norm_zero]
        exact he.le⟩
      add_mem' := fun {a b} ha hb e he => by
        obtain ⟨K, hK, h1⟩ := ha (e / 2) (half_pos he)
        obtain ⟨L, hL, h2⟩ := hb (e / 2) (half_pos he)
        refine ⟨K ∪ L, hK.union hL, fun h hh hz => ?_⟩
        rw [add_mul]
        exact (norm_add_le _ _).trans ((add_le_add (h1 h hh fun t ht => hz t (Or.inl ht))
          (h2 h hh fun t ht => hz t (Or.inr ht))).trans_eq (add_halves e))
      smul_mem' := fun r a ha e he => by
        obtain ⟨K, hK, h1⟩ := ha (e / (‖r‖ + 1)) (by positivity)
        refine ⟨K, hK, fun h hh hz => ?_⟩
        rw [smul_mul_assoc, norm_smul]
        refine (mul_le_mul (le_add_of_nonneg_right zero_le_one) (h1 h hh hz) (norm_nonneg _)
          (by positivity)).trans_eq ?_
        exact mul_div_cancel₀ _ (by positivity) }
  have hS : IsClosed (S : Set (E.V →L[ℂ] E.V)) := by
    refine isClosed_of_closure_subset fun T hT e he => ?_
    obtain ⟨T', hT', hd⟩ := Metric.mem_closure_iff.mp hT (e / 2) (half_pos he)
    obtain ⟨K, hK, h1⟩ := hT' (e / 2) (half_pos he)
    refine ⟨K, hK, fun h hh hz => ?_⟩
    have h2 : T * (central P E h).val = (T - T') * (central P E h).val +
        T' * (central P E h).val := by rw [sub_mul, sub_add_cancel]
    rw [h2]
    refine (norm_add_le _ _).trans ((add_le_add ((norm_mul_le _ _).trans ?_)
      (h1 h hh hz)).trans_eq (add_halves e))
    rw [dist_eq_norm] at hd
    exact (mul_le_mul hd.le (hM h hh) (norm_nonneg _) (half_pos he).le).trans_eq (mul_one _)
  have hgen : Submodule.span ℂ (range fun p : E.V × E.V => E.rankOne p.1 p.2) ≤ S := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨⟨x, y⟩, rfl⟩ e he
    obtain ⟨K, hK, h1⟩ := exists_right_central_small P E x
      (show 0 < e / (‖y‖ + 1) by positivity)
    refine ⟨K, hK, fun h hh hz => ?_⟩
    refine ContinuousLinearMap.opNorm_le_bound _ he.le fun z => ?_
    change ‖E.rankOne x y ((central P E h).val z)‖ ≤ e * ‖z‖
    have h2 : E.rankOne x y ((central P E h).val z) =
        E.right (E.inner y z) (E.right (P.centerHom h) x) := by
      rw [E.rankOne_apply, central_val, E.inner_right, ← (P.central h (E.inner y z)).eq,
        E.right_mul]
    rw [h2]
    refine (E.right_bound _ _).trans ((mul_le_mul (E.inner_bound y z) (h1 h hh hz)
      (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans ?_)
    have h3 : ‖y‖ * (e / (‖y‖ + 1)) ≤ e := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity), mul_comm]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) he.le
    calc ‖y‖ * ‖z‖ * (e / (‖y‖ + 1)) = ‖y‖ * (e / (‖y‖ + 1)) * ‖z‖ := by ring
      _ ≤ e * ‖z‖ := mul_le_mul_of_nonneg_right h3 (norm_nonneg z)
  have h : R ∈ (S : Set (E.V →L[ℂ] E.V)) := closure_minimal hgen hS hR
  exact h e he

end Bost.Criterion.GammaLift
