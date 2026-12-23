module

public import Bost.Amenable.HigsonKasparovStageLift
public import Bost.Amenable.HigsonKasparovStage
public import Bost.Amenable.HigsonKasparovQuasiRoots

@[expose] public section

noncomputable section
open Set Filter Topology TopologicalSpace
open scoped ZeroAtInfty CompactlySupported

namespace Bost.Amenable.HigsonKasparov.ProperExtension

open Bost.Analytic

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [LocallyCompactSpace G] {P : ProperSupportedObject.{u,v} G}

local notation "A" => P.obj.alg.carrier

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G]
  [LocallyCompactSpace G] in
theorem exists_boundedCut {Y : Type*} [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y]
    {K : Set Y} (hK : IsCompact K) :
    ∃ f : C_c(Y, ℝ), (∀ x, 0 ≤ f x) ∧ (∀ x, f x ≤ 1) ∧ ∀ x ∈ K, f x = 1 := by
  obtain ⟨g, h1, hc, _, h01⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen hK
    isOpen_univ (subset_univ K)
  exact ⟨⟨g, hc⟩, fun x => (h01 x).1, fun x => (h01 x).2, fun x hx => h1 hx⟩

omit [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G] in
theorem norm_central_le {k : C_c(P.space, ℝ)} (h0 : ∀ x, 0 ≤ k x) (h1 : ∀ x, k x ≤ 1) :
    ‖central P k‖ ≤ 1 := by
  refine (NonUnitalStarAlgHom.norm_apply_le P.centerHom (complexCut P k)).trans ?_
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  refine (BoundedContinuousFunction.norm_le zero_le_one).mpr fun x => ?_
  change ‖((k x : ℝ) : ℂ)‖ ≤ 1
  rw [Complex.norm_real, Real.norm_of_nonneg (h0 x)]
  exact h1 x

omit [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G] in
theorem exists_central_approx (b : A) {ε : ℝ} (hε : 0 < ε) :
    ∃ k : C_c(P.space, ℝ), (∀ x, 0 ≤ k x) ∧ (∀ x, k x ≤ 1) ∧ ‖central P k * b - b‖ < ε := by
  obtain ⟨a, ⟨f, b', rfl⟩, hab⟩ := Metric.mem_closure_iff.mp (P.nondegenerate b) (ε / 4)
    (by positivity)
  rw [dist_eq_norm] at hab
  let δ : ℝ := ε / (4 * (‖b'‖ + 1))
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hM : IsCompact {x : P.space | δ ≤ ‖f x‖} := by
    have h : ∀ᶠ x in cocompact P.space, ‖f x‖ < δ :=
      (tendsto_zero_iff_norm_tendsto_zero.mp (zero_at_infty f)).eventually_lt_const hδ
    obtain ⟨K, hK, hKs⟩ := mem_cocompact.mp h
    refine hK.of_isClosed_subset (isClosed_le continuous_const (map_continuous f).norm)
      fun x hx => ?_
    by_contra h
    have h1 : ‖f x‖ < δ := hKs h
    have h2 : δ ≤ ‖f x‖ := hx
    linarith
  obtain ⟨k, h0, h1, h2⟩ := exists_boundedCut hM
  refine ⟨k, h0, h1, ?_⟩
  have h3 : ‖complexCut P k * f - f‖ ≤ δ := by
    rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
    refine (BoundedContinuousFunction.norm_le hδ.le).mpr fun x => ?_
    change ‖((k x : ℝ) : ℂ) * f x - f x‖ ≤ δ
    have h4 : ((k x : ℝ) : ℂ) * f x - f x = ((k x - 1 : ℝ) : ℂ) * f x := by
      rw [Complex.ofReal_sub, Complex.ofReal_one, sub_mul, one_mul]
    rw [h4, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    by_cases hx : δ ≤ ‖f x‖
    · rw [h2 x hx, sub_self, abs_zero, zero_mul]
      exact hδ.le
    have h5 : |k x - 1| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith [h0 x, h1 x]
    exact (mul_le_of_le_one_left (norm_nonneg _) h5).trans (not_le.mp hx).le
  set a := P.centerHom f * b' with ha
  have h6 : ‖central P k * a - a‖ ≤ δ * ‖b'‖ := by
    have h7 : central P k * a - a = P.centerHom (complexCut P k * f - f) * b' := by
      rw [ha, map_sub, map_mul, sub_mul, mul_assoc]
      rfl
    rw [h7]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
      ((NonUnitalStarAlgHom.norm_apply_le P.centerHom _).trans h3) (norm_nonneg _))
  have h8 : δ * ‖b'‖ ≤ ε / 4 := by
    have h9 : δ * ‖b'‖ ≤ δ * (‖b'‖ + 1) := mul_le_mul_of_nonneg_left (by linarith) hδ.le
    have h10 : δ * (‖b'‖ + 1) = ε / 4 := by
      simp only [δ]
      field_simp
    linarith
  have h11 : central P k * b - b = central P k * (b - a) + (central P k * a - a) - (b - a) := by
    rw [mul_sub]
    abel
  have h12 : ‖central P k * (b - a)‖ ≤ ‖b - a‖ :=
    (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_right (norm_central_le h0 h1)
      (norm_nonneg _)).trans_eq (one_mul _))
  rw [h11]
  refine (norm_sub_le _ _).trans_lt ?_
  refine lt_of_le_of_lt (add_le_add (norm_add_le _ _) le_rfl) ?_
  linarith

theorem exists_stageData (W : Finset A) {K : Set G} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ w : StageData P, ∀ g ∈ K, ∀ x ∈ W,
      ‖w.element * x * P.obj.alg.action g w.element - x‖ < ε := by
  classical
  let S : ℝ := 1 + ∑ x ∈ W, ‖x‖
  have hS1 : 1 ≤ S := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  have hS : 0 < S := zero_lt_one.trans_le hS1
  let η : ℝ := ε / (20 * S)
  have hη : 0 < η := div_pos hε (by positivity)
  obtain ⟨w₀, hsa, hn, hinv, happ⟩ := exists_quasiInvariantRoot P.obj.alg.action W hK hη
  obtain ⟨k, k0, k1, hk⟩ := exists_central_approx w₀ hη
  obtain ⟨k', k'0, k'1, hk'⟩ := exists_boundedCut k.hasCompactSupport
  obtain ⟨f, f0, _, hf⟩ := exists_boundedCut k'.hasCompactSupport
  have hmul (φ ψ : C_c(P.space, ℝ)) (h : ∀ x ∈ tsupport ψ, φ x = 1) (x : P.space) :
      φ x * ψ x = ψ x := by
    by_cases hx : x ∈ tsupport ψ
    · rw [h x hx, one_mul]
    · rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]
  set w := central P k * w₀ with hw
  have hwsa : star w = w := by
    rw [hw, star_mul, central_star, hsa, (central_commute P k w₀).eq]
  have hwn : ‖w‖ ≤ 1 := by
    refine (norm_mul_le _ _).trans ?_
    nlinarith [norm_central_le (P := P) k0 k1, hn, norm_nonneg (central P k), norm_nonneg w₀]
  have hsupp : Supported k' w := by
    have h : k' * k = k := by
      ext x
      exact hmul k' k hk' x
    change central P k' * (central P k * w₀) = central P k * w₀
    rw [← mul_assoc, central_mul, h]
  refine ⟨⟨⟨w, hwsa, hwn, k', hsupp⟩, f, f0, hmul f k' hf⟩, fun g hg x hx => ?_⟩
  change ‖w * x * P.obj.alg.action g w - x‖ < ε
  have hww : ‖w - w₀‖ < η := hk
  have hxS : ‖x‖ ≤ S := (Finset.single_le_sum (f := fun x : A => ‖x‖)
    (fun _ _ => norm_nonneg _) hx).trans (le_add_of_nonneg_left zero_le_one)
  have h1 : ‖P.obj.alg.action g w - w‖ ≤ 3 * η := by
    have h2 : P.obj.alg.action g w - w = P.obj.alg.action g (w - w₀) +
        (P.obj.alg.action g w₀ - w₀) - (w - w₀) := by
      rw [map_sub]
      abel
    have h3 : ‖P.obj.alg.action g (w - w₀)‖ < η := by rwa [P.obj.alg.action.norm_apply]
    rw [h2]
    refine (norm_sub_le _ _).trans ?_
    refine (add_le_add (norm_add_le _ _) le_rfl).trans ?_
    linarith [hinv g hg]
  have h4 : ‖w * x - x‖ ≤ 2 * η * S := by
    have h5 : w * x - x = (w - w₀) * x - (x - w₀ * x) := by
      rw [sub_mul]
      abel
    have h6 : ‖(w - w₀) * x‖ ≤ η * S :=
      (norm_mul_le _ _).trans (mul_le_mul hww.le hxS (norm_nonneg _) hη.le)
    have h7 : η ≤ η * S := le_mul_of_one_le_right hη.le hS1
    rw [h5]
    exact (norm_sub_le _ _).trans (by linarith [(happ x hx).1])
  have h8 : ‖x * w - x‖ ≤ 2 * η * S := by
    have h5 : x * w - x = x * (w - w₀) - (x - x * w₀) := by
      rw [mul_sub]
      abel
    have h6 : ‖x * (w - w₀)‖ ≤ η * S :=
      (norm_mul_le _ _).trans ((mul_le_mul hxS hww.le (norm_nonneg _) hS.le).trans_eq
        (mul_comm _ _))
    have h7 : η ≤ η * S := le_mul_of_one_le_right hη.le hS1
    rw [h5]
    exact (norm_sub_le _ _).trans (by linarith [(happ x hx).2])
  have h9 : w * x * P.obj.alg.action g w - x =
      w * x * (P.obj.alg.action g w - w) + w * (x * w - x) + (w * x - x) := by
    simp only [mul_sub, mul_assoc]
    abel
  have h10 : ‖w * x * (P.obj.alg.action g w - w)‖ ≤ S * (3 * η) := by
    refine (norm_mul_le _ _).trans (mul_le_mul ?_ h1 (norm_nonneg _) hS.le)
    exact (norm_mul_le _ _).trans ((mul_le_mul hwn hxS (norm_nonneg _) zero_le_one).trans_eq
      (one_mul _))
  have h11 : ‖w * (x * w - x)‖ ≤ 2 * η * S :=
    (norm_mul_le _ _).trans ((mul_le_mul hwn h8 (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
  have h12 : η * S = ε / 20 := by
    simp only [η]
    field_simp
  rw [h9]
  refine lt_of_le_of_lt (norm_add₃_le) ?_
  nlinarith

end Bost.Amenable.HigsonKasparov.ProperExtension
