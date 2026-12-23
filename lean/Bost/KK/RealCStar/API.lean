module

public import Bost.KK.RealCStar.Positive

@[expose] public section

noncomputable section

namespace Bost.KK.RealCStar

open Statement

section UnitizationField

variable {S : Type*} [Field S] {B : Type*} [NonUnitalRing B] [Module S B]
  [IsScalarTower S B B] [SMulCommClass S B B]

theorem algebraMap_add_inr_eq {c : S} (hc : c ≠ 0) (x : B) :
    algebraMap S (Unitization S B) c + (x : Unitization S B) =
      algebraMap S (Unitization S B) c * (1 + ((c⁻¹ • x : B) : Unitization S B)) := by
  ext
  · simp
  · simp [Unitization.algebraMap_eq_inl, smul_smul, mul_inv_cancel₀ hc]

end UnitizationField

section Generic

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [StarRing R] [CStarRing R]
  [StarModule ℝ R] [CompleteSpace R] [NormOneClass R] [Nontrivial R]

omit [CStarRing R] [StarModule ℝ R] [CompleteSpace R] [NormOneClass R] [Nontrivial R] in
theorem Pos.isUnit_algebraMap_add {y : R} (hy : Pos y) {c : ℝ} (hc : 0 < c) :
    IsUnit (algebraMap ℝ R c + y) := by
  have hn : (-c) ∉ spectrum ℝ y := fun h => by
    have := hy.2 h
    simp only [Set.mem_Ici] at this
    linarith
  have hu : IsUnit (algebraMap ℝ R (-c) - y) := by
    by_contra hu
    exact hn (spectrum.mem_iff.mpr hu)
  convert hu.neg using 1
  rw [map_neg]
  abel

theorem Pos.exists_inv_approx (hR : SpecReal R) {H : R} (hH : Pos H) {δ : ℝ} (hδ : 0 < δ) :
    ∃ u : R, IsSelfAdjoint u ∧ H * u = 1 - δ • u ∧ ‖u * H * u‖ ≤ 1 / (4 * δ) := by
  set v : R := algebraMap ℝ R δ + H with hvdef
  have hv : IsUnit v := hH.isUnit_algebraMap_add hδ
  set u : R := ↑hv.unit⁻¹ with hudef
  have hvu : v * u = 1 := hv.mul_val_inv
  have huv : u * v = 1 := hv.val_inv_mul
  have hvsa : IsSelfAdjoint v := (IsSelfAdjoint.algebraMap R (IsSelfAdjoint.all δ)).add hH.1
  have hus : star u = u := by
    have h1 : star u * v = 1 := by
      rw [← hvsa.star_eq, ← star_mul, hvu, star_one]
    calc star u = star u * (v * u) := by rw [hvu, mul_one]
      _ = star u * v * u := (mul_assoc _ _ _).symm
      _ = u := by rw [h1, one_mul]
  have husa : IsSelfAdjoint u := hus
  obtain ⟨s, hs, hss, hcomm⟩ := hH.sqrt hR
  have hvs : Commute v s :=
    hcomm v ((Algebra.commute_algebraMap_left δ H).add_left (Commute.refl H))
  have hus' : u * s = s * u := by
    have h1 : Commute (↑hv.unit : R) s := by rw [hv.unit_spec]; exact hvs
    exact h1.units_inv_left.eq
  have hsu : IsSelfAdjoint (s * u) := by
    rw [IsSelfAdjoint, star_mul, hus, hs.1.star_eq, hus']
  have hpos1 : Pos (u * H * u) := by
    have : u * H * u = (s * u) * (s * u) := by
      rw [← hss]
      simp only [← mul_assoc]
      rw [hus']
    rw [this]
    exact pos_mul_self hR hsu
  have e1 : u * H * u = u - δ • (u * u) := by
    have hH' : H = v - algebraMap ℝ R δ := by rw [hvdef]; abel
    rw [hH', mul_sub, sub_mul, huv, one_mul, Algebra.algebraMap_eq_smul_one, mul_smul_comm,
      mul_one, smul_mul_assoc]
  set w : R := u - algebraMap ℝ R (1 / (2 * δ)) with hwdef
  have hwsa : IsSelfAdjoint w :=
    husa.sub (IsSelfAdjoint.algebraMap R (IsSelfAdjoint.all _))
  have e2 : algebraMap ℝ R (1 / (4 * δ)) - u * H * u = δ • (w * w) := by
    obtain ⟨a, ha⟩ : ∃ a : ℝ, a = 1 / (2 * δ) := ⟨_, rfl⟩
    have hww : w * w = u * u - (2 * a) • u + algebraMap ℝ R (a ^ 2) := by
      rw [hwdef, ← ha]
      simp only [Algebra.algebraMap_eq_smul_one, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm,
        one_mul, mul_one, smul_sub, smul_smul, two_mul, add_smul, pow_two]
      abel
    have hδ' : δ ≠ 0 := hδ.ne'
    have c1 : δ * (2 * a) = 1 := by rw [ha]; field_simp
    have c2 : δ * a ^ 2 = 1 / (4 * δ) := by rw [ha]; field_simp; ring
    rw [e1, hww]
    simp only [Algebra.algebraMap_eq_smul_one, smul_add, smul_sub, smul_smul, c1, c2, one_smul]
    abel
  have hpos2 : Pos (algebraMap ℝ R (1 / (4 * δ)) - u * H * u) := by
    rw [e2]
    exact (pos_mul_self hR hwsa).smul hR hδ.le
  have hHu : H * u = 1 - δ • u := by
    have := hvu
    rw [hvdef, add_mul, ← Algebra.smul_def] at this
    exact eq_sub_of_add_eq' this
  refine ⟨u, husa, hHu, ?_⟩
  have := hpos1.norm_le hR hpos2
  rwa [norm_algebraMap', Real.norm_of_nonneg (by positivity)] at this

theorem exists_norm_sub_mul_le (hR : SpecReal R) (b : R) (hH : Pos (star b * b)) {δ : ℝ}
    (hδ : 0 < δ) : ∃ u : R, ‖b - b * (star b * b * u)‖ ^ 2 ≤ δ / 4 := by
  obtain ⟨u, husa, hHu, hn⟩ := hH.exists_inv_approx hR hδ
  refine ⟨u, ?_⟩
  have h1 : b - b * (star b * b * u) = δ • (b * u) := by
    rw [hHu, mul_sub, mul_one, mul_smul_comm, sub_sub_cancel]
  have h2 : ‖b * u‖ * ‖b * u‖ = ‖u * (star b * b) * u‖ := by
    rw [← CStarRing.norm_star_mul_self, star_mul, husa.star_eq]
    congr 1
    noncomm_ring
  rw [h1, norm_smul, Real.norm_of_nonneg hδ.le, mul_pow, pow_two ‖b * u‖, h2]
  calc δ ^ 2 * ‖u * (star b * b) * u‖ ≤ δ ^ 2 * (1 / (4 * δ)) :=
        mul_le_mul_of_nonneg_left hn (by positivity)
    _ = δ / 4 := by field_simp

end Generic

section Real

variable {A : Type*} [NonUnitalNormedRing A] [StarRing A] [CStarRing A] [NormedSpace ℝ A]
  [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [StarModule ℝ A] [CompleteSpace A]

local notation "Ã" => Unitization ℝ A

omit [CStarRing A] [NormedSpace ℝ A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [StarModule ℝ A] [CompleteSpace A] in
theorem IsPos.star_eq {a : A} (ha : IsPos a) : star a = a := by
  obtain ⟨c, rfl⟩ := ha
  simp

theorem exists_near_mul_star (hA : IsCStar ℝ A) (b : A) {δ : ℝ} (hδ : 0 < δ) :
    ∃ y : A, ‖b - b * star y‖ ^ 2 ≤ δ / 4 := by
  have hH : Pos (star (b : Ã) * (b : Ã)) := by
    rw [← Unitization.inr_star, ← Unitization.inr_mul]
    exact pos_inr_star_mul_self hA b
  obtain ⟨u, hu⟩ := exists_norm_sub_mul_le (specReal_unitization hA) (b : Ã) hH hδ
  set d : A := u.fst • b + b * u.snd
  have hbu : (b : Ã) * u = (d : Ã) := inr_mul_eq u b
  refine ⟨star d * b, ?_⟩
  have h3 : ((b - b * star (star d * b) : A) : Ã) = (b : Ã) - (b : Ã) * (star (b : Ã) * (b : Ã) * u) := by
    rw [star_mul, star_star, Unitization.inr_sub, Unitization.inr_mul, Unitization.inr_mul, ← hbu,
      ← Unitization.inr_star]
    simp only [mul_assoc]
  rw [← Unitization.norm_inr (𝕜 := ℝ), h3]
  exact hu

theorem mem_closure_range_mul_star (hA : IsCStar ℝ A) (b : A) :
    b ∈ closure (Set.range fun p : A × A => p.1 * star p.2) := by
  refine Metric.mem_closure_iff.2 fun ε hε => ?_
  obtain ⟨y, hy⟩ := exists_near_mul_star hA b (δ := ε ^ 2) (by positivity)
  refine ⟨b * star y, ⟨(b, y), rfl⟩, ?_⟩
  rw [dist_eq_norm]
  have h1 : ‖b - b * star y‖ ^ 2 < ε ^ 2 := by nlinarith
  exact (pow_lt_pow_iff_left₀ (norm_nonneg _) hε.le two_ne_zero).mp h1

theorem mem_closure_span_mul_star_of_real (hA : IsCStar ℝ A) (b : A) :
    b ∈ closure (Submodule.span ℝ (Set.range fun p : A × A => p.1 * star p.2) : Set A) :=
  closure_mono Submodule.subset_span (mem_closure_range_mul_star hA b)

theorem norm_map_le_of_real {B : Type*} [NonUnitalNormedRing B] [StarRing B] [CStarRing B]
    [NormedSpace ℝ B] [IsScalarTower ℝ B B] [SMulCommClass ℝ B B] [StarModule ℝ B]
    [CompleteSpace B] (hB : IsCStar ℝ B) (φ : A →⋆ₙₐ[ℝ] B) (a : A) : ‖φ a‖ ≤ ‖a‖ := by
  set h : A := star a * a with hhdef
  have hφh : φ h = star (φ a) * φ a := by rw [hhdef, map_mul, map_star]
  have key : ‖φ h‖ ≤ ‖h‖ := by
    rcases eq_or_ne h 0 with h0 | h0
    · simp [h0]
    have hpos : 0 < ‖h‖ := norm_pos_iff.mpr h0
    have hhsa : IsSelfAdjoint h := IsSelfAdjoint.star_mul_self a
    have hsa : IsSelfAdjoint (algebraMap ℝ Ã ‖h‖ - (h : Ã)) :=
      (IsSelfAdjoint.algebraMap Ã (IsSelfAdjoint.all _)).sub (isSelfAdjoint_inr hhsa)
    obtain ⟨s, hs, hss, -, -⟩ := exists_sqrt_of_norm_sub_le (R := Ã) hsa hpos
      (by rw [sub_sub_cancel, Unitization.norm_inr])
    set ψ := Unitization.starMap φ
    have h1 : ψ s * ψ s = algebraMap ℝ (Unitization ℝ B) ‖h‖ - ((φ h : B) : Unitization ℝ B) := by
      rw [← map_mul, hss, map_sub, AlgHomClass.commutes, Unitization.starMap_inr]
    have hψs : IsSelfAdjoint (ψ s) := hs.map ψ
    have hRB := specReal_unitization hB
    have hp1 : Pos ((φ h : B) : Unitization ℝ B) := by
      rw [hφh]
      exact pos_inr_star_mul_self hB (φ a)
    have hp2 : Pos (algebraMap ℝ (Unitization ℝ B) ‖h‖ - ((φ h : B) : Unitization ℝ B)) := by
      rw [← h1]
      exact pos_mul_self hRB hψs
    have := hp1.norm_le hRB hp2
    rwa [Unitization.norm_inr, norm_algebraMap', Real.norm_of_nonneg (norm_nonneg _)] at this
  have e1 : ‖φ a‖ * ‖φ a‖ = ‖φ h‖ := by rw [hφh, CStarRing.norm_star_mul_self]
  have e2 : ‖a‖ * ‖a‖ = ‖h‖ := by rw [hhdef, CStarRing.norm_star_mul_self]
  exact (mul_self_le_mul_self_iff (norm_nonneg _) (norm_nonneg _)).mpr (by rw [e1, e2]; exact key)

theorem isPos_continuousMap_of_real {J : Type*} [TopologicalSpace J] [CompactSpace J]
    (hA : IsCStar ℝ A) (f : C(J, A)) (hf : ∀ s, IsPos (f s)) : IsPos f := by
  have hJ : IsCStar ℝ C(J, A) := isCStar_continuousMap J hA
  rw [isPos_iff_pos hJ]
  have hfsa : star f = f := by
    ext s
    exact (hf s).star_eq
  refine pos_of_isUnit (isSelfAdjoint_inr hfsa) fun c hc => ?_
  rw [algebraMap_add_inr_eq hc.ne']
  refine ((isUnit_iff_ne_zero.mpr hc.ne').map _).mul ?_
  refine isUnit_one_add_inr_continuousMap (c⁻¹ • f) fun s => ?_
  have hu := ((isPos_iff_pos hA).mp (hf s)).isUnit_algebraMap_add hc
  rw [algebraMap_add_inr_eq hc.ne'] at hu
  exact ((Algebra.commute_algebraMap_left c _).isUnit_mul_iff.mp hu).2

end Real

end Bost.KK.RealCStar
