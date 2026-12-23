module

public import Bost.Analytic.C0CoefficientTensor
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.CStarAlgebra.Unitization
public import Mathlib.Analysis.CStarAlgebra.Hom
public import Mathlib.Analysis.Normed.Operator.Extend
public import Mathlib.Topology.PartitionOfUnity
public import Mathlib.LinearAlgebra.TensorProduct.Finiteness

@[expose] public section

noncomputable section
open Set Filter Topology
open scoped ZeroAtInfty TensorProduct

namespace Bost.Asymptotic

open Analytic

section Conjugation

variable {Q : Type*} [NonUnitalCStarAlgebra Q]

theorem norm_sum_conjugate_le {ι : Type*} [Fintype ι] (s y : ι → Q) (hs : ∀ i, IsSelfAdjoint (s i))
    (hy : ∀ i, IsSelfAdjoint (y i)) {M : ℝ} (hM : 0 ≤ M) (hyM : ∀ i, ‖y i‖ ≤ M)
    (hsum : ‖∑ i, s i * s i‖ ≤ 1) : ‖∑ i, s i * y i * s i‖ ≤ M := by
  let : PartialOrder (Unitization ℂ Q) := CStarAlgebra.spectralOrder _
  let : StarOrderedRing (Unitization ℂ Q) := CStarAlgebra.spectralOrderedRing _
  let S : ι → Unitization ℂ Q := fun i => (s i : Unitization ℂ Q)
  let Y : ι → Unitization ℂ Q := fun i => (y i : Unitization ℂ Q)
  have hS (i : ι) : IsSelfAdjoint (S i) := (hs i).inr ℂ
  have hY (i : ι) : IsSelfAdjoint (Y i) := (hy i).inr ℂ
  have hYM (i : ι) : ‖Y i‖ ≤ M := (Unitization.norm_inr (𝕜 := ℂ) (y i)).trans_le (hyM i)
  have hQ : (((∑ i, s i * y i * s i : Q)) : Unitization ℂ Q) = ∑ i, S i * Y i * S i := by
    change Unitization.inrNonUnitalStarAlgHom ℂ Q (∑ i, s i * y i * s i) = _
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_mul, map_mul]; rfl
  have hP : (((∑ i, s i * s i : Q)) : Unitization ℂ Q) = ∑ i, S i * S i := by
    change Unitization.inrNonUnitalStarAlgHom ℂ Q (∑ i, s i * s i) = _
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_mul]; rfl
  have hPsa : IsSelfAdjoint (∑ i, S i * S i) :=
    isSelfAdjoint_sum _ fun i _ => by
      change star (S i * S i) = S i * S i
      rw [star_mul, (hS i).star_eq]
  have hPle : (∑ i, S i * S i) ≤ 1 := by
    have h := hPsa.le_algebraMap_norm_self
    have hn : ‖∑ i, S i * S i‖ ≤ 1 := by
      rw [← hP, Unitization.norm_inr]
      exact hsum
    exact h.trans (by
      have := algebraMap_mono (Unitization ℂ Q) hn
      simpa only [map_one] using this)
  have hMP : M • (∑ i, S i * S i) ≤ algebraMap ℝ (Unitization ℂ Q) M := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact smul_le_smul_of_nonneg_left hPle hM
  have hterm (i : ι) : S i * Y i * S i ≤ M • (S i * S i) := by
    have hle : Y i ≤ algebraMap ℝ (Unitization ℂ Q) M :=
      (hY i).le_algebraMap_norm_self.trans (algebraMap_mono _ (hYM i))
    have h := star_left_conjugate_le_conjugate hle (S i)
    rw [(hS i).star_eq] at h
    refine h.trans_eq ?_
    rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, smul_mul_assoc]
  have hterm' (i : ι) : -(M • (S i * S i)) ≤ S i * Y i * S i := by
    have hle : -(algebraMap ℝ (Unitization ℂ Q) M) ≤ Y i :=
      (neg_le_neg (algebraMap_mono _ (hYM i))).trans (hY i).neg_algebraMap_norm_le_self
    have h := star_left_conjugate_le_conjugate hle (S i)
    rw [(hS i).star_eq] at h
    refine le_of_eq_of_le ?_ h
    rw [Algebra.algebraMap_eq_smul_one, mul_neg, neg_mul, mul_smul_comm, mul_one, smul_mul_assoc]
  have hTsa : IsSelfAdjoint (∑ i, S i * Y i * S i) :=
    isSelfAdjoint_sum _ fun i _ => by
      have := (hY i).conjugate (S i)
      rwa [(hS i).star_eq] at this
  have hup : (∑ i, S i * Y i * S i) ≤ algebraMap ℝ (Unitization ℂ Q) M := by
    refine (Finset.sum_le_sum fun i _ => hterm i).trans ?_
    rwa [← Finset.smul_sum]
  have hlow : -(algebraMap ℝ (Unitization ℂ Q) M) ≤ ∑ i, S i * Y i * S i := by
    refine (neg_le_neg hMP).trans ?_
    rw [Finset.smul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun i _ => hterm' i
  rw [← Unitization.norm_inr (𝕜 := ℂ), hQ]
  refine (IsSelfAdjoint.norm_le_max_of_le_of_le hlow hup hTsa).trans ?_
  rw [norm_neg, max_self, norm_algebraMap', Real.norm_of_nonneg hM]

end Conjugation

section Partition

variable {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]

theorem exists_partition_approximation {ι : Type*} [Fintype ι] (f : ι → C₀(X, ℂ)) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ (n : ℕ) (x : Fin n → X) (g : Fin n → X → ℝ), (∀ k, Continuous (g k)) ∧
      (∀ k, HasCompactSupport (g k)) ∧ (∀ k y, 0 ≤ g k y) ∧ (∀ y, ∑ k, g k y ≤ 1) ∧
      ∀ i y, ‖f i y - ∑ k, (g k y : ℂ) * f i (x k)‖ ≤ 2 * δ := by
  classical
  let K : Set X := ⋃ i, {y | δ ≤ ‖f i y‖}
  have hK : IsCompact K := by
    refine isCompact_iUnion fun i => ?_
    have h : {y : X | ‖f i y‖ < δ} ∈ cocompact X := by
      change ∀ᶠ y in cocompact X, ‖f i y‖ < δ
      simpa only [dist_zero_right] using
        Metric.tendsto_nhds.mp (zero_at_infty (f i)) δ hδ
    obtain ⟨L, hL, hsub⟩ := mem_cocompact.mp h
    refine hL.of_isClosed_subset (isClosed_le continuous_const (f i).continuous.norm) fun y hy => ?_
    by_contra hyL
    exact not_lt.mpr (show δ ≤ ‖f i y‖ from hy) (hsub hyL)
  let U : X → Set X := fun z => ⋂ i, {y | ‖f i y - f i z‖ < δ}
  have hU (z : X) : IsOpen (U z) :=
    isOpen_iInter_of_finite fun i =>
      isOpen_lt (((f i).continuous.sub continuous_const).norm) continuous_const
  have hzU (z : X) : z ∈ U z := mem_iInter.mpr fun i => by
    change ‖f i z - f i z‖ < δ
    rwa [sub_self, norm_zero]
  obtain ⟨T, hT⟩ := hK.elim_finite_subcover U hU fun y _ => mem_iUnion.mpr ⟨y, hzU y⟩
  let x : Fin T.card → X := fun k => (T.equivFin.symm k : X)
  have hcover : K ⊆ ⋃ k, U (x k) := by
    refine hT.trans (iUnion₂_subset fun z hz => ?_)
    have he : x (T.equivFin ⟨z, hz⟩) = z := by simp only [x, Equiv.symm_apply_apply]
    exact subset_iUnion_of_subset (T.equivFin ⟨z, hz⟩) (by rw [he])
  obtain ⟨p, hsupp, hone, hrange, hcompact⟩ :=
    exists_continuous_sum_one_of_isOpen_isCompact (fun k => hU (x k)) hK hcover
  let S : X → ℝ := fun y => ∑ k, p k y
  have hS : Continuous S := continuous_finsetSum _ fun k _ => (p k).continuous
  let m : X → ℝ := fun y => max 1 (S y)
  have hm (y : X) : 0 < m y := zero_lt_one.trans_le (le_max_left _ _)
  have hmc : Continuous m := continuous_const.max hS
  let g : Fin T.card → X → ℝ := fun k y => p k y / m y
  have hg0 (k : Fin T.card) (y : X) : 0 ≤ g k y := div_nonneg (hrange k y).1 (hm y).le
  have hgs (y : X) : ∑ k, g k y = S y / m y := by simp only [g, S, Finset.sum_div]
  have hg1 (y : X) : ∑ k, g k y ≤ 1 := by
    rw [hgs]
    exact (div_le_one (hm y)).mpr (le_max_right _ _)
  refine ⟨T.card, x, g, fun k => (p k).continuous.div hmc fun y => (hm y).ne',
    fun k => ?_, hg0, hg1, fun i y => ?_⟩
  · refine (hcompact k).mono fun y hy => ?_
    simp only [Function.mem_support, g] at hy ⊢
    exact fun h => hy (by rw [h, zero_div])
  · have hsplit : f i y - ∑ k, (g k y : ℂ) * f i (x k) =
        ((1 - ∑ k, g k y : ℝ) : ℂ) * f i y + ∑ k, (g k y : ℂ) * (f i y - f i (x k)) := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
      push_cast
      ring
    rw [hsplit, two_mul]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · by_cases hy : y ∈ K
      · have h1 : S y = 1 := by
          have h := hone hy
          simpa only [Finset.sum_apply, Pi.one_apply] using h
        have h2 : ∑ k, g k y = 1 := by
          rw [hgs, h1]
          simp only [m, h1, max_self, div_one]
        rw [h2, sub_self, Complex.ofReal_zero, zero_mul, norm_zero]
        exact hδ.le
      · have hfy : ‖f i y‖ < δ := not_le.mp fun h => hy (mem_iUnion.mpr ⟨i, h⟩)
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr (hg1 y))]
        refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans hfy.le
        exact sub_le_self _ (Finset.sum_nonneg fun k _ => hg0 k y)
    · refine (norm_sum_le _ _).trans ?_
      have h (k : Fin T.card) : ‖(g k y : ℂ) * (f i y - f i (x k))‖ ≤ g k y * δ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hg0 k y)]
        by_cases hk : g k y = 0
        · rw [hk, zero_mul, zero_mul]
        have hpk : p k y ≠ 0 := fun h => hk (by simp only [g, h, zero_div])
        have hyU : y ∈ U (x k) := hsupp k (subset_tsupport _ hpk)
        exact mul_le_mul_of_nonneg_left (mem_iInter.mp hyU i).le (hg0 k y)
      refine (Finset.sum_le_sum fun k _ => h k).trans ?_
      rw [← Finset.sum_mul]
      exact mul_le_of_le_one_left hδ.le (hg1 y)

end Partition

section Lift

variable {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  {A Q : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra Q]
  (ρ : C₀(X, ℂ) →⋆ₙₐ[ℂ] Q) (π : A →⋆ₙₐ[ℂ] Q) (hc : ∀ f a, ρ f * π a = π a * ρ f)

include hc in
theorem norm_sum_le_of_isSelfAdjoint {ι : Type*} [Fintype ι] (f : ι → C₀(X, ℂ)) (a : ι → A)
    (z : C₀(X, A)) (hz : ∀ y, z y = ∑ i, f i y • a i) (hsa : ∀ y, IsSelfAdjoint (z y)) :
    ‖∑ i, ρ (f i) * π (a i)‖ ≤ ‖z‖ := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hN : 0 < 2 * (∑ i, ‖a i‖) + 1 := by
    have : 0 ≤ ∑ i, ‖a i‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    linarith
  let δ := ε / (2 * (∑ i, ‖a i‖) + 1)
  have hδ : 0 < δ := div_pos hε hN
  obtain ⟨n, x, g, hgc, hgs, hg0, hg1, happ⟩ := exists_partition_approximation f hδ
  have hsqrt (k : Fin n) : HasCompactSupport fun y => (Real.sqrt (g k y) : ℂ) :=
    (hgs k).comp_left (g := fun r : ℝ => (Real.sqrt r : ℂ)) (by simp)
  let r : Fin n → C₀(X, ℂ) := fun k =>
    ⟨⟨fun y => (Real.sqrt (g k y) : ℂ), Complex.continuous_ofReal.comp (hgc k).sqrt⟩,
      (hsqrt k).is_zero_at_infty⟩
  have hr (k : Fin n) : IsSelfAdjoint (r k) :=
    ZeroAtInftyContinuousMap.ext fun y => Complex.conj_ofReal _
  have hrr (k : Fin n) (y : X) : r k y * r k y = (g k y : ℂ) := by
    change (Real.sqrt (g k y) : ℂ) * (Real.sqrt (g k y) : ℂ) = _
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hg0 k y)]
  let b : Fin n → A := fun k => z (x k)
  let e : ι → C₀(X, ℂ) := fun i => f i - ∑ k, f i (x k) • (r k * r k)
  have he (i : ι) : ‖e i‖ ≤ 2 * δ := by
    rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
    refine (BoundedContinuousFunction.norm_le (by positivity)).mpr fun y => ?_
    have hv : e i y = f i y - ∑ k, (g k y : ℂ) * f i (x k) := by
      have hs (s : Finset (Fin n)) : (∑ k ∈ s, f i (x k) • (r k * r k)) y =
          ∑ k ∈ s, f i (x k) * (r k y * r k y) := by
        induction s using Finset.cons_induction with
        | empty => rfl
        | cons k s hk ih =>
          rw [Finset.sum_cons, Finset.sum_cons, ZeroAtInftyContinuousMap.add_apply, ih]
          rfl
      change f i y - (∑ k, f i (x k) • (r k * r k)) y = _
      rw [hs]
      exact congrArg (f i y - ·) (Finset.sum_congr rfl fun k _ => by rw [hrr, mul_comm])
    change ‖e i y‖ ≤ 2 * δ
    rw [hv]
    exact happ i y
  have hdiff : (∑ i, ρ (f i) * π (a i)) - ∑ k, ρ (r k) * π (b k) * ρ (r k) =
      ∑ i, ρ (e i) * π (a i) := by
    have hk (k : Fin n) : ρ (r k) * π (b k) * ρ (r k) =
        ∑ i, (f i (x k) • (ρ (r k) * ρ (r k))) * π (a i) := by
      rw [mul_assoc, ← hc, ← mul_assoc]
      change ρ (r k) * ρ (r k) * π (z (x k)) = _
      rw [hz, map_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [map_smul, mul_smul_comm, smul_mul_assoc]
    simp only [hk, e, map_sub, map_sum, map_smul, map_mul, sub_mul, Finset.sum_mul,
      Finset.sum_sub_distrib]
    rw [Finset.sum_comm]
  have h1 : ‖∑ i, ρ (e i) * π (a i)‖ ≤ 2 * δ * ∑ i, ‖a i‖ := by
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (norm_mul_le _ _).trans (mul_le_mul ?_ (NonUnitalStarAlgHom.norm_apply_le π (a i))
      (norm_nonneg _) (by positivity))
    exact (NonUnitalStarAlgHom.norm_apply_le ρ (e i)).trans (he i)
  have h2 : ‖∑ k, ρ (r k) * π (b k) * ρ (r k)‖ ≤ ‖z‖ := by
    refine norm_sum_conjugate_le _ _ (fun k => (hr k).map ρ) (fun k => (hsa (x k)).map π)
      (norm_nonneg z) (fun k => ?_) ?_
    · refine (NonUnitalStarAlgHom.norm_apply_le π (b k)).trans ?_
      rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
      exact z.toBCF.norm_coe_le_norm (x k)
    · have he' : (∑ k, ρ (r k) * ρ (r k)) = ρ (∑ k, r k * r k) := by
        rw [map_sum]
        exact Finset.sum_congr rfl fun k _ => (map_mul ρ _ _).symm
      rw [he']
      refine (NonUnitalStarAlgHom.norm_apply_le ρ _).trans ?_
      rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
      refine (BoundedContinuousFunction.norm_le zero_le_one).mpr fun y => ?_
      have hs (s : Finset (Fin n)) : (∑ k ∈ s, r k * r k) y = ((∑ k ∈ s, g k y : ℝ) : ℂ) := by
        induction s using Finset.cons_induction with
        | empty => simp
        | cons k s hk ih =>
          rw [Finset.sum_cons, Finset.sum_cons, ZeroAtInftyContinuousMap.add_apply, ih,
            Complex.ofReal_add]
          exact congrArg (· + _) (hrr k y)
      change ‖(∑ k, r k * r k) y‖ ≤ 1
      rw [hs, Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun k _ => hg0 k y)]
      exact hg1 y
  have h3 : 2 * δ * ∑ i, ‖a i‖ ≤ ε := by
    have h : δ * (2 * (∑ i, ‖a i‖) + 1) = ε := div_mul_cancel₀ ε hN.ne'
    nlinarith [hδ.le]
  have h4 := norm_le_norm_sub_add (∑ i, ρ (f i) * π (a i)) (∑ k, ρ (r k) * π (b k) * ρ (r k))
  rw [hdiff] at h4
  linarith

def c0Product : C₀(X, ℂ) ⊗[ℂ] A →ₗ[ℂ] Q :=
  TensorProduct.lift (LinearMap.mk₂ ℂ (fun f a => ρ f * π a)
    (fun f g a => by rw [map_add, add_mul]) (fun c f a => by rw [map_smul, smul_mul_assoc])
    (fun f a b => by rw [map_add, mul_add]) (fun c f a => by rw [map_smul, mul_smul_comm]))

omit [T2Space X] [LocallyCompactSpace X] in
@[simp] theorem c0Product_tmul (f : C₀(X, ℂ)) (a : A) : c0Product ρ π (f ⊗ₜ[ℂ] a) = ρ f * π a :=
  rfl

include hc in
theorem norm_c0Product_le (w : C₀(X, ℂ) ⊗[ℂ] A) :
    ‖c0Product ρ π w‖ ≤ ‖c0CoefficientTensor (𝕜 := ℂ) w‖ := by
  obtain ⟨S, rfl⟩ := TensorProduct.exists_finset w
  let f : S → C₀(X, ℂ) := fun i => i.1.1
  let a : S → A := fun i => i.1.2
  have hw : (∑ i ∈ S, i.1 ⊗ₜ[ℂ] i.2) = ∑ i : S, f i ⊗ₜ[ℂ] a i :=
    (Finset.sum_coe_sort S fun i => i.1 ⊗ₜ[ℂ] i.2).symm
  rw [hw]
  let z : C₀(X, A) := c0CoefficientTensor (𝕜 := ℂ) (∑ i : S, f i ⊗ₜ[ℂ] a i)
  have hsum (y : X) : z y = ∑ i : S, f i y • a i := by
    have h (s : Finset S) : c0CoefficientTensor (𝕜 := ℂ) (∑ i ∈ s, f i ⊗ₜ[ℂ] a i) y =
        ∑ i ∈ s, f i y • a i := by
      induction s using Finset.cons_induction with
      | empty => simp
      | cons i s hi ih =>
        rw [Finset.sum_cons, Finset.sum_cons, map_add, ZeroAtInftyContinuousMap.add_apply, ih,
          c0CoefficientTensor_tmul, scalarCoefficientSection_apply]
    exact h Finset.univ
  have hL : c0Product ρ π (∑ i : S, f i ⊗ₜ[ℂ] a i) = ∑ i : S, ρ (f i) * π (a i) := by
    rw [map_sum]
    rfl
  rw [hL]
  change ‖∑ i : S, ρ (f i) * π (a i)‖ ≤ ‖z‖
  have hT : star (∑ i : S, ρ (f i) * π (a i)) * (∑ i : S, ρ (f i) * π (a i)) =
      ∑ p : S × S, ρ (star (f p.1) * f p.2) * π (star (a p.1) * a p.2) := by
    rw [star_sum, Fintype.sum_mul_sum, ← Fintype.sum_prod_type']
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [star_mul, ← map_star, ← map_star, ← hc, map_mul, map_mul, mul_assoc, mul_assoc]
    congr 1
    rw [← mul_assoc, ← hc, mul_assoc]
  have hz (y : X) : (star z * z) y =
      ∑ p : S × S, (star (f p.1) * f p.2) y • (star (a p.1) * a p.2) := by
    change star (z y) * z y = _
    rw [hsum, star_sum, Fintype.sum_mul_sum, ← Fintype.sum_prod_type']
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [star_smul, smul_mul_smul_comm]
    rfl
  have h := norm_sum_le_of_isSelfAdjoint ρ π hc (fun p : S × S => star (f p.1) * f p.2)
    (fun p => star (a p.1) * a p.2) (star z * z) hz (fun y => IsSelfAdjoint.star_mul_self (z y))
  rw [← hT, CStarRing.norm_star_mul_self, CStarRing.norm_star_mul_self] at h
  exact (mul_self_le_mul_self_iff (norm_nonneg _) (norm_nonneg _)).mpr h

def c0LiftCLM : C₀(X, A) →L[ℂ] Q :=
  LinearMap.extendOfNorm (E := C₀(X, ℂ) ⊗[ℂ] A) (Eₗ := C₀(X, A)) (F := Q) (σ₁₂ := RingHom.id ℂ)
    (c0Product ρ π) (c0CoefficientTensor (𝕜 := ℂ) (X := X) (V := A))

include hc in
theorem c0LiftCLM_tensor (w : C₀(X, ℂ) ⊗[ℂ] A) :
    c0LiftCLM ρ π (c0CoefficientTensor (𝕜 := ℂ) w) = c0Product ρ π w :=
  LinearMap.extendOfNorm_eq (denseRange_c0CoefficientTensor (𝕜 := ℂ))
    ⟨1, fun w => (norm_c0Product_le ρ π hc w).trans_eq (one_mul _).symm⟩ w

include hc in
theorem c0LiftCLM_mul (u v : C₀(X, A)) :
    c0LiftCLM ρ π (u * v) = c0LiftCLM ρ π u * c0LiftCLM ρ π v := by
  have hd := denseRange_c0CoefficientTensor (𝕜 := ℂ) (X := X) (V := A)
  refine hd.induction_on₂ (p := fun u v => c0LiftCLM ρ π (u * v) = c0LiftCLM ρ π u * c0LiftCLM ρ π v)
    (isClosed_eq (by fun_prop) (by fun_prop)) (fun w w' => ?_) u v
  induction w using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, add_mul, hx, hy]
  | tmul f a =>
    induction w' using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, mul_add, hx, hy]
    | tmul g b =>
      have h : c0CoefficientTensor (𝕜 := ℂ) (f ⊗ₜ[ℂ] a) * c0CoefficientTensor (𝕜 := ℂ) (g ⊗ₜ[ℂ] b) =
          c0CoefficientTensor (𝕜 := ℂ) ((f * g) ⊗ₜ[ℂ] (a * b)) := by
        simp only [c0CoefficientTensor_tmul]
        refine ZeroAtInftyContinuousMap.ext fun y => ?_
        change (f y • a) * (g y • b) = (f y * g y) • (a * b)
        rw [smul_mul_smul_comm]
      rw [h]
      simp only [c0LiftCLM_tensor ρ π hc, c0Product_tmul, map_mul]
      rw [mul_assoc (ρ f), mul_assoc (ρ f), ← mul_assoc (ρ g), hc g a, mul_assoc (π a)]

include hc in
theorem c0LiftCLM_star (u : C₀(X, A)) : c0LiftCLM ρ π (star u) = star (c0LiftCLM ρ π u) := by
  refine (denseRange_c0CoefficientTensor (𝕜 := ℂ) (X := X) (V := A)).induction_on
    (p := fun u => c0LiftCLM ρ π (star u) = star (c0LiftCLM ρ π u)) u
    (isClosed_eq (by fun_prop) (by fun_prop)) fun w => ?_
  induction w using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, star_add, hx, hy]
  | tmul f a =>
    have h : star (c0CoefficientTensor (𝕜 := ℂ) (f ⊗ₜ[ℂ] a)) =
        c0CoefficientTensor (𝕜 := ℂ) (star f ⊗ₜ[ℂ] star a) := by
      simp only [c0CoefficientTensor_tmul]
      refine ZeroAtInftyContinuousMap.ext fun y => ?_
      change star (f y • a) = star (f y) • star a
      rw [star_smul]
    rw [h]
    simp only [c0LiftCLM_tensor ρ π hc, c0Product_tmul, map_star, star_mul]
    rw [← map_star, ← map_star, hc]

def c0Lift : C₀(X, A) →⋆ₙₐ[ℂ] Q where
  toFun := c0LiftCLM ρ π
  map_smul' c u := map_smul (c0LiftCLM ρ π) c u
  map_zero' := map_zero (c0LiftCLM ρ π)
  map_add' u v := map_add (c0LiftCLM ρ π) u v
  map_mul' := c0LiftCLM_mul ρ π hc
  map_star' := c0LiftCLM_star ρ π hc

theorem c0Lift_scalarCoefficientSection (f : C₀(X, ℂ)) (a : A) :
    c0Lift ρ π hc (scalarCoefficientSection f a) = ρ f * π a := by
  rw [← c0CoefficientTensor_tmul (𝕜 := ℂ)]
  exact c0LiftCLM_tensor ρ π hc (f ⊗ₜ[ℂ] a)

end Lift

end Bost.Asymptotic
