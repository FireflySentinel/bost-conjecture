module

public import Bost.Statement.Transfer
public import Bost.IdemFix
public import Bost.LocallyCompact.HaarPropagation
public import Bost.LocallyCompact.HaarPositionDistance

@[expose] public section

noncomputable section
open MeasureTheory MeasureTheory.Measure WithLp Filter Topology Bost.Analytic
open scoped Matrix.Norms.Operator

namespace Bost.Finite

open Bost.LocallyCompact Bost.Statement

theorem binomialCoefficient_mul (k : ℕ) :
    binomialCoefficient k * (-4 : ℂ)^k = (k.centralBinom : ℂ) := by
  induction k with
  | zero => simp [binomialCoefficient]
  | succ k ih =>
    have hk : ((k:ℂ)+1) ≠ 0 := by exact_mod_cast k.succ_ne_zero
    have h : (((k+1).centralBinom : ℕ) : ℂ) = 2*(2*k+1)*(k.centralBinom : ℂ)/(k+1) := by
      rw [eq_div_iff hk]
      have h' := Nat.succ_mul_centralBinom_succ k
      have h'' : ((k+1 : ℕ) : ℂ) * ((k+1).centralBinom : ℂ) = 2*(2*k+1)*(k.centralBinom : ℂ) := by
        exact_mod_cast h'
      push_cast at h''
      linear_combination h''
    rw [h, ← ih]
    simp only [binomialCoefficient, Finset.prod_range_succ, pow_succ]
    field_simp
    ring

theorem centralBinom_eq_tc (k : ℕ) :
    (k.centralBinom : ℂ) = (if k = 0 then 1 else 0) + 2*(tc k : ℂ) := by
  cases k with
  | zero => simp
  | succ k =>
    have h := two_mul_tc_succ k
    simp only [Nat.succ_ne_zero, ite_false, zero_add]
    exact_mod_cast h.symm

section General

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

omit [CompleteSpace A] in
theorem correction_term (v : A) (k : ℕ) :
    binomialCoefficient k • ((4 : ℂ) • (v*v-v))^k =
      (if k = 0 then (1:A) else 0)+(2:ℂ) • (tc k • (v-v*v)^k) := by
  have e1 : (4 : ℂ) • (v*v-v) = (-4 : ℂ) • (v-v*v) := by
    rw [neg_smul, ← smul_neg, neg_sub]
  rw [e1, smul_pow, smul_smul, binomialCoefficient_mul, centralBinom_eq_tc, add_smul]
  congr 1
  · split_ifs with hk
    · subst hk; simp
    · simp
  · rw [← Nat.cast_smul_eq_nsmul ℂ (tc k), smul_smul]

theorem correction_sum {v : A} (h : 4*‖v-v*v‖ < 1) :
    ∑' k, binomialCoefficient k • ((4 : ℂ) • (v*v-v))^k = 1+(2:ℂ) • hT (v-v*v) := by
  have hs1 : Summable fun k : ℕ => if k = 0 then (1:A) else 0 :=
    summable_of_ne_finset_zero (s := {0}) fun k hk => ite_eq_right (by simpa using hk)
  have hs2 : Summable fun k : ℕ => tc k • (v-v*v)^k := (summable_norm_tc h).of_norm
  rw [tsum_congr (correction_term v), hs1.tsum_add (hs2.const_smul (2:ℂ)), hs2.tsum_const_smul,
    tsum_ite_eq]
  rfl

theorem correction_eq_idemFix {v : A} (h : 4*‖v-v*v‖ < 1) :
    (1/2 : ℂ) • (1:A) + (v-(1/2 : ℂ) • (1:A)) *
      ∑' k, binomialCoefficient k • ((4 : ℂ) • (v*v-v))^k = idemFix v := by
  rw [correction_sum h, idemFix]
  have e2 : (2:ℂ) • (v-(1/2 : ℂ) • (1:A)) = v+v-1 := by
    rw [smul_sub, smul_smul, two_smul]
    norm_num
  rw [mul_add, mul_one, mul_smul_comm, ← smul_mul_assoc, e2]
  abel

end General

section Haar

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [NonUnitalNormedRing A] [NormedSpace ℂ A] [NormedSpace ℝ A] [IsScalarTower ℝ ℂ A]
  [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
  [CompleteSpace A]
  {α : IsometricAction ℂ G A} [α.StronglyContinuous] {μ : Measure G} [IsMulLeftInvariant μ]
  [SFinite μ] {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem idempotentCorrection_eq {v : Matrix ι ι (TransferAlgebra α μ)} (h : 4*‖v-v*v‖ < 1) :
    idempotentCorrection v = idemFix v :=
  correction_eq_idemFix h

theorem matrixNorm_le (v : Matrix ι ι (TransferAlgebra α μ)) : matrixNorm v ≤ ‖v‖ := by
  refine Real.iSup_le (fun i => ?_) (norm_nonneg _)
  rw [Matrix.linfty_opNorm_def]
  have h := Finset.le_sup (f := fun i => ∑ j, ‖v i j‖₊) (Finset.mem_univ i)
  have h' : ((∑ j, ‖v i j‖₊ : NNReal) : ℝ) ≤
      ((Finset.univ.sup fun i => ∑ j, ‖v i j‖₊ : NNReal) : ℝ) := NNReal.coe_le_coe.mpr h
  simpa [NNReal.coe_sum] using h'

theorem defect_le (v : Matrix ι ι (TransferAlgebra α μ)) : defect v ≤ ‖v-v*v‖ := by
  refine (matrixNorm_le _).trans (le_of_eq ?_)
  rw [← norm_neg, neg_sub]

end Haar

section Positions

variable {X : Type*}

def toFinsupp (p : ProbabilityPosition X) : X →₀ ℝ := Finsupp.ofSupportFinite p p.finite_support

theorem isProbability_toFinsupp (p : ProbabilityPosition X) : IsProbability (toFinsupp p) := by
  refine ⟨fun x => (show EFin X from p).property.1 x, ?_⟩
  rw [Finsupp.sum]
  have h := (show EFin X from p).property.2.2
  rw [← h]
  refine (finsum_eq_sum_of_support_subset _ ?_).symm
  intro x hx
  simpa [toFinsupp, Finsupp.ofSupportFinite_coe] using hx

theorem card_support_toFinsupp (p : ProbabilityPosition X) :
    (toFinsupp p).support.card = (Function.support p).ncard := by
  rw [Set.ncard_eq_toFinset_card _ p.finite_support]
  congr 1

theorem distL1_toFinsupp (p q : ProbabilityPosition X) :
    distL1 (toFinsupp p) (toFinsupp q) = dist p q := by
  change _ = ∑ᶠ x, |p x-q x|
  rw [distL1, Finsupp.sum]
  refine (finsum_eq_sum_of_support_subset _ ?_).symm
  intro x hx
  simp only [Function.mem_support, ne_eq, abs_eq_zero] at hx
  simpa [toFinsupp, Finsupp.ofSupportFinite_coe, sub_eq_zero] using hx

theorem translate_toFinsupp {G : Type*} [Group G] [MulAction G X] (g : G)
    (p : ProbabilityPosition X) : translate g (toFinsupp p) = toFinsupp (g • p) := by
  ext x
  have h := Finsupp.mapDomain_apply_of_injective (MulAction.injective g) (toFinsupp p) (g⁻¹ • x)
  rw [smul_inv_smul] at h
  rw [Statement.translate, h]
  rfl

end Positions

section Propagation

variable {G A X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [NonUnitalNormedRing A] [NormedSpace ℂ A] [NormedSpace ℝ A] [IsScalarTower ℝ ℂ A]
  [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
  [CompleteSpace A]
  {α : IsometricAction ℂ G A} [α.StronglyContinuous] {μ : Measure G} [IsMulLeftInvariant μ]
  [SFinite μ] {ι : Type*} [Fintype ι] [DecidableEq ι] [MulAction G X]

omit [Fintype ι] [DecidableEq ι] in
theorem propagates_toFinsupp {z : ι → ProbabilityPosition X} {r : ℝ}
    {v : Matrix ι ι (TransferAlgebra α μ)} (h : HaarCrossedProduct.Propagates z r v) :
    Statement.Propagates (fun i => toFinsupp (z i)) r v := by
  intro i j
  obtain ⟨h1, h2⟩ := h i j
  refine ⟨fun hne => ?_, ?_⟩
  · rw [distL1_toFinsupp]
    exact h1.resolve_left hne
  · filter_upwards [h2] with g hg hne
    rw [translate_toFinsupp, distL1_toFinsupp]
    by_contra hc
    exact hne (hg hc)

omit [Fintype ι] [DecidableEq ι] in
theorem propagation_le {z : ι → ProbabilityPosition X} {r : ℝ} (hr : 0 ≤ r)
    {v : Matrix ι ι (TransferAlgebra α μ)} (h : HaarCrossedProduct.Propagates z r v) :
    propagation (fun i => toFinsupp (z i)) v ≤ r :=
  csInf_le ⟨0, fun _ hs => hs.1⟩ ⟨hr, propagates_toFinsupp h⟩

omit [IsScalarTower ℝ ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [Fintype ι] [DecidableEq ι] in
theorem propagation_nonneg (z : ι → X →₀ ℝ) (v : Matrix ι ι (TransferAlgebra α μ)) :
    0 ≤ propagation z v :=
  Real.sInf_nonneg fun _ hs => hs.1

end Propagation

end Bost.Finite
