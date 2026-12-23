module

public import Bost.Finite.Lemma
public import Bost.Finite.Near
public import Bost.Finite.Assembly
public import Bost.Finite.Classes

@[expose] public section

noncomputable section
open Set Function Filter MeasureTheory MeasureTheory.Measure MeasureTheory.VectorMeasure WithLp
  Bost.Analytic
open scoped ENNReal NNReal Topology Matrix.Norms.Operator

namespace Bost.Finite

open Bost.LocallyCompact Bost.LocallyCompact.HaarCrossedProduct
  Bost.LocallyCompact.VectorKernelSampling Bost.Statement

local notation "I" => Set.Icc (0:ℝ) 1

theorem SampleBounds.mono {B : Type*} [NormedRing B] {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {e f : Matrix ι ι B} {R S : C(I, Matrix ι ι B)} {J : Matrix ι κ B}
    {Cr B' : Matrix κ ι B} {p : Matrix κ κ B} {M M' δ δ' : ℝ}
    (h : SampleBounds e f R S J Cr B' p M δ) (hM : M ≤ M') (hδ : δ ≤ δ') :
    SampleBounds e f R S J Cr B' p M' δ' :=
  { h with
    normR := fun t => (h.normR t).trans hM
    normS := fun t => (h.normS t).trans hM
    comm := fun t => (h.comm t).trans hδ
    sq := fun t => (h.sq t).trans hδ
    flat := h.flat.trans hδ }

section Haar

variable {G A X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [NonUnitalNormedRing A] [NormedSpace ℂ A] [NormedSpace ℝ A] [IsScalarTower ℝ ℂ A]
  [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
  [CompleteSpace A]
  {α : IsometricAction ℂ G A} [α.StronglyContinuous] {μ : Measure G} [IsMulLeftInvariant μ]
  [SFinite μ] [TopologicalSpace X] [DiscreteTopology X] [MulAction G X] [ContinuousSMul G X]
  {κ : Type} [Fintype κ] [DecidableEq κ]

local instance : NormedAlgebra ℝ (TransferAlgebra α μ) := NormedAlgebra.restrictScalars ℝ ℂ _

local notation "𝒟" => Matrix κ κ (TransferAlgebra α μ)

theorem propagates_of_entries {ι Y : Type*} [Fintype ι] [DecidableEq ι] [PseudoMetricSpace Y]
    [MulAction G Y] [IsIsometricSMul G Y] {z : ι → Y}
    {M : Matrix ι ι (TransferAlgebra α μ)} (h : ∀ i j, M i j = 0 ∨ (M i j = 1 ∧ z i = z j)) :
    Propagates z 0 M := by
  intro i j
  rcases h i j with h0 | ⟨h1, hz⟩
  · rw [h0]
    have := (Propagates.one (α := α) (μ := μ) z) i i
    exact ⟨Or.inl (map_zero _), by simpa using supported_zero (α := α) (μ := μ) _⟩
  · rw [h1, ← hz]
    have := (Propagates.one (α := α) (μ := μ) z) i i
    rwa [Matrix.one_apply_eq] at this

theorem propagates_comp_parityProj {ι Y : Type*} [Fintype ι] [DecidableEq ι] [PseudoMetricSpace Y]
    [MulAction G Y] [IsIsometricSMul G Y] (z : ι → Y) (par : ι → ZMod 2) (k : ZMod 2) :
    Propagates (fun ia : ι × κ => z ia.1) 0
      (Matrix.comp ι ι κ κ (TransferAlgebra α μ) (parityProj (D := 𝒟) par k)) := by
  refine propagates_of_entries fun ia jb => ?_
  obtain ⟨i, a⟩ := ia
  obtain ⟨j, b⟩ := jb
  simp only [Matrix.comp_apply, parityProj]
  by_cases hij : i = j
  · subst hij
    rw [Matrix.diagonal_apply_eq]
    by_cases hk : par i = k
    · rw [ite_eq_left hk]
      by_cases hab : a = b
      · subst hab; right; exact ⟨Matrix.one_apply_eq a, rfl⟩
      · left; exact Matrix.one_apply_ne hab
    · rw [ite_eq_right hk]; left; rfl
  · rw [Matrix.diagonal_apply_ne _ hij]; left; rfl

structure KernelData (Ω : Type*) [MeasurableSpace Ω] [MulAction G Ω] (p : 𝒟) (M ε : ℝ≥0)
    (ρ r : ℝ) (m : ℕ) where
  R : I → BoundedRows Ω 𝒟 M
  S : I → BoundedRows Ω 𝒟 M
  E : Set Ω
  measurableSet_E : MeasurableSet E
  par : Ω → ZMod 2
  gradedR : ∀ t y A, MeasurableSet A → (∀ y' ∈ A, par y' ≠ par y) → (R t).rows y A = 0
  gradedS : ∀ t y A, MeasurableSet A → (∀ y' ∈ A, par y' = par y) → (S t).rows y A = 0
  comm : ∀ t y, ((R t).comp (S t)).rows y = ((S t).comp (R t)).rows y
  sq : ∀ t y, ((S t).comp (S t)).rows y =
    ((R t).comp (R t)).rows y-(((R t).comp (R t)).comp (R t)).rows y
  tailR : ∀ t y, ((R t).rows y).variation Eᶜ ≤ ε
  tailS : ∀ t y, ((S t).rows y).variation Eᶜ ≤ ε
  contR : ∀ y, Continuous fun t => (R t).toFiniteVariation y
  contS : ∀ y, Continuous fun t => (S t).toFiniteVariation y
  w : Ω → ℝ
  measurable_w : Measurable w
  w_nonneg : ∀ y, 0 ≤ w y
  w_le_one : ∀ y, w y ≤ 1
  w_par : ∀ y, w y ≠ 0 → par y = 0
  o : Ω
  o_mem : o ∈ E
  w_o : w o = 1
  startR : ∀ y, (R ⟨0, by norm_num⟩).rows y = w y • (R ⟨0, by norm_num⟩).rows o
  startS : ∀ y, (S ⟨0, by norm_num⟩).rows y = 0
  image : ∀ A, p*(R ⟨0, by norm_num⟩).rows o A = (R ⟨0, by norm_num⟩).rows o A
  integral : ∫ᵛ y, w y • (1:𝒟) ∂[rowMul; (R ⟨0, by norm_num⟩).rows o] = p
  q : Ω → ℝ
  π : Ω → ProbabilityPosition X
  q_inv : ∀ (g : G) y, q (g • y) = q y
  π_equiv : ∀ (g : G) y, π (g • y) = g • π y
  support : ∀ y, 0.70 < q y → (Function.support (π y)).ncard ≤ m
  cells : ∀ δ : ℝ≥0, 0 < δ → ∃ (k : ℕ) (P : CellPartition Ω E (Fin k)),
    (∀ j, ∀ y ∈ P.C j, par y = par (P.x j)) ∧ (∀ j, ∀ y ∈ P.C j, w y = w (P.x j)) ∧
    (∀ t j, ∀ y ∈ P.C j, ((R t).rows y-(R t).rows (P.x j)).variation univ ≤ δ) ∧
    (∀ t j, ∀ y ∈ P.C j, ((S t).rows y-(S t).rows (P.x j)).variation univ ≤ δ) ∧
    (∀ j, ∀ y ∈ P.C j, |q y-q (P.x j)| < 0.01) ∧
    (∀ j, ∀ y ∈ P.C j, √(ProbabilityPosition.squaredDistance (π y) (π (P.x j))) < r/4)
  discardR : ∀ y {k : ℕ} (C : Fin k → Set Ω) (F : Fin k → Set G) (hF : ∀ j, MeasurableSet (F j)),
    (∀ j, MeasurableSet (C j)) → Pairwise (Disjoint on C) →
    (∀ j, ∀ y' ∈ C j, ∀ g ∉ F j, Discard q π r y (g • y')) →
    ∑ j, ‖(R ⟨1, by norm_num⟩).rows y (C j)-blockCut (hF j) ((R ⟨1, by norm_num⟩).rows y (C j))‖ ≤ ρ
  discardS : ∀ y {k : ℕ} (C : Fin k → Set Ω) (F : Fin k → Set G) (hF : ∀ j, MeasurableSet (F j)),
    (∀ j, MeasurableSet (C j)) → Pairwise (Disjoint on C) →
    (∀ j, ∀ y' ∈ C j, ∀ g ∉ F j, Discard q π r y (g • y')) →
    ∑ j, ‖(S ⟨1, by norm_num⟩).rows y (C j)-blockCut (hF j) ((S ⟨1, by norm_num⟩).rows y (C j))‖ ≤ ρ

def label {Ω : Type*} (q : Ω → ℝ) (π : Ω → ProbabilityPosition X) (z₀ : ProbabilityPosition X)
    (y : Ω) : ProbabilityPosition X :=
  if 0.70 < q y then π y else z₀

theorem KernelData.exists_flat {Ω : Type*} [MeasurableSpace Ω] [MulAction G Ω] {p : 𝒟}
    {M ε : ℝ≥0} {ρ r : ℝ} {m : ℕ} (K : KernelData (X := X) Ω p M ε ρ r m) (hr : 0 < r)
    (hρ : 0 ≤ ρ) {δ : ℝ≥0} (hδ : 0 < δ) (z₀ : ProbabilityPosition X)
    (hz₀ : (Function.support z₀).ncard ≤ m) (hOne : ‖(1:𝒟)‖ ≤ 1) :
    ∃ (k : ℕ) (x : Fin k → Ω) (e f : Matrix (Fin k × κ) (Fin k × κ) (TransferAlgebra α μ))
      (R S : C(I, Matrix (Fin k × κ) (Fin k × κ) (TransferAlgebra α μ)))
      (J : Matrix (Fin k × κ) (Unit × κ) (TransferAlgebra α μ))
      (Cr B' : Matrix (Unit × κ) (Fin k × κ) (TransferAlgebra α μ)),
      f = Matrix.comp _ _ _ _ _ (parityProj (D := 𝒟) (K.par ∘ x) 1) ∧
      (∀ ia : Fin k × κ, (Function.support
        (label K.q K.π z₀ (x ia.1))).ncard ≤ m) ∧
      Propagates (fun ia : Fin k × κ => label K.q K.π z₀ (x ia.1)) 0 e ∧
      Propagates (fun ia : Fin k × κ => label K.q K.π z₀ (x ia.1)) 0 f ∧
      SampleBounds e f R S J Cr B' (Matrix.comp Unit Unit κ κ (TransferAlgebra α μ) (unitMatrix p))
        M (((2*M*ε+3*M^2*ε : ℝ≥0):ℝ)+2*(M:ℝ)*(δ:ℝ)+2*(M:ℝ)^2*(δ:ℝ)+ε) ∧
      ‖R ⟨1, by norm_num⟩-terminalCut (fun ia : Fin k × κ => K.q (x ia.1))
        (fun ia : Fin k × κ => label K.q K.π z₀ (x ia.1)) r
        (R ⟨1, by norm_num⟩)‖ ≤ ρ ∧
      ‖S ⟨1, by norm_num⟩-terminalCut (fun ia : Fin k × κ => K.q (x ia.1))
        (fun ia : Fin k × κ => label K.q K.π z₀ (x ia.1)) r
        (S ⟨1, by norm_num⟩)‖ ≤ ρ := by
  classical
  obtain ⟨k, P, hpar, hwc, hoR, hoS, hoq, hoπ⟩ := K.cells δ hδ
  have hoE : K.o ∈ ⋃ i, P.C i := by rw [P.cover]; exact K.o_mem
  obtain ⟨i0, hi0⟩ := Set.mem_iUnion.mp hoE
  have hwo : K.w (P.x i0) = 1 := (hwc i0 K.o hi0).symm.trans K.w_o
  have hβ : (((K.R ⟨0, by norm_num⟩).rows K.o).variation K.Eᶜ).toReal ≤
      ((2*M*ε+3*M^2*ε : ℝ≥0):ℝ)+2*(M:ℝ)*(δ:ℝ)+2*(M:ℝ)^2*(δ:ℝ)+ε := by
    have h := ENNReal.toReal_le_coe_of_le_coe (K.tailR ⟨0, by norm_num⟩ K.o)
    have : 0 ≤ ((2*M*ε+3*M^2*ε : ℝ≥0):ℝ)+2*(M:ℝ)*(δ:ℝ)+2*(M:ℝ)^2*(δ:ℝ) := by positivity
    linarith
  obtain ⟨rr, ss, hrr, hss, hSB⟩ := sampleBounds_of_partition K.R K.S K.measurableSet_E P K.par
    hpar K.gradedR K.gradedS K.comm K.sq K.tailR K.tailS hoR hoS (fun i => K.contR _)
    (fun i => K.contS _) K.w K.measurable_w K.w_nonneg K.w_le_one hwc K.w_par i0 hwo
    ((K.R ⟨0, by norm_num⟩).rows K.o) K.startR K.startS p K.image K.integral hOne hβ
    (le_add_of_nonneg_right (NNReal.coe_nonneg ε))
  let zl : Fin k → ProbabilityPosition X := fun i => label K.q K.π z₀ (P.x i)
  have hzl : ∀ i, 0.70 < K.q (P.x i) → zl i = K.π (P.x i) := fun i h => ite_eq_left h
  refine ⟨k, P.x, Matrix.comp _ _ _ _ _ (parityProj (D := 𝒟) (K.par ∘ P.x) 0),
    Matrix.comp _ _ _ _ _ (parityProj (D := 𝒟) (K.par ∘ P.x) 1), compPath rr, compPath ss,
    Matrix.comp _ _ _ _ _ (startJ (D := 𝒟) K.w P.x), Matrix.comp _ _ _ _ _ (startC (D := 𝒟) i0),
    Matrix.comp _ _ _ _ _ (startC (D := 𝒟) i0 * rr ⟨0, by norm_num⟩), rfl, fun ia => ?_,
    propagates_comp_parityProj zl _ 0, propagates_comp_parityProj zl _ 1, hSB.comp, ?_, ?_⟩
  · by_cases h : 0.70 < K.q (P.x ia.1)
    · rw [label, ite_eq_left h]; exact K.support _ h
    · rw [label, ite_eq_right h]; exact hz₀
  · have hN := norm_sub_terminalCut_le_of_discard (K.R ⟨1, by norm_num⟩) P.C P.x K.q K.π zl hzl hr
      K.q_inv K.π_equiv hoq hoπ hρ fun y F hF hprem => K.discardR y P.C F hF P.meas P.disj hprem
    have h1 : compPath rr ⟨1, by norm_num⟩ = Matrix.comp (Fin k) (Fin k) κ κ (TransferAlgebra α μ)
        (Matrix.of fun i j => (K.R ⟨1, by norm_num⟩).rows (P.x i) (P.C j)) := by
      change Matrix.comp _ _ _ _ _ (rr _) = _
      rw [hrr]
      rfl
    rw [h1]
    exact hN
  · have hN := norm_sub_terminalCut_le_of_discard (K.S ⟨1, by norm_num⟩) P.C P.x K.q K.π zl hzl hr
      K.q_inv K.π_equiv hoq hoπ hρ fun y F hF hprem => K.discardS y P.C F hF P.meas P.disj hprem
    have h1 : compPath ss ⟨1, by norm_num⟩ = Matrix.comp (Fin k) (Fin k) κ κ (TransferAlgebra α μ)
        (Matrix.of fun i j => (K.S ⟨1, by norm_num⟩).rows (P.x i) (P.C j)) := by
      change Matrix.comp _ _ _ _ _ (ss _) = _
      rw [hss]
      rfl
    rw [h1]
    exact hN

theorem SampleBounds.bf {B : Type*} [NormedRing B] {ι ν : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype ν] [DecidableEq ν] {e f : Matrix ι ι B} {R S : C(I, Matrix ι ι B)} {J : Matrix ι ν B}
    {Cr B' : Matrix ν ι B} {p : Matrix ν ν B} {M δ : ℝ} (h : SampleBounds e f R S J Cr B' p M δ) :
    correctInitial p J Cr B'*f = 0 := by
  rw [correctInitial, Matrix.add_mul, Matrix.mul_assoc, h.Bf, Matrix.mul_assoc, h.Cf,
    Matrix.mul_zero, Matrix.mul_zero, add_zero]

theorem norm_one_matrix_le : ‖(1:𝒟)‖ ≤ 1 := by
  apply Ell1.matrix_norm_le (by norm_num)
  intro i
  rw [Finset.sum_eq_single i]
  · rw [Matrix.one_apply, ite_eq_left rfl, WithLp.unitization_norm_def]
    change ‖(1:ℂ)‖+‖(0:HaarCrossedProduct α μ)‖ ≤ 1
    simp
  · intro j _ hj
    simp [Ne.symm hj]
  · simp

omit [DecidableEq κ] in
theorem unitMatrix_mul_self {p : 𝒟} (hp : p*p = p) :
    Matrix.comp Unit Unit κ κ (TransferAlgebra α μ) (unitMatrix p) *
      Matrix.comp Unit Unit κ κ (TransferAlgebra α μ) (unitMatrix p) =
      Matrix.comp Unit Unit κ κ (TransferAlgebra α μ) (unitMatrix p) := by
  rw [← comp_mul]
  congr 1
  ext u v
  simp [unitMatrix, Matrix.mul_apply, hp]

theorem eventually_eta {M ε : ℕ → ℝ≥0} {γ c : ℝ} (hγ : 0 < γ) (hc : 0 < c)
    (hM : ∀ᶠ n : ℕ in atTop, (M n : ℝ) ≤ Real.exp (γ*n))
    (hε : ∀ᶠ n : ℕ in atTop, (ε n : ℝ) ≤ Real.exp (-c*(n:ℝ)^2)) :
    ∀ᶠ n : ℕ in atTop, ((2*M n*ε n+3*M n^2*ε n : ℝ≥0):ℝ)+2*(M n:ℝ)*Real.exp (-c*(n:ℝ)^2)+
      2*(M n:ℝ)^2*Real.exp (-c*(n:ℝ)^2)+ε n ≤ Real.exp (-(c/2)*(n:ℝ)^2) := by
  filter_upwards [hM, hε, eventually_mul_le_sq (Real.log 10+2*γ) (half_pos hc),
    eventually_ge_atTop 1] with n hMn hεn hsq hn1
  have hn : (1:ℝ) ≤ n := by exact_mod_cast hn1
  set e := Real.exp (γ*n) with he
  set u := Real.exp (-c*(n:ℝ)^2) with hu
  have he1 : 1 ≤ e := Real.one_le_exp (by positivity)
  have hu0 : 0 ≤ u := (Real.exp_pos _).le
  have hM0 : (0:ℝ) ≤ M n := NNReal.coe_nonneg _
  have hε0 : (0:ℝ) ≤ ε n := NNReal.coe_nonneg _
  push_cast
  have h1 : 2*(M n:ℝ)*ε n+3*(M n:ℝ)^2*ε n+2*(M n:ℝ)*u+2*(M n:ℝ)^2*u+ε n ≤ 10*e^2*u := by
    have hMe2 : (M n:ℝ)^2 ≤ e^2 := pow_le_pow_left₀ hM0 hMn 2
    have hee : e ≤ e^2 := by nlinarith
    have h1e : 1 ≤ e^2 := by nlinarith
    have a1 : 2*(M n:ℝ)*ε n ≤ 2*e^2*u := by
      have := mul_le_mul hMn hεn hε0 (by positivity); nlinarith
    have a2 : 3*(M n:ℝ)^2*ε n ≤ 3*e^2*u := by
      have := mul_le_mul hMe2 hεn hε0 (by positivity); nlinarith
    have a3 : 2*(M n:ℝ)*u ≤ 2*e^2*u := by
      have := mul_le_mul_of_nonneg_right (hMn.trans hee) hu0; nlinarith
    have a4 : 2*(M n:ℝ)^2*u ≤ 2*e^2*u := by
      have := mul_le_mul_of_nonneg_right hMe2 hu0; nlinarith
    have a5 : (ε n:ℝ) ≤ e^2*u := by
      have := mul_le_mul_of_nonneg_right h1e hu0; nlinarith
    linarith
  refine h1.trans ?_
  have hexp : 10*e^2*u = Real.exp (Real.log 10+γ*n+γ*n+(-c*(n:ℝ)^2)) := by
    rw [Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_log (by norm_num)]
    ring
  rw [hexp, Real.exp_le_exp]
  have hlog : 0 ≤ Real.log 10 := Real.log_nonneg (by norm_num)
  nlinarith

theorem comp_parityProj {ι B : Type*} [Fintype ι] [DecidableEq ι] [NormedRing B]
    (par : ι → ZMod 2) (k : ZMod 2) :
    Matrix.comp ι ι κ κ B (parityProj (D := Matrix κ κ B) par k) =
      Matrix.diagonal fun ia : ι × κ => if par ia.1 = k then 1 else 0 := by
  ext ⟨i, a⟩ ⟨j, b⟩
  by_cases hij : i = j
  · subst hij
    by_cases hab : a = b
    · subst hab
      by_cases hk : par i = k <;> simp [parityProj, hk]
    · by_cases hk : par i = k <;> simp [parityProj, hk, hab]
  · simp [parityProj, hij]

theorem transfer_of_kernels (Ω : ℕ → Type*) [∀ n, MeasurableSpace (Ω n)] [∀ n, MulAction G (Ω n)]
    (p : 𝒟) (hp : p*p = p) (M ε : ℕ → ℝ≥0) (ρ r : ℕ → ℝ) (m : ℕ)
    (K : ∀ n, KernelData (X := X) (Ω n) p (M n) (ε n) (ρ n) (r n) m)
    {γ c s : ℝ} (hγ : 0 < γ) (hc : 0 < c) (hs : 0 < s)
    (hM : ∀ᶠ n : ℕ in atTop, (M n : ℝ) ≤ Real.exp (γ*n))
    (hε : ∀ᶠ n : ℕ in atTop, (ε n : ℝ) ≤ Real.exp (-c*(n:ℝ)^2))
    (hρ0 : ∀ n, 0 ≤ ρ n) (hρ : ∀ᶠ n : ℕ in atTop, ρ n ≤ Real.exp (-(9*γ)*n))
    (hr0 : ∀ n, 0 < r n) (hr : ∀ᶠ n : ℕ in atTop, r n = (n:ℝ)^(-s))
    (z₀ : ProbabilityPosition X) (hz₀ : (Function.support z₀).ncard ≤ m) :
    ∃ (N : ℕ → ℕ) (a : ∀ n, Matrix (Fin (N n)) (Fin (N n)) (TransferAlgebra α μ))
      (z : ∀ n, Fin (N n) → X →₀ ℝ),
      (∀ n i, IsProbability (z n i)) ∧ (∃ K : ℕ, ∀ n i, (z n i).support.card ≤ K) ∧
      Tendsto (fun n => propagation (z n) (a n)) atTop (𝓝 0) ∧
      (∃ C : ℝ, ∀ᶠ n in atTop, matrixNorm (a n) ≤ Real.exp (C*n)) ∧
      (∀ c : ℝ, 0 < c → Tendsto (fun n => defect (a n)*Real.exp (c*n)) atTop (𝓝 0)) ∧
      ∀ᶠ n in atTop, ∃ h : idempotentCorrection (a n) * idempotentCorrection (a n) =
          idempotentCorrection (a n), ∃ r : ℕ,
        idemClass ℂ (idempotentCorrection (a n)) h = idemClass ℂ p hp +
          idemClass ℂ (1 : Matrix (Fin r) (Fin r) (TransferAlgebra α μ)) (mul_one 1) := by
  classical
  let δ : ℕ → ℝ≥0 := fun n => ⟨Real.exp (-c*(n:ℝ)^2), (Real.exp_pos _).le⟩
  have hδ : ∀ n, 0 < δ n := fun n => Real.exp_pos _
  have hex := fun n => (K n).exists_flat (hr0 n) (hρ0 n) (hδ n) z₀ hz₀ norm_one_matrix_le
  choose k x e f R S J Cr B' hfeq hsupp he hf hSB hnR hnS using hex
  let p' := Matrix.comp Unit Unit κ κ (TransferAlgebra α μ) (unitMatrix p)
  have hp' : p'*p' = p' := unitMatrix_mul_self hp
  have hsample : ∀ᶠ n : ℕ in atTop, SampleBounds (e n) (f n) (R n) (S n) (J n) (Cr n) (B' n) p'
      (Real.exp (γ*n)) (Real.exp (-(c/2)*(n:ℝ)^2)) := by
    filter_upwards [hM, eventually_eta hγ hc hM hε] with n h1 h2
    exact (hSB n).mono h1 h2
  have hnear : ∀ᶠ n : ℕ in atTop,
      ‖R n ⟨1,by norm_num⟩-terminalCut (fun ia : Fin (k n) × κ => (K n).q (x n ia.1))
        (fun ia : Fin (k n) × κ => label (K n).q (K n).π z₀ (x n ia.1))
        ((n:ℝ)^(-s)) (R n ⟨1,by norm_num⟩)‖ ≤ Real.exp (-(9*γ)*n) ∧
      ‖S n ⟨1,by norm_num⟩-terminalCut (fun ia : Fin (k n) × κ => (K n).q (x n ia.1))
        (fun ia : Fin (k n) × κ => label (K n).q (K n).π z₀ (x n ia.1))
        ((n:ℝ)^(-s)) (S n ⟨1,by norm_num⟩)‖ ≤ Real.exp (-(9*γ)*n) := by
    filter_upwards [hr, hρ] with n hrn hρn
    rw [← hrn]
    exact ⟨(hnR n).trans hρn, (hnS n).trans hρn⟩
  obtain ⟨a, hprob, hcard, hprop, hnorm, hdef, hev⟩ := transfer_reindexed
    (ι := fun n => Fin (k n) × κ) (κ := Unit × κ)
    (fun n ia => (K n).q (x n ia.1))
    (fun n ia => label (K n).q (K n).π z₀ (x n ia.1))
    e f R S J Cr B' p' hp' m hsupp he hf hγ (half_pos hc) hs hsample hnear
  refine ⟨_, a, _, hprob, ⟨m, hcard⟩, hprop, hnorm, hdef, ?_⟩
  filter_upwards [hev, hsample] with n hn hSBn
  obtain ⟨H, hH, h0, h1, _, hJp, hbJ⟩ := hn
  have hP := comp_parityProj (κ := κ) (B := TransferAlgebra α μ) ((K n).par ∘ x n) 1
  have h1' : H 1 = Matrix.reindex (Fintype.equivFin _) (Fintype.equivFin _)
      (J n * correctInitial p' (J n) (Cr n) (B' n) +
        Matrix.diagonal fun ia : Fin (k n) × κ => if ((K n).par ∘ x n) ia.1 = 1 then 1 else 0) := by
    rw [← hP, ← hfeq n]
    exact h1
  obtain ⟨hv, hcl⟩ := class_of_path (𝕜 := ℂ) (idempotentCorrection (a n)) H hH h0
    (Fintype.equivFin _) (J n) (correctInitial p' (J n) (Cr n) (B' n)) p' hp'
    (fun ia : Fin (k n) × κ => ((K n).par ∘ x n) ia.1 = 1) h1' hJp hbJ
    (by rw [← hP, ← hfeq n]; exact hSBn.bf) (by rw [← hP, ← hfeq n]; exact hSBn.fJ)
  refine ⟨hv, Fintype.card {ia : Fin (k n) × κ // ((K n).par ∘ x n) ia.1 = 1}, hcl.trans ?_⟩
  have hpu : p' = Matrix.reindex (Equiv.punitProd κ).symm (Equiv.punitProd κ).symm p := by
    ext ⟨u, i⟩ ⟨u', j⟩
    rfl
  rw [idemClass_congr hp' (hpu ▸ hp') hpu, idemClass_reindex _ p hp]

end Haar

end Bost.Finite
