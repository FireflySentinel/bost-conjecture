module

public import Bost.LocallyCompact.HaarTerminalCutoff
public import Bost.LocallyCompact.VectorKernelCellSampling
public import Bost.LocallyCompact.VectorKernelFiniteRelations

@[expose] public section

noncomputable section
open Set MeasureTheory MeasureTheory.Measure WithLp Bost.Analytic
open scoped Classical NNReal Matrix.Norms.Operator

namespace Bost.Finite

open Bost.LocallyCompact Bost.LocallyCompact.HaarCrossedProduct Bost.LocallyCompact.VectorKernelSampling

section Euclid

variable {X : Type*}

theorem squaredDistance_eq_sum (p q : ProbabilityPosition X) (U : Finset X)
    (hp : Function.support p ⊆ U) (hq : Function.support q ⊆ U) :
    ProbabilityPosition.squaredDistance p q = ∑ x ∈ U, (p x-q x)^2 := by
  apply finsum_eq_sum_of_support_subset
  intro x hx
  by_contra h
  exact hx (by
    have h₁ : p x = 0 := Function.notMem_support.mp fun hp' => h (hp hp')
    have h₂ : q x = 0 := Function.notMem_support.mp fun hq' => h (hq hq')
    simp [h₁, h₂])

theorem sqrt_sum_sq_add_le {ι : Type*} (U : Finset ι) (a b : ι → ℝ) :
    √(∑ x ∈ U, (a x+b x)^2) ≤ √(∑ x ∈ U, a x^2)+√(∑ x ∈ U, b x^2) := by
  have hA := Real.sqrt_nonneg (∑ x ∈ U, a x^2)
  have hB := Real.sqrt_nonneg (∑ x ∈ U, b x^2)
  have hA2 := Real.sq_sqrt (Finset.sum_nonneg fun x (_ : x ∈ U) => sq_nonneg (a x))
  have hB2 := Real.sq_sqrt (Finset.sum_nonneg fun x (_ : x ∈ U) => sq_nonneg (b x))
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt U a b
  have hexp : ∑ x ∈ U, (a x+b x)^2 = ∑ x ∈ U, a x^2+∑ x ∈ U, b x^2+2*∑ x ∈ U, a x*b x := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [Real.sqrt_le_left (by positivity), hexp]
  nlinarith

theorem sqrt_squaredDistance_triangle (p q r : ProbabilityPosition X) :
    √(ProbabilityPosition.squaredDistance p r) ≤
      √(ProbabilityPosition.squaredDistance p q)+√(ProbabilityPosition.squaredDistance q r) := by
  let U := p.finite_support.toFinset ∪ q.finite_support.toFinset ∪ r.finite_support.toFinset
  have hp : Function.support p ⊆ U := fun x hx => by simp [U, hx]
  have hq : Function.support q ⊆ U := fun x hx => by simp [U, hx]
  have hr : Function.support r ⊆ U := fun x hx => by simp [U, hx]
  rw [squaredDistance_eq_sum p r U hp hr, squaredDistance_eq_sum p q U hp hq,
    squaredDistance_eq_sum q r U hq hr]
  have h := sqrt_sum_sq_add_le U (fun x => p x-q x) (fun x => q x-r x)
  simp only [sub_add_sub_cancel] at h
  exact h

theorem squaredDistance_smul {G : Type*} [Group G] [MulAction G X] (g : G)
    (p q : ProbabilityPosition X) :
    ProbabilityPosition.squaredDistance (g • p) (g • q) = ProbabilityPosition.squaredDistance p q := by
  change (∑ᶠ x, (p (g⁻¹ • x)-q (g⁻¹ • x))^2) = ∑ᶠ x, (p x-q x)^2
  exact finsum_eq_of_bijective (g⁻¹ • ·) (MulAction.toPerm (β := X) g⁻¹).bijective (fun _ => rfl)

end Euclid

section Cut

variable {𝕜 G A X Ω : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [NormedSpace ℝ A] [IsScalarTower ℝ 𝕜 A]
  [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A]
  [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
  {α : IsometricAction 𝕜 G A} [α.StronglyContinuous] {μ : Measure G} [IsMulLeftInvariant μ] [SFinite μ]
  [TopologicalSpace X] [DiscreteTopology X] [MulAction G X] [ContinuousSMul G X]
  [MulAction G Ω]

local notation "B" => BanachUnitization 𝕜 (HaarCrossedProduct α μ)

def Discard (q : Ω → ℝ) (π : Ω → ProbabilityPosition X) (ε : ℝ) (y y' : Ω) : Prop :=
  min (q y) (q y') ≤ 0.72 ∨ ε/2 < √(ProbabilityPosition.squaredDistance (π y) (π y'))

def blockCut {κ : Type*} {F : Set G} (hF : MeasurableSet F) (d : Matrix κ κ B) : Matrix κ κ B :=
  fun a b => restrictUnitized hF (d a b)

omit [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G]
  [BorelSpace G] [TopologicalSpace X] [DiscreteTopology X] [ContinuousSMul G X] in
theorem discard_of_not_mem_cutSet (q : Ω → ℝ) (π : Ω → ProbabilityPosition X) {ε : ℝ} (hε : 0 < ε)
    (hq : ∀ (g : G) y, q (g • y) = q y) (hπ : ∀ (g : G) y, π (g • y) = g • π y)
    {xi xj y' : Ω} {zi zj : ProbabilityPosition X} (hzi : 0.70 < q xi → zi = π xi)
    (hzj : 0.70 < q xj → zj = π xj) (hoq : |q y'-q xj| < 0.01)
    (hoπ : √(ProbabilityPosition.squaredDistance (π y') (π xj)) < ε/4) (g : G)
    (hg : ¬(0.70 < q xi ∧ 0.70 < q xj ∧
      ProbabilityPosition.squaredDistance zi (g • zj) ≤ ε^2)) :
    Discard q π ε xi (g • y') := by
  unfold Discard
  by_cases h1 : 0.70 < q xi
  · by_cases h2 : 0.70 < q xj
    · right
      have h3 : ε^2 < ProbabilityPosition.squaredDistance (π xi) (g • π xj) := by
        by_contra h; exact hg ⟨h1, h2, by rw [hzi h1, hzj h2]; exact not_lt.mp h⟩
      have h4 : ε < √(ProbabilityPosition.squaredDistance (π xi) (g • π xj)) :=
        Real.lt_sqrt_of_sq_lt h3
      have htri := sqrt_squaredDistance_triangle (π xi) (g • π y') (g • π xj)
      have e1 : ProbabilityPosition.squaredDistance (g • π y') (g • π xj) =
          ProbabilityPosition.squaredDistance (π y') (π xj) := squaredDistance_smul g _ _
      rw [e1] at htri
      rw [hπ]
      linarith
    · left
      have : q y' < 0.71 := by
        have := (abs_lt.mp hoq).2
        push Not at h2
        linarith
      rw [hq]
      exact (min_le_right _ _).trans (by linarith)
  · left
    push Not at h1
    exact (min_le_left _ _).trans (by linarith)

theorem row_sum_le_norm {κ R : Type*} [Fintype κ] [SeminormedAddCommGroup R] (M : Matrix κ κ R)
    (a : κ) : ∑ b, ‖M a b‖ ≤ ‖M‖ := by
  rw [Matrix.linfty_opNorm_def]
  have h := Finset.le_sup (f := fun i => ∑ j, ‖M i j‖₊) (Finset.mem_univ a)
  have h' : ((∑ j, ‖M a j‖₊ : NNReal) : ℝ) ≤
      ((Finset.univ.sup fun i => ∑ j, ‖M i j‖₊ : NNReal) : ℝ) := NNReal.coe_le_coe.mpr h
  simpa [NNReal.coe_sum] using h'

theorem norm_sub_terminalCut_le_of_discard {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] [MeasurableSpace Ω]
    {M : ℝ≥0} (Rk : BoundedRows Ω (Matrix κ κ B) M)
    (C : ι → Set Ω) (x : ι → Ω) (q : Ω → ℝ) (π : Ω → ProbabilityPosition X)
    (z : ι → ProbabilityPosition X) (hz : ∀ i, 0.70 < q (x i) → z i = π (x i)) {ε : ℝ} (hε : 0 < ε)
    (hq : ∀ (g : G) y, q (g • y) = q y) (hπ : ∀ (g : G) y, π (g • y) = g • π y)
    (hoq : ∀ j, ∀ y ∈ C j, |q y-q (x j)| < 0.01)
    (hoπ : ∀ j, ∀ y ∈ C j, √(ProbabilityPosition.squaredDistance (π y) (π (x j))) < ε/4)
    {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hdis : ∀ y (F : ι → Set G) (hF : ∀ j, MeasurableSet (F j)),
      (∀ j, ∀ y' ∈ C j, ∀ g ∉ F j, Discard q π ε y (g • y')) →
      ∑ j, ‖Rk.rows y (C j)-blockCut (hF j) (Rk.rows y (C j))‖ ≤ ρ) :
    ‖Matrix.comp ι ι κ κ B (Matrix.of fun i j => Rk.rows (x i) (C j)) -
        terminalCut (fun ia : ι × κ => q (x ia.1)) (fun ia : ι × κ => z ia.1) ε
          (Matrix.comp ι ι κ κ B (Matrix.of fun i j => Rk.rows (x i) (C j)))‖ ≤ ρ := by
  refine Ell1.matrix_norm_le hρ fun ia => ?_
  obtain ⟨i, a⟩ := ia
  let F : ι → Set G := fun j => terminalCutSet (G := G) (fun ia : ι × κ => q (x ia.1))
    (fun ia : ι × κ => z ia.1) ε (i, a) (j, a)
  have hF : ∀ j, MeasurableSet (F j) := fun j => measurableSet_terminalCutSet _ _ _ _ _
  have hprem : ∀ j, ∀ y' ∈ C j, ∀ g ∉ F j, Discard q π ε (x i) (g • y') := by
    intro j y' hy' g hg
    exact discard_of_not_mem_cutSet q π hε hq hπ (hz i) (hz j) (hoq j y' hy') (hoπ j y' hy') g hg
  refine le_trans ?_ (hdis (x i) F hF hprem)
  rw [Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun j _ => ?_
  refine le_trans (le_of_eq ?_) (row_sum_le_norm _ a)
  refine Finset.sum_congr rfl fun b _ => ?_
  rfl

end Cut

end Bost.Finite
