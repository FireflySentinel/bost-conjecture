module

public import Bost.Analytic.Unitization
public import Bost.Analytic.FiniteCornerApproximation
public import Bost.LocallyCompact.HaarTransportSupport

@[expose] public section

noncomputable section
open scoped Matrix.Norms.Operator
open Filter Set MeasureTheory MeasureTheory.Measure WithLp Topology
open Bost.Analytic

namespace Bost.LocallyCompact.HaarCrossedProduct

variable {𝕜 G A X ι : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [NormedSpace ℝ A] [IsScalarTower ℝ 𝕜 A]
  [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A]
  [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
  {α : IsometricAction 𝕜 G A} [α.StronglyContinuous] {μ : Measure G} [IsMulLeftInvariant μ] [SFinite μ]
  [Fintype ι] [DecidableEq ι] [MulAction G X]

local notation "B" => BanachUnitization 𝕜 (HaarCrossedProduct α μ)

def UnitizedSupported (x y : X) (a : B) : Prop :=
  (scalarQuotient 𝕜 a = 0 ∨ x = y) ∧ Supported {g : G | g • y = x} (ofLp a).snd

theorem unitizedSupported_zero (x y : X) : UnitizedSupported x y (0 : B) :=
  ⟨Or.inl (map_zero _), supported_zero _⟩

theorem unitizedSupported_add {x y : X} {a b : B}
    (ha : UnitizedSupported x y a) (hb : UnitizedSupported x y b) :
    UnitizedSupported x y (a + b) := by
  refine ⟨?_, supported_add ha.2 hb.2⟩
  by_cases h : x = y
  · exact Or.inr h
  · exact Or.inl (by rw [map_add, ha.1.resolve_right h, hb.1.resolve_right h, add_zero])

theorem unitizedSupported_mul {x y z : X} {a b : B}
    (ha : UnitizedSupported x y a) (hb : UnitizedSupported y z b) :
    UnitizedSupported x z (a * b) := by
  constructor
  · rw [map_mul]
    rcases ha.1 with ha₀ | hxy
    · exact Or.inl (by rw [ha₀,zero_mul])
    rcases hb.1 with hb₀ | hyz
    · exact Or.inl (by rw [hb₀,mul_zero])
    exact Or.inr (hxy.trans hyz)
  · change Supported {g : G | g • z = x} (((ofLp a) * (ofLp b)).snd)
    rw [Unitization.snd_mul]
    have h₁ : Supported {g : G | g • z = x} ((ofLp a).fst • (ofLp b).snd) := by
      rcases ha.1 with ha₀ | hxy
      · rw [show (ofLp a).fst = 0 from ha₀,zero_smul]
        exact supported_zero _
      · rw [hxy]
        exact supported_smul _ hb.2
    have h₂ : Supported {g : G | g • z = x} ((ofLp b).fst • (ofLp a).snd) := by
      rcases hb.1 with hb₀ | hyz
      · rw [show (ofLp b).fst = 0 from hb₀,zero_smul]
        exact supported_zero _
      · rw [← hyz]
        exact supported_smul _ ha.2
    have h₃ := supported_mul ha.2 hb.2 (u := {g : G | g • z = x}) (fun g hg h hh => by
      change (g * h) • z = x
      rw [mul_smul, show h • z = y from hh, show g • y = x from hg])
    exact supported_add (supported_add h₁ h₂) h₃

theorem unitizedSupported_sum {x y : X} {J : Type*} (D : Finset J) (f : J → B)
    (hf : ∀ j ∈ D, UnitizedSupported x y (f j)) :
    UnitizedSupported x y (∑ j ∈ D, f j) := by
  classical
  induction D using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact unitizedSupported_zero x y
  | insert a D ha ih =>
    rw [Finset.sum_insert ha]
    exact unitizedSupported_add (hf a (Finset.mem_insert_self _ _))
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

def unitizedTransportSubalgebra (pos : ι → X) : Subalgebra 𝕜 (Matrix ι ι B) where
  carrier := {M | ∀ i j, UnitizedSupported (α := α) (μ := μ) (pos i) (pos j) (M i j)}
  zero_mem' := fun _ _ => unitizedSupported_zero _ _
  one_mem' := by
    intro i j
    by_cases h : i = j
    · subst j
      rw [Matrix.one_apply_eq]
      exact ⟨Or.inr rfl, supported_zero _⟩
    · rw [Matrix.one_apply_ne h]
      exact unitizedSupported_zero _ _
  add_mem' ha hb i j := unitizedSupported_add (ha i j) (hb i j)
  mul_mem' ha hb i j := by
    rw [Matrix.mul_apply]
    exact unitizedSupported_sum _ _ fun k _ => unitizedSupported_mul (ha i k) (hb k j)
  algebraMap_mem' r := by
    intro i j
    change UnitizedSupported (α := α) (μ := μ) (pos i) (pos j)
      (((algebraMap 𝕜 (Matrix ι ι B)) r) i j)
    rw [Algebra.algebraMap_eq_smul_one]
    by_cases h : i = j
    · subst j
      rw [Matrix.smul_apply, Matrix.one_apply_eq]
      refine ⟨Or.inr rfl, ?_⟩
      change Supported _ (r • (0 : HaarCrossedProduct α μ))
      rw [smul_zero]
      exact supported_zero _
    · rw [Matrix.smul_apply, Matrix.one_apply_ne h, smul_zero]
      exact unitizedSupported_zero _ _

theorem isClosed_unitizedTransportSubalgebra (pos : ι → X)
    (hm : ∀ i j, MeasurableSet {g : G | g • pos j = pos i}) :
    IsClosed (unitizedTransportSubalgebra (α := α) (μ := μ) pos : Set (Matrix ι ι B)) := by
  have hpart : Continuous fun a : B => (ofLp a).snd :=
    continuous_snd.comp (((homeomorphProd 1 𝕜 (HaarCrossedProduct α μ)).continuous).comp
      (uniformEquiv_unitization_addEquiv_prod 𝕜 (HaarCrossedProduct α μ)).continuous)
  have hclosed (i j : ι) :
      IsClosed {a : B | UnitizedSupported (pos i) (pos j) a} := by
    have h : {a : B | UnitizedSupported (pos i) (pos j) a} =
        ({a : B | scalarQuotient 𝕜 a = 0} ∪ {a : B | pos i = pos j}) ∩
        (fun a : B => (ofLp a).snd) ⁻¹' {a | Supported {g : G | g • pos j = pos i} a} := by
      ext a
      rfl
    rw [h]
    exact ((isClosed_eq (scalarQuotient 𝕜).continuous continuous_const).union isClosed_const).inter
      ((isClosed_supported (hm i j)).preimage hpart)
  rw [show (unitizedTransportSubalgebra (α := α) (μ := μ) pos : Set (Matrix ι ι B)) =
      ⋂ i : ι, ⋂ j : ι, (fun M : Matrix ι ι B => M i j) ⁻¹'
        {a | UnitizedSupported (pos i) (pos j) a} from by
    ext M
    simp only [mem_iInter, mem_preimage,mem_ofPred_eq]
    rfl]
  exact isClosed_iInter fun i => isClosed_iInter fun j =>
    (hclosed i j).preimage (continuous_id.matrix_elem i j)

theorem idemFix_mem_unitizedTransportSubalgebra (pos : ι → X)
    (hm : ∀ i j, MeasurableSet {g : G | g • pos j = pos i})
    {M : Matrix ι ι B} (hM : M ∈ unitizedTransportSubalgebra (α := α) (μ := μ) pos) :
    idemFix M ∈ unitizedTransportSubalgebra (α := α) (μ := μ) pos :=
  idemFix_mem_closed (isClosed_unitizedTransportSubalgebra pos hm) hM

theorem exists_corrected_transportIdempotent (pos : ι → X)
    (hm : ∀ i j, MeasurableSet {g : G | g • pos j = pos i})
    {M : Matrix ι ι B} (hM : M ∈ unitizedTransportSubalgebra (α := α) (μ := μ) pos)
    (hdef : 4 * ‖M - M * M‖ < 1) :
    idemFix M ∈ unitizedTransportSubalgebra (α := α) (μ := μ) pos ∧ idemFix M * idemFix M = idemFix M :=
  ⟨idemFix_mem_unitizedTransportSubalgebra pos hm hM, idemFix_mul_self hdef⟩

end Bost.LocallyCompact.HaarCrossedProduct
