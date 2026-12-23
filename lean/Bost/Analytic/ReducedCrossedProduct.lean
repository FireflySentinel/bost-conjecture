module

public import Bost.Analytic.CovariantRepresentation
public import Bost.Analytic.NonUnitalComparison
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Topology.Algebra.NonUnitalAlgebra

@[expose] public section

noncomputable section
open scoped ENNReal Classical
open ContinuousLinearMap Bost.CrossedProduct

namespace Bost.Analytic

variable {𝕜 G A H : Type*} [RCLike 𝕜] [Group G]
    [NonUnitalNormedRing A] [NormedSpace 𝕜 A]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    (α : IsometricAction 𝕜 G A)

abbrev L2Vectors (G H : Type*) [NormedAddCommGroup H] := lp (fun _ : G => H) 2

def l2Permuted (e : G ≃ G) (x : L2Vectors G H) : L2Vectors G H :=
  ⟨fun k => x (e k), memℓp_gen (by
    have h := (lp.memℓp (E := fun _ : G => H) x).summable
      (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
    simpa only [Function.comp_def] using e.summable_iff.mpr h)⟩

def l2Permute (e : G ≃ G) : L2Vectors G H →ₗᵢ[𝕜] L2Vectors G H where
  toFun := l2Permuted e
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' x := by
    have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
    simp only [lp.norm_eq_tsum_rpow hp]
    exact congrArg (fun r : ℝ => r ^ (1 / (2 : ℝ≥0∞).toReal))
      (e.tsum_eq fun k => ‖x k‖ ^ (2 : ℝ≥0∞).toReal)

variable (ρ : A →ₙₐ[𝕜] (H →L[𝕜] H)) (hρ : ∀ a, ‖ρ a‖ ≤ ‖a‖)

def regularDiagonal (a : A) : L2Vectors G H →L[𝕜] L2Vectors G H :=
  lp.mapCLM 2 (fun k : G => ρ (α k⁻¹ a)) (norm_nonneg a)
    (fun k => (hρ (α k⁻¹ a)).trans_eq (α.norm_apply k⁻¹ a))

omit [CompleteSpace H] in
@[simp] theorem regularDiagonal_apply (a : A) (v : L2Vectors G H) (k : G) :
    regularDiagonal α ρ hρ a v k = ρ (α k⁻¹ a) (v k) := rfl

def regularTranslation (g : G) : L2Vectors G H →L[𝕜] L2Vectors G H :=
  (l2Permute (Equiv.mulLeft g⁻¹)).toContinuousLinearMap

omit [CompleteSpace H] in
@[simp] theorem regularTranslation_apply (g : G) (v : L2Vectors G H) (k : G) :
    regularTranslation (𝕜 := 𝕜) g v k = v (g⁻¹ * k) := rfl

def regularCovariant : CovariantRepresentation α (L2Vectors G H) where
  representation :=
    { toFun := regularDiagonal α ρ hρ
      map_zero' := by ext v k; simp
      map_add' a b := by ext v k; simp [map_add]
      map_mul' a b := by
        ext v k
        change ρ (α k⁻¹ (a * b)) (v k) = ρ (α k⁻¹ a) (ρ (α k⁻¹ b) (v k))
        rw [map_mul, map_mul]; rfl
      map_smul' r a := by
        ext v k
        change ρ (α k⁻¹ (r • a)) (v k) = r • ρ (α k⁻¹ a) (v k)
        rw [α.map_smul, map_smul, _root_.smul_apply] }
  group :=
    { toFun := regularTranslation
      map_one' := by ext v k; rw [regularTranslation_apply, inv_one, one_mul]; rfl
      map_mul' g h := by
        ext v k
        change regularTranslation (𝕜 := 𝕜) (g * h) v k =
          regularTranslation (𝕜 := 𝕜) g (regularTranslation (𝕜 := 𝕜) h v) k
        simp only [regularTranslation_apply, mul_inv_rev, mul_assoc] }
  representation_bound a := lp.norm_mapCLM_le 2 (fun k : G => ρ (α k⁻¹ a)) (norm_nonneg a)
    (fun k => (hρ (α k⁻¹ a)).trans_eq (α.norm_apply k⁻¹ a))
  group_bound g := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro v
    change ‖l2Permute (𝕜 := 𝕜) (Equiv.mulLeft g⁻¹) v‖ ≤ 1 * ‖v‖
    rw [one_mul, LinearIsometry.norm_map]
  covariant g a := by
    ext v k
    change regularTranslation (𝕜 := 𝕜) g (regularDiagonal α ρ hρ a v) k =
      regularDiagonal α ρ hρ (α g a) (regularTranslation (𝕜 := 𝕜) g v) k
    simp only [regularTranslation_apply, regularDiagonal_apply, mul_inv_rev, inv_inv, α.mul_apply]

omit [CompleteSpace H] in
@[simp] theorem regularCovariant_representation_apply (a : A) (x : L2Vectors G H) (k : G) :
    (regularCovariant α ρ hρ).representation a x k = ρ (α k⁻¹ a) (x k) := rfl

omit [CompleteSpace H] in
@[simp] theorem regularCovariant_group_apply (g : G) (x : L2Vectors G H) (k : G) :
    (regularCovariant α ρ hρ).group g x k = x (g⁻¹ * k) := rfl

variable [CompleteSpace A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]

theorem integrated_apply_unitVector (a : CrossedProduct α) (g : G) (x : H) :
    (regularCovariant α ρ hρ).integrated a (lp.single 2 1 x) g = ρ (α g⁻¹ (a g)) x := by
  classical
  let ev : (L2Vectors G H →L[𝕜] L2Vectors G H) →L[𝕜] H :=
    (lp.evalCLM 𝕜 (fun _ : G => H) 2 g).comp
      (ContinuousLinearMap.apply 𝕜 (L2Vectors G H) (lp.single 2 1 x))
  let L := ev.comp (regularCovariant α ρ hρ).integratedLinear
  let κ : A →L[𝕜] H :=
    ({ toFun := fun b => ρ (α g⁻¹ b) x
       map_add' := fun _ _ => by simp [map_add]
       map_smul' := fun r b => by rw [α.map_smul, map_smul, _root_.smul_apply, RingHom.id_apply] } :
      A →ₗ[𝕜] H).mkContinuous ‖x‖ (fun b => by
      change ‖ρ (α g⁻¹ b) x‖ ≤ ‖x‖ * ‖b‖
      exact ((ρ (α g⁻¹ b)).le_opNorm x).trans
        ((mul_le_mul_of_nonneg_right ((hρ _).trans_eq (α.norm_apply _ _)) (norm_nonneg _)).trans_eq
          (mul_comm _ _)))
  let R := κ.comp (CrossedProduct.eval (α := α) g)
  apply CovariantRepresentation.continuousLinear_eq_of_single L R _ a
  intro h b
  change (regularCovariant α ρ hρ).integrated (single h b) (lp.single 2 1 x) g =
    ρ (α g⁻¹ (single (α := α) h b g)) x
  rw [CovariantRepresentation.integrated_single]
  change ρ (α g⁻¹ b) ((lp.single 2 1 x : L2Vectors G H) (h⁻¹ * g)) =
    ρ (α g⁻¹ (single (α := α) h b g)) x
  by_cases e : g = h
  · subst h
    rw [inv_mul_cancel, lp.single_apply_self, single_apply_self]
  · have he : h⁻¹ * g ≠ 1 := by
      intro hx
      apply e
      calc g = h * (h⁻¹ * g) := (mul_inv_cancel_left h g).symm
           _ = h := by rw [hx, mul_one]
    rw [lp.single_apply_ne _ _ _ he, single_apply_of_ne e]
    simp

def reducedSubalgebra : NonUnitalSubalgebra 𝕜 (L2Vectors G H →L[𝕜] L2Vectors G H) :=
  (regularCovariant α ρ hρ).integrated.range.topologicalClosure

local notation "R" => reducedSubalgebra α ρ hρ

local instance discreteReducedNormedRing : NonUnitalNormedRing ↥R :=
  NonUnitalSubalgebra.nonUnitalNormedRing R

local instance discreteReducedAddCommMonoid : AddCommMonoid ↥R :=
  (discreteReducedNormedRing (α := α) (ρ := ρ) (hρ := hρ)).toNormedAddCommGroup.toAddCommGroup.toAddCommMonoid

local instance discreteReducedAddMonoid : AddMonoid ↥R :=
  (discreteReducedAddCommMonoid (α := α) (ρ := ρ) (hρ := hρ)).toAddMonoid

local instance discreteReducedModule : Module 𝕜 ↥R :=
  Submodule.module ((R).toSubmodule)

instance : CompleteSpace ↥R :=
  (NonUnitalSubalgebra.isClosed_topologicalClosure _).completeSpace_coe

instance : IsScalarTower 𝕜 ↥R ↥R where
  smul_assoc c a b := by
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro x
    change c • (a.val (b.val x)) = c • (a.val (b.val x))
    rfl

instance : SMulCommClass 𝕜 ↥R ↥R where
  smul_comm c a b := by
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro x
    change c • (a.val (b.val x)) = a.val (c • (b.val x))
    exact (map_smul a.val c (b.val x)).symm

def regularComparison : CrossedProduct α →ₙₐ[𝕜] reducedSubalgebra α ρ hρ := by
  let f : CrossedProduct α →ₙₐ[𝕜] (L2Vectors G H →L[𝕜] L2Vectors G H) :=
    (regularCovariant α ρ hρ).integrated
  have hf (a : CrossedProduct α) : f a ∈ reducedSubalgebra α ρ hρ :=
    NonUnitalSubalgebra.le_topologicalClosure f.range (f.mem_range_self a)
  exact f.codRestrict (reducedSubalgebra α ρ hρ) hf

theorem norm_regularComparison_le (a : CrossedProduct α) : ‖regularComparison α ρ hρ a‖ ≤ ‖a‖ :=
  (regularCovariant α ρ hρ).integratedLinear_norm_le a

theorem uniformContinuous_regularComparison : UniformContinuous (regularComparison α ρ hρ) := by
  exact (regularCovariant α ρ hρ).integratedLinear.uniformContinuous.subtype_mk _

theorem denseRange_regularComparison : DenseRange (regularComparison α ρ hρ) := by
  intro z
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  have hz : z.val ∈ closure (Set.range (regularCovariant α ρ hρ).integrated) := z.property
  obtain ⟨w, ⟨a, rfl⟩, hw⟩ := Metric.mem_closure_iff.mp hz ε hε
  exact ⟨regularComparison α ρ hρ a, ⟨a, rfl⟩, hw⟩

theorem norm_coefficient_le_regularComparison (hi : ∀ a, ‖ρ a‖ = ‖a‖)
    (a : CrossedProduct α) (g : G) : ‖a g‖ ≤ ‖regularComparison α ρ hρ a‖ := by
  classical
  rw [← α.norm_apply g⁻¹ (a g), ← hi]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  rw [← integrated_apply_unitVector α ρ hρ a g x]
  let T := (regularCovariant α ρ hρ).integrated a
  have hvec : ‖(lp.single 2 1 x : L2Vectors G H)‖ = ‖x‖ :=
    lp.norm_single (E := fun _ : G => H) (by norm_num) _ _
  exact (lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) (T (lp.single 2 1 x)) g).trans
    ((T.le_opNorm _).trans_eq (congrArg (‖T‖ * ·) hvec))

theorem finiteRegularIntegrated_closedEmbedding [Fintype G] (hi : ∀ a, ‖ρ a‖ = ‖a‖) :
    Topology.IsClosedEmbedding (regularCovariant α ρ hρ).integrated := by
  let f : CrossedProduct α →+ (L2Vectors G H →L[𝕜] L2Vectors G H) :=
    (regularCovariant α ρ hρ).integrated.toAddMonoidHom
  have hc : UniformContinuous f := (regularCovariant α ρ hρ).integratedLinear.uniformContinuous
  have hb : ∀ (a : CrossedProduct α) (g : G), ‖a g‖ ≤ ‖f a‖ := norm_coefficient_le_regularComparison α ρ hρ hi
  exact finiteGroupAddComparison_closedEmbedding (α := α) f hc hb

theorem finiteRegularComparison_bijective [Fintype G] (hi : ∀ a, ‖ρ a‖ = ‖a‖) :
    Function.Bijective (regularComparison α ρ hρ) := by
  let f := (regularCovariant α ρ hρ).integrated
  have he : Topology.IsClosedEmbedding f := finiteRegularIntegrated_closedEmbedding α ρ hρ hi
  refine ⟨fun _ _ hx => he.isEmbedding.injective (congrArg Subtype.val hx), ?_⟩
  intro z
  have hz : z.val ∈ closure (Set.range f) := z.property
  obtain ⟨a, ha⟩ := he.isClosed_range.closure_subset hz
  exact ⟨a, Subtype.ext ha⟩

end Bost.Analytic
