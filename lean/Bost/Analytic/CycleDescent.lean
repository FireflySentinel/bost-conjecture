module

public import Bost.Analytic.KasparovCycle
public import Bost.Analytic.CovariantRepresentation

@[expose] public section

noncomputable section
open scoped ENNReal
open ContinuousLinearMap

namespace Bost.Analytic

variable {𝕜 G A H : Type*} [RCLike 𝕜] [Group G] [NonUnitalNormedRing A]
    [NormedSpace 𝕜 A] [NormedAddCommGroup H] [NormedSpace 𝕜 H]

abbrev L1Vectors (G H : Type*) [NormedAddCommGroup H] := lp (fun _ : G => H) 1

namespace L1Vectors

omit [Group G] in
theorem summable_norm (x : L1Vectors G H) : Summable fun g => ‖x g‖ := by
  have h := (lp.memℓp (E := fun _ : G => H) x).summable
    (by norm_num : 0 < (1 : ℝ≥0∞).toReal)
  simpa only [ENNReal.toReal_one, Real.rpow_one] using h

omit [Group G] in
theorem norm_eq_tsum (x : L1Vectors G H) : ‖x‖ = ∑' g, ‖x g‖ := by
  have h := lp.norm_eq_tsum_rpow (p := (1 : ℝ≥0∞)) (by norm_num) x
  simpa only [ENNReal.toReal_one, Real.rpow_one, div_one] using h

def permuted (e : G ≃ G) (x : L1Vectors G H) : L1Vectors G H :=
  ⟨fun i => x (e i), memℓp_gen (by simpa [Function.comp_def] using e.summable_iff.mpr (summable_norm x))⟩

def permute (e : G ≃ G) : L1Vectors G H →ₗᵢ[𝕜] L1Vectors G H where
  toFun := permuted e
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' x := by
    rw [norm_eq_tsum, norm_eq_tsum]
    exact e.tsum_eq (fun i => ‖x i‖)

omit [Group G] in
@[simp] theorem permute_apply (e : G ≃ G) (x : L1Vectors G H) (i : G) :
    permute (𝕜 := 𝕜) e x i = x (e i) := rfl

def diagonal (T : H →L[𝕜] H) : L1Vectors G H →L[𝕜] L1Vectors G H :=
  lp.mapCLM 1 (fun _ : G => T) (norm_nonneg T) (fun _ => le_rfl)

omit [Group G] in
@[simp] theorem diagonal_apply (T : H →L[𝕜] H) (x : L1Vectors G H) (i : G) :
    diagonal T x i = T (x i) := rfl

omit [Group G] in
theorem norm_diagonal_le (T : H →L[𝕜] H) :
    ‖diagonal (G := G) T‖ ≤ ‖T‖ :=
  lp.norm_mapCLM_le 1 (fun _ : G => T) (norm_nonneg T) (fun _ => le_rfl)

end L1Vectors

namespace CovariantRepresentation

variable {α : IsometricAction 𝕜 G A} (P : CovariantRepresentation α H)

def regularShift (g : G) : L1Vectors G H →L[𝕜] L1Vectors G H :=
  L1Vectors.diagonal (P.group g) *
    (L1Vectors.permute (Equiv.mulLeft g⁻¹)).toContinuousLinearMap

@[simp] theorem regularShift_apply (g : G) (x : L1Vectors G H) (k : G) :
    P.regularShift g x k = P.group g (x (g⁻¹ * k)) := rfl

theorem regularShift_bound (g : G) : ‖P.regularShift g‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul]
  change ‖L1Vectors.diagonal (P.group g) (L1Vectors.permute (Equiv.mulLeft g⁻¹) x)‖ ≤ ‖x‖
  calc
    _ ≤ ‖L1Vectors.diagonal (P.group g)‖ * ‖L1Vectors.permute (𝕜 := 𝕜) (Equiv.mulLeft g⁻¹) x‖ :=
      (L1Vectors.diagonal (P.group g)).le_opNorm _
    _ ≤ 1 * ‖L1Vectors.permute (𝕜 := 𝕜) (Equiv.mulLeft g⁻¹) x‖ :=
      mul_le_mul_of_nonneg_right ((L1Vectors.norm_diagonal_le _).trans (P.group_bound g)) (norm_nonneg _)
    _ = ‖x‖ := by rw [one_mul, LinearIsometry.norm_map]

def regular : CovariantRepresentation α (L1Vectors G H) where
  representation :=
    { toFun := fun a => L1Vectors.diagonal (P.representation a)
      map_zero' := by ext x i; simp
      map_add' a b := by ext x i; simp [map_add]
      map_mul' a b := by
        ext x i
        change P.representation (a * b) (x i) = P.representation a (P.representation b (x i))
        rw [map_mul]; rfl
      map_smul' r a := by ext x i; simp [map_smul] }
  group :=
    { toFun := P.regularShift
      map_one' := by
        ext x i
        rw [P.regularShift_apply, inv_one, one_mul, map_one]
        rfl
      map_mul' g h := by
        ext x i
        change P.regularShift (g * h) x i = P.regularShift g (P.regularShift h x) i
        simp only [P.regularShift_apply, mul_inv_rev, mul_assoc, map_mul]
        rfl }
  representation_bound a := (L1Vectors.norm_diagonal_le _).trans (P.representation_bound a)
  group_bound := P.regularShift_bound
  covariant g a := by
    ext x i
    exact DFunLike.congr_fun (P.covariant g a) (x (g⁻¹ * i))

variable [CompleteSpace H] [CompleteSpace A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]

theorem regularIntegrated_single (g : G) (a : A) (x : L1Vectors G H) (k : G) :
    P.regular.integrated (CrossedProduct.single g a) x k =
      P.representation a (P.group g (x (g⁻¹ * k))) := by
  rw [integrated_single]
  rfl

end CovariantRepresentation

namespace KasparovCycle

variable {B : Type*} [StarRing A] [CStarRing A] [NonUnitalNormedRing B] [StarRing B] [CStarRing B]
    [NormedSpace 𝕜 B] [StarModule 𝕜 B]
    {α : IsometricAction 𝕜 G A} {β : IsometricAction 𝕜 G B} (c : KasparovCycle α β)

def covariantRepresentation : CovariantRepresentation α c.E.hilbert.V where
  representation := c.representation
  group :=
    { toFun := fun g => (c.E.act g).toLinearIsometry.toContinuousLinearMap
      map_one' := by ext x; exact c.E.act_one x
      map_mul' g h := by ext x; exact c.E.act_mul g h x }
  representation_bound := c.representation_bound
  group_bound g := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    change ‖c.E.act g x‖ ≤ 1 * ‖x‖
    rw [one_mul, LinearIsometryEquiv.norm_map]
  covariant g a := by
    ext x
    change c.E.act g (c.representation a x) = c.representation (α g a) (c.E.act g x)
    have h := DFunLike.congr_fun (c.representation_equivariant g a) (c.E.act g x)
    simpa only [c.E.translateMap_apply, ← c.E.act_mul, inv_mul_cancel, c.E.act_one] using h

def regularOperator : L1Vectors G c.E.hilbert.V →L[𝕜] L1Vectors G c.E.hilbert.V :=
  L1Vectors.diagonal c.operator.val

omit [CStarRing A] in
theorem regular_commutator_single (g : G) (a : A) (x : L1Vectors G c.E.hilbert.V) (k : G) :
    c.operator.val (c.representation a (c.E.act g (x (g⁻¹ * k)))) -
        c.representation a (c.E.act g (c.operator.val (x (g⁻¹ * k)))) =
      (c.operator.val * c.representation a -
          c.representation a * c.E.translateMap g c.operator.val)
        (c.E.act g (x (g⁻¹ * k))) := by
  simp only [sub_apply, mul_apply_eq_comp, c.E.translateMap_apply, ← c.E.act_mul,
    inv_mul_cancel, c.E.act_one]

end KasparovCycle

end Bost.Analytic
