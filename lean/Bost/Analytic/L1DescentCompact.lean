module

public import Bost.Analytic.L1DescentPairing

@[expose] public section

noncomputable section
open scoped ENNReal Classical
open ContinuousLinearMap

namespace Bost.Analytic.EquivariantHilbertModule

variable {𝕜 G B : Type*} [RCLike 𝕜] [Group G] [NonUnitalNormedRing B]
    [StarRing B] [CStarRing B] [NormedSpace 𝕜 B] [CompleteSpace B]
    {β : IsometricAction 𝕜 G B} (E : EquivariantHilbertModule β)

def compactL1 : Submodule 𝕜 (L1Vectors G E.hilbert.V →L[𝕜] L1Vectors G E.hilbert.V) :=
  (Submodule.span 𝕜 (Set.range fun p : L1Vectors G E.hilbert.V × L1Vectors G E.hilbert.V =>
    E.rankOneL1 p.1 p.2)).topologicalClosure

theorem rankOneL1_mem_compact (x y : L1Vectors G E.hilbert.V) :
    E.rankOneL1 x y ∈ E.compactL1 :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨(x, y), rfl⟩)

def diagonalOperator :
    (E.hilbert.V →L[𝕜] E.hilbert.V) →L[𝕜]
      (L1Vectors G E.hilbert.V →L[𝕜] L1Vectors G E.hilbert.V) :=
  ({ toFun := L1Vectors.diagonal
     map_add' := fun _ _ => by ext x k; rfl
     map_smul' := fun _ _ => by ext x k; rfl } :
     (E.hilbert.V →L[𝕜] E.hilbert.V) →ₗ[𝕜] (L1Vectors G E.hilbert.V →L[𝕜] L1Vectors G E.hilbert.V)
      ).mkContinuous 1 fun T => by
      change ‖L1Vectors.diagonal (G := G) T‖ ≤ 1 * ‖T‖
      rw [one_mul]
      exact L1Vectors.norm_diagonal_le _

def homogeneousL1Operator (g : G) :
    (E.hilbert.V →L[𝕜] E.hilbert.V) →L[𝕜]
      (L1Vectors G E.hilbert.V →L[𝕜] L1Vectors G E.hilbert.V) :=
  let U := (L1Vectors.diagonal ((E.act g).toLinearIsometry.toContinuousLinearMap)).comp
    (L1Vectors.permute (Equiv.mulLeft g⁻¹)).toContinuousLinearMap
  (({ toFun := fun T => T.comp U
      map_add' := fun _ _ => by ext x; rfl
      map_smul' := fun _ _ => by ext x; rfl } :
      (L1Vectors G E.hilbert.V →L[𝕜] L1Vectors G E.hilbert.V) →ₗ[𝕜]
        (L1Vectors G E.hilbert.V →L[𝕜] L1Vectors G E.hilbert.V)).mkContinuous ‖U‖ (fun T => by
    rw [mul_comm]
    exact T.opNorm_comp_le U)).comp E.diagonalOperator

omit [CompleteSpace B] in
@[simp] theorem homogeneousL1Operator_apply (g : G) (T : E.hilbert.V →L[𝕜] E.hilbert.V)
    (x : L1Vectors G E.hilbert.V) (k : G) :
    E.homogeneousL1Operator g T x k = T (E.act g (x (g⁻¹ * k))) := rfl

theorem homogeneousL1Operator_mem_compact (g : G) {T : E.hilbert.V →L[𝕜] E.hilbert.V}
    (h : T ∈ E.hilbert.compactOperators) :
    E.homogeneousL1Operator g T ∈ E.compactL1 := by
  let I := E.compactL1.comap (E.homogeneousL1Operator g).toLinearMap
  have hI : IsClosed (I : Set (E.hilbert.V →L[𝕜] E.hilbert.V)) :=
    (Submodule.isClosed_topologicalClosure _).preimage (E.homogeneousL1Operator g).continuous
  have hh : E.hilbert.compactOperators ≤ I := by
    apply Submodule.topologicalClosure_minimal _ _ hI
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨x, y⟩, rfl⟩
    change E.homogeneousL1Operator g (E.hilbert.rankOne x y) ∈ E.compactL1
    have he : E.homogeneousL1Operator g (E.hilbert.rankOne x y) =
        E.rankOneL1 (lp.single 1 g x) (lp.single 1 1 (E.act g⁻¹ y)) := by
      ext v k
      rw [homogeneousL1Operator_apply, E.rankOneL1_homogeneous]
    rw [he]
    exact E.rankOneL1_mem_compact _ _
  exact hh h

end Bost.Analytic.EquivariantHilbertModule

namespace Bost.Analytic.KasparovCycle

variable {𝕜 G A B : Type*} [RCLike 𝕜] [Group G]
    [NonUnitalNormedRing A] [StarRing A] [CStarRing A] [NormedSpace 𝕜 A]
    [NonUnitalNormedRing B] [StarRing B] [CStarRing B] [NormedSpace 𝕜 B] [StarModule 𝕜 B]
    [CompleteSpace A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
    [CompleteSpace B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B]
    {α : IsometricAction 𝕜 G A} {β : IsometricAction 𝕜 G B} (c : KasparovCycle α β)

abbrev regularRepresentation := c.covariantRepresentation.regular.integratedLinear

omit [CStarRing A] [CompleteSpace A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [CompleteSpace B]
    [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] in
private theorem regularRepresentation_single_apply (g : G) (a : A)
    (x : L1Vectors G c.E.hilbert.V) (k : G) :
    c.regularRepresentation (CrossedProduct.single g a) x k =
      c.representation a (c.E.act g (x (g⁻¹ * k))) := by
  rw [CovariantRepresentation.integratedLinear_single]
  rfl

omit [CStarRing A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [IsScalarTower 𝕜 B B]
    [SMulCommClass 𝕜 B B] in
private theorem compact_of_single
    (L : CrossedProduct α →L[𝕜] (L1Vectors G c.E.hilbert.V →L[𝕜] L1Vectors G c.E.hilbert.V))
    (h : ∀ g a, L (CrossedProduct.single g a) ∈ c.E.compactL1) (a : CrossedProduct α) :
    L a ∈ c.E.compactL1 := by
  apply (Submodule.isClosed_topologicalClosure _).mem_of_tendsto (a.hasSum_single.map L L.continuous)
  exact Filter.Eventually.of_forall fun s => c.E.compactL1.sum_mem (fun g _ => h g (a g))

private def postcomposeOperator {V : Type*} [NormedAddCommGroup V] [NormedSpace 𝕜 V]
    (T : V →L[𝕜] V) : (V →L[𝕜] V) →L[𝕜] (V →L[𝕜] V) :=
  ( { toFun := fun S => T.comp S
      map_add' := fun S R => ContinuousLinearMap.ext fun x => map_add T (S x) (R x)
      map_smul' := fun r S => ContinuousLinearMap.ext fun x => map_smul T r (S x) } :
    (V →L[𝕜] V) →ₗ[𝕜] (V →L[𝕜] V)).mkContinuous ‖T‖ T.opNorm_comp_le

private def precomposeOperator {V : Type*} [NormedAddCommGroup V] [NormedSpace 𝕜 V]
    (T : V →L[𝕜] V) : (V →L[𝕜] V) →L[𝕜] (V →L[𝕜] V) :=
  ( { toFun := fun S => S.comp T
      map_add' := fun _ _ => ContinuousLinearMap.ext fun _ => rfl
      map_smul' := fun _ _ => ContinuousLinearMap.ext fun _ => rfl } :
    (V →L[𝕜] V) →ₗ[𝕜] (V →L[𝕜] V)).mkContinuous ‖T‖ (fun S => by
      rw [mul_comm]
      exact S.opNorm_comp_le T)

omit [CStarRing A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [IsScalarTower 𝕜 B B]
    [SMulCommClass 𝕜 B B] in
theorem regular_square_compact (a : CrossedProduct α) :
    (c.regularOperator * c.regularOperator - 1) * c.regularRepresentation a ∈ c.E.compactL1 := by
  let T := c.regularOperator * c.regularOperator - 1
  let L := (postcomposeOperator T).comp c.regularRepresentation
  apply c.compact_of_single L _ a
  intro g b
  have he : L (CrossedProduct.single g b) = c.E.homogeneousL1Operator g
      ((c.operator.val * c.operator.val - 1) * c.representation b) := by
    ext v k
    change c.operator.val (c.operator.val (c.regularRepresentation (CrossedProduct.single g b) v k)) -
      c.regularRepresentation (CrossedProduct.single g b) v k = _
    rw [c.regularRepresentation_single_apply, c.E.homogeneousL1Operator_apply]
    rfl
  rw [he]
  exact c.E.homogeneousL1Operator_mem_compact g (c.compact_square b)

omit [CStarRing A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [IsScalarTower 𝕜 B B]
    [SMulCommClass 𝕜 B B] in
theorem regular_adjoint_compact (a : CrossedProduct α) :
    (c.regularOperator - L1Vectors.diagonal (star c.operator).val) * c.regularRepresentation a ∈
      c.E.compactL1 := by
  let L := (postcomposeOperator (c.regularOperator - L1Vectors.diagonal (star c.operator).val)).comp
    c.regularRepresentation
  apply c.compact_of_single L _ a
  intro g b
  have he : L (CrossedProduct.single g b) = c.E.homogeneousL1Operator g
      ((c.operator.val - (star c.operator).val) * c.representation b) := by
    ext v k
    change c.operator.val (c.regularRepresentation (CrossedProduct.single g b) v k) -
      (star c.operator).val (c.regularRepresentation (CrossedProduct.single g b) v k) = _
    rw [c.regularRepresentation_single_apply, c.E.homogeneousL1Operator_apply]
    rfl
  rw [he]
  exact c.E.homogeneousL1Operator_mem_compact g (c.compact_adjoint b)

omit [CStarRing A] [CompleteSpace A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [CompleteSpace B]
    [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] in
private theorem translate_mul (g : G) (T S : c.E.hilbert.V →L[𝕜] c.E.hilbert.V) :
    c.E.translateMap g (T * S) = c.E.translateMap g T * c.E.translateMap g S := by
  ext x
  simp only [_root_.mul_apply_eq_comp, c.E.translateMap_apply, ← c.E.act_mul,
    inv_mul_cancel, c.E.act_one]

omit [CStarRing A] [CompleteSpace A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [CompleteSpace B]
    [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] in
private theorem twistedCommutator_compact (g : G) (b : A) :
    (c.operator.val * c.representation b - c.representation b * c.E.translateMap g c.operator.val) ∈
      c.E.hilbert.compactOperators := by
  have he := c.E.translate_mem_compact g (c.compact_commutator (α g⁻¹ b))
  rw [map_sub, c.translate_mul, c.translate_mul, c.representation_equivariant,
    ← α.mul_apply, mul_inv_cancel, α.one_apply] at he
  have hEq : c.operator.val * c.representation b -
        c.representation b * c.E.translateMap g c.operator.val =
      (c.E.translateMap g c.operator.val * c.representation b -
        c.representation b * c.E.translateMap g c.operator.val) -
          (c.E.translateMap g c.operator.val - c.operator.val) * c.representation b := by
      rw [sub_mul]
      abel
  rw [hEq]
  exact c.E.hilbert.compactOperators.sub_mem he (c.compact_equivariance g b)

theorem regular_commutator_compact (a : CrossedProduct α) :
    (c.regularOperator * c.regularRepresentation a - c.regularRepresentation a * c.regularOperator) ∈
      c.E.compactL1 := by
  let L := ((postcomposeOperator c.regularOperator) - (precomposeOperator c.regularOperator)).comp
    c.regularRepresentation
  apply c.compact_of_single L _ a
  intro g b
  have he : L (CrossedProduct.single g b) = c.E.homogeneousL1Operator g
      (c.operator.val * c.representation b - c.representation b * c.E.translateMap g c.operator.val) := by
    ext v k
    change c.operator.val (c.regularRepresentation (CrossedProduct.single g b) v k) -
      c.regularRepresentation (CrossedProduct.single g b) (c.regularOperator v) k = _
    rw [c.regularRepresentation_single_apply, c.regularRepresentation_single_apply,
      c.E.homogeneousL1Operator_apply]
    exact c.regular_commutator_single g b v k
  rw [he]
  exact c.E.homogeneousL1Operator_mem_compact g (c.twistedCommutator_compact g b)

omit [CStarRing A] [CompleteSpace A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
    [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] in
theorem regularOperator_adjoint_pairing (x y : L1Vectors G c.E.hilbert.V) :
    c.E.pairingL1 (L1Vectors.diagonal (star c.operator).val x) y =
      c.E.pairingL1 x (c.regularOperator y) := by
  apply CrossedProduct.ext
  intro k
  simp only [EquivariantHilbertModule.pairingL1_apply, EquivariantHilbertModule.pairingCoefficient,
    regularOperator, L1Vectors.diagonal_apply]
  exact tsum_congr fun h => congrArg (β h) ((c.E.hilbert.isAdjoint_star c.operator).symm _ _)

end Bost.Analytic.KasparovCycle
