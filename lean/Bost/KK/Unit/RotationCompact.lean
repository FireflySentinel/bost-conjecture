module

public import Bost.KK.Unit.Rotation
public import Bost.KK.Uniqueness.SelfAdjoint
public import Bost.KK.Group.Diagonal

@[expose] public noncomputable section
open ContinuousLinearMap

namespace Bost.KK.Unit.RotationData

open Analytic Statement Bost.KK.Group


universe w
variable {𝕜 : Type} [RCLike 𝕜] {G : Type*} [Group G] [TopologicalSpace G]
  {B C : Type*} [NonUnitalNormedRing B] [StarRing B] [CStarRing B] [NormedSpace 𝕜 B] [StarModule 𝕜 B]
  [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B]
  [NonUnitalNormedRing C] [StarRing C] [CStarRing C] [NormedSpace 𝕜 C] [StarModule 𝕜 C]
  [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C] [CompleteSpace C] [Fact (IsCStar 𝕜 C)]
  {β : IsometricAction 𝕜 G B} {γ : IsometricAction 𝕜 G C}
  {d e : ContinuousKasparovCycle.{_, _, _, _, w} β γ} (R : RotationData d e)

local notation "M" => d.E.hilbert
local notation "N" => e.E.hilbert
local notation "D" => SumSpace M N
local notation "H" => sumModule M N
local notation "F" => diagAdj M N (d.operator,e.operator)
local notation "Q" => diagOp M N d.operator.val e.operator.val

def upper (b : B) : D →L[𝕜] D :=
  (Fiber.sumInclusionLeft M N).comp ((d.representation b).comp (R.inclusion.comp (Fiber.sumProjectionRight M N)))

def lowerAdj (b : B) : (H).adjointable :=
  ⟨Fiber.mixedEmbed M N (R.creation b), R.upper (star b), fun x y => by
    change sumInner M N (sumMk M N 0 (R.creation b x.1)) y =
      sumInner M N x (sumMk M N (d.representation (star b) (R.inclusion y.2)) 0)
    change (M).inner 0 y.1 + (N).inner (R.creation b x.1) y.2 =
      (M).inner x.1 (d.representation (star b) (R.inclusion y.2)) + (N).inner x.2 0
    rw [(M).inner_zero_left,(N).inner_zero_right,zero_add,add_zero,← (N).inner_star,
      R.creation_inner,(M).inner_star,d.representation_star]⟩

omit [CStarRing B] [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] in
theorem upper_eq_star_lower (b : B) : R.upper b = (star (R.lowerAdj (star b))).val := by
  have h := (H).isAdjoint_star (R.lowerAdj (star b))
  exact (h.unique (by
    intro x y
    change sumInner M N (sumMk M N 0 (R.creation (star b) x.1)) y =
      sumInner M N x (sumMk M N (d.representation b (R.inclusion y.2)) 0)
    change (M).inner 0 y.1 + (N).inner (R.creation (star b) x.1) y.2 =
      (M).inner x.1 (d.representation b (R.inclusion y.2)) + (N).inner x.2 0
    rw [(M).inner_zero_left,(N).inner_zero_right,zero_add,add_zero,← (N).inner_star,
      R.creation_inner,(M).inner_star,d.representation_star,star_star])).symm

omit [CStarRing B] [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] in
theorem rotatedRepresentation_expansion (r s : ℝ) (h : r ^ 2 + s ^ 2 = 1) (b : B) :
    R.rotatedRepresentation r s h b =
      ((r : 𝕜) * (r : 𝕜)) • diagOp M N (d.representation b) 0 +
      ((s : 𝕜) * (s : 𝕜)) • diagOp M N 0 (e.representation b) +
      ((r : 𝕜) * (s : 𝕜)) • Fiber.mixedEmbed M N (R.creation b) + ((r : 𝕜) * (s : 𝕜)) • R.upper b := by
  ext z
  apply SumSpace.ext
  · change (r : 𝕜) • d.representation b (R.row r s z) =
      ((r : 𝕜) * (r : 𝕜)) • d.representation b z.1 +
      ((s : 𝕜) * (s : 𝕜)) • 0 + ((r : 𝕜) * (s : 𝕜)) • 0 +
      ((r : 𝕜) * (s : 𝕜)) • d.representation b (R.inclusion z.2)
    rw [R.row_apply,map_add,map_smul,map_smul,smul_add,smul_smul,smul_smul,smul_zero,smul_zero,add_zero,add_zero]
  · change (s : 𝕜) • R.creation b (R.row r s z) =
      ((r : 𝕜) * (r : 𝕜)) • 0 + ((s : 𝕜) * (s : 𝕜)) • e.representation b z.2 +
      ((r : 𝕜) * (s : 𝕜)) • R.creation b z.1 + ((r : 𝕜) * (s : 𝕜)) • 0
    rw [R.row_apply,map_add,map_smul,map_smul,smul_add,smul_smul,smul_smul,R.creation_inclusion,
      smul_zero,smul_zero,zero_add,add_zero,mul_comm (s : 𝕜) (r : 𝕜),add_comm]

def commutatorMap (_R : RotationData d e) : (D →L[𝕜] D) →L[𝕜] (D →L[𝕜] D) :=
  ContinuousLinearMap.mul 𝕜 _ Q - (ContinuousLinearMap.mul 𝕜 _).flip Q

omit [CStarRing B] [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] in
theorem commutatorMap_apply (T : D →L[𝕜] D) : R.commutatorMap T = Q * T - T * Q := rfl

omit [CStarRing B] [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] in
theorem diagonal_commutator_left (b : B) :
    R.commutatorMap (diagOp M N (d.representation b) 0) ∈ (H).compactOperators := by
  have he : R.commutatorMap (diagOp M N (d.representation b) 0) =
      diagOp M N (d.operator.val * d.representation b - d.representation b * d.operator.val) 0 := by
    ext z
    apply SumSpace.ext
    · rfl
    · change e.operator.val (0 : (N).V) - 0 = 0
      simp
  rw [he]
  exact diagOp_mem_compact M N (d.compact_commutator b) ((N).compactOperators.zero_mem)

omit [CStarRing B] [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] in
theorem diagonal_commutator_right (b : B) :
    R.commutatorMap (diagOp M N 0 (e.representation b)) ∈ (H).compactOperators := by
  have he : R.commutatorMap (diagOp M N 0 (e.representation b)) =
      diagOp M N 0 (e.operator.val * e.representation b - e.representation b * e.operator.val) := by
    ext z
    apply SumSpace.ext
    · change d.operator.val (0 : (M).V) - 0 = 0
      simp
    · rfl
  rw [he]
  exact diagOp_mem_compact M N ((M).compactOperators.zero_mem) (e.compact_commutator b)

omit [CStarRing B] [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] in
theorem lower_commutator (b : B) :
    R.commutatorMap (Fiber.mixedEmbed M N (R.creation b)) ∈ (H).compactOperators := by
  have he : R.commutatorMap (Fiber.mixedEmbed M N (R.creation b)) =
      Fiber.mixedEmbed M N (e.operator.val.comp (R.creation b) - (R.creation b).comp d.operator.val) := by
    ext z
    apply SumSpace.ext
    · change d.operator.val (0 : (M).V) - 0 = 0
      simp
    · rfl
  rw [he, ← neg_sub]
  exact Fiber.mixedEmbed_compact M N (Submodule.neg_mem _ (R.connection b))

private theorem commutator_star_eq_neg {S : Type*} [Ring S] [StarRing S]
    (q l : S) (hq : star q = q) :
    q * star l - star l * q = -star (q * l - l * q) := by
  rw [star_sub, star_mul, star_mul, hq, neg_sub]

omit [CStarRing B] [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] in
theorem upper_commutator (hd : star d.operator = d.operator) (he : star e.operator = e.operator) (b : B) :
    R.commutatorMap (R.upper b) ∈ (H).compactOperators := by
  have hF : star F = F := by
    rw [← map_star]
    exact congrArg (diagAdj M N) (Prod.ext hd he)
  let L := R.lowerAdj (star b)
  let Z := F * L - L * F
  have hZ : Z.val ∈ (H).compactOperators := R.lower_commutator (star b)
  have hs := Uniqueness.star_val_mem_compact H (T := Z) hZ
  have h : R.commutatorMap (R.upper b) = -(star Z).val := by
    rw [R.upper_eq_star_lower b]
    exact congrArg (fun T : (H).adjointable => T.val) (commutator_star_eq_neg F L hF)
  rw [h]
  exact Submodule.neg_mem _ hs

omit [CStarRing B] [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] in
theorem rotatedRepresentation_compact_commutator (hd : star d.operator = d.operator)
    (he : star e.operator = e.operator) (r s : ℝ) (h : r ^ 2 + s ^ 2 = 1) (b : B) :
    Q * R.rotatedRepresentation r s h b - R.rotatedRepresentation r s h b * Q ∈ (H).compactOperators := by
  change R.commutatorMap (R.rotatedRepresentation r s h b) ∈ _
  rw [R.rotatedRepresentation_expansion,map_add,map_add,map_add,map_smul,map_smul,map_smul,map_smul]
  exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
    (Submodule.smul_mem _ _ (R.diagonal_commutator_left b))
    (Submodule.smul_mem _ _ (R.diagonal_commutator_right b)))
    (Submodule.smul_mem _ _ (R.lower_commutator b)))
    (Submodule.smul_mem _ _ (R.upper_commutator hd he b))

omit [CStarRing B] [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] in
theorem rotatedRepresentation_compact_mul (hB : ∀ b : B, b ∈ closure
    (Submodule.span 𝕜 (Set.range fun p : B × B => p.1 * p.2) : Set B))
    (S : (M).V →L[𝕜] (M).V) (T : (N).V →L[𝕜] (N).V)
    (hS : ∀ b, S * d.representation b ∈ (M).compactOperators)
    (hT : ∀ b, T * e.representation b ∈ (N).compactOperators)
    (r s : ℝ) (h : r ^ 2 + s ^ 2 = 1) (b : B) :
    diagOp M N S T * R.rotatedRepresentation r s h b ∈ (H).compactOperators := by
  let f : B →ₗ[𝕜] (D →L[𝕜] D) :=
    { toFun := R.rotatedRepresentation r s h
      map_add' := map_add _
      map_smul' := map_smul _ }
  let L : B →L[𝕜] (D →L[𝕜] D) :=
    (ContinuousLinearMap.mul 𝕜 _ (diagOp M N S T)).comp
      (f.mkContinuous 1 (fun x => by rw [one_mul]; exact R.rotatedRepresentation_bound r s h x))
  have hs : Submodule.span 𝕜 (Set.range fun p : B × B => p.1 * p.2) ≤ (H).compactOperators.comap L.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨x,y⟩,rfl⟩
    change diagOp M N S T * R.rotatedRepresentation r s h (x*y) ∈ (H).compactOperators
    rw [← R.rotatedRepresentation_factor r s h, ← mul_assoc]
    have hmul : diagOp M N S T * diagOp M N (d.representation x) (e.representation x) =
        diagOp M N (S * d.representation x) (T * e.representation x) := by ext z; exact SumSpace.ext rfl rfl
    rw [hmul]
    exact (H).mul_adjointable_mem_compact
      ⟨R.rotatedRepresentation r s h y, R.rotatedRepresentation r s h (star y),R.rotatedRepresentation_star r s h y⟩
      (diagOp_mem_compact M N (hS x) (hT x))
  exact closure_minimal hs ((H).isClosed_compactOperators.preimage L.continuous) (hB b)

end Bost.KK.Unit.RotationData
