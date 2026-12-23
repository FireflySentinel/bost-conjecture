module

public import Bost.Lafforgue.Banach.TensorAct

@[expose] public section

noncomputable section

open scoped TensorProduct
open UniformSpace Bost.Analytic Bost.Analytic.BanachPair Bost.LocallyCompact

namespace Bost.Lafforgue

universe w u

section Unit

variable {B : Type*} [NonUnitalNormedRing B] [NormedSpace ℂ B] (E : BanachPair ℂ B) (e : B)

theorem left_unit_of_dense (he : ∀ b, e * b = b)
    (hd : Dense ((leftSpan E Set.univ : Submodule ℂ E.Left) : Set E.Left)) (v : E.Left) :
    E.left e v = v := by
  have hc : IsClosed {v : E.Left | E.left e v = v} := isClosed_eq (E.left e).continuous continuous_id
  have hsub : ((leftSpan E Set.univ : Submodule ℂ E.Left) : Set E.Left) ⊆ {v | E.left e v = v} := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨b, -, y, rfl⟩ := hv
      show E.left e (E.left b y) = E.left b y
      rw [← E.left_mul, he]
    | zero => exact map_zero (E.left e)
    | add a b _ _ ha hb =>
      have ha' : E.left e a = a := ha
      have hb' : E.left e b = b := hb
      show E.left e (a + b) = a + b
      rw [map_add, ha', hb']
    | smul c a _ ha =>
      have ha' : E.left e a = a := ha
      show E.left e (c • a) = c • a
      rw [map_smul, ha']
  exact hc.closure_subset_iff.mpr hsub (hd v)

theorem right_unit_of_dense (he : ∀ b, b * e = b)
    (hd : Dense ((rightSpan E Set.univ : Submodule ℂ E.Right) : Set E.Right)) (v : E.Right) :
    E.right e v = v := by
  have hc : IsClosed {v : E.Right | E.right e v = v} :=
    isClosed_eq (E.right e).continuous continuous_id
  have hsub : ((rightSpan E Set.univ : Submodule ℂ E.Right) : Set E.Right) ⊆
      {v | E.right e v = v} := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨b, -, y, rfl⟩ := hv
      show E.right e (E.right b y) = E.right b y
      rw [← E.right_mul, he]
    | zero => exact map_zero (E.right e)
    | add a b _ _ ha hb =>
      have ha' : E.right e a = a := ha
      have hb' : E.right e b = b := hb
      show E.right e (a + b) = a + b
      rw [map_add, ha', hb']
    | smul c a _ ha =>
      have ha' : E.right e a = a := ha
      show E.right e (c • a) = c • a
      rw [map_smul, ha']
  exact hc.closure_subset_iff.mpr hsub (hd v)

end Unit

section Mul

variable {N : Type*} [NonUnitalNormedRing N] [NormedSpace ℂ N] [IsScalarTower ℂ N N]
  [SMulCommClass ℂ N N]

theorem mulL_comp (a b : N) : (mulL N a).comp (mulL N b) = mulL N (a * b) :=
  ContinuousLinearMap.ext fun n => (mul_assoc a b n).symm

theorem mulR_comp (a b : N) : (mulR N b).comp (mulR N a) = mulR N (a * b) :=
  ContinuousLinearMap.ext fun n => mul_assoc n a b

end Mul

variable {G : Type*} [Group G] [TopologicalSpace G] {L : ContinuousLength G}
  {𝒞 : Type*} {N : Type u} {𝒟 : Type*} [NonUnitalNormedRing 𝒞] [NormedSpace ℂ 𝒞]
  [NonUnitalNormedRing N] [NormedSpace ℂ N] [IsScalarTower ℂ N N] [SMulCommClass ℂ N N]
  [NonUnitalNormedRing 𝒟] [NormedSpace ℂ 𝒟] [IsScalarTower ℂ 𝒟 𝒟] [SMulCommClass ℂ 𝒟 𝒟]
  [CompleteSpace 𝒟]

structure TensorHyp (D : CoeffData 𝒞 N 𝒟) (β : IsometricAction ℂ G 𝒞) (ν : IsometricAction ℂ G N)
    (β' : IsometricAction ℂ G 𝒟) : Prop where
  fix (g : G) (b : 𝒞) : β g b = b
  compat (g : G) (φ : 𝒞) (m : N) : β' g (D.ι φ m) = D.ι φ (ν g m)
  approx_left (n : N) (ε : ℝ) : 0 < ε → ∃ u : N, ‖u‖ ≤ 1 ∧ ‖u * n - n‖ < ε
  approx_right (n : N) (ε : ℝ) : 0 < ε → ∃ u : N, ‖u‖ ≤ 1 ∧ ‖n * u - n‖ < ε

namespace BanachCycle

variable (D : CoeffData 𝒞 N 𝒟) {β : IsometricAction ℂ G 𝒞}
  (x : BanachCycle.{w} (IsometricAction.trivial : IsometricAction ℂ G ℂ) β L)
  {ν : IsometricAction ℂ G N} [ν.StronglyContinuous] {β' : IsometricAction ℂ G 𝒟}
  (hyp : TensorHyp D β ν β')

omit [IsScalarTower ℂ N N] [SMulCommClass ℂ N N] [IsScalarTower ℂ 𝒟 𝒟] [SMulCommClass ℂ 𝒟 𝒟]
    [CompleteSpace 𝒟] in
theorem tensor_hL : ∀ v, x.E.left D.e v = v :=
  left_unit_of_dense x.E D.e D.e_mul x.dense_left

omit [IsScalarTower ℂ N N] [SMulCommClass ℂ N N] [IsScalarTower ℂ 𝒟 𝒟] [SMulCommClass ℂ 𝒟 𝒟]
    [CompleteSpace 𝒟] in
theorem tensor_hR : ∀ v, x.E.right D.e v = v :=
  right_unit_of_dense x.E D.e D.mul_e x.dense_right

local notation "𝔼" => D.tensorPair x.E (x.tensor_hL D) (x.tensor_hR D)

omit [IsScalarTower ℂ N N] [SMulCommClass ℂ N N] [IsScalarTower ℂ 𝒟 𝒟] [SMulCommClass ℂ 𝒟 𝒟]
    [CompleteSpace 𝒟] [ν.StronglyContinuous] in
include hyp in
theorem tensor_hUL (g : G) (b : 𝒞) (v : x.E.Left) :
    x.cov.group.leftAction.action g (x.E.left b v) = x.E.left b (x.cov.group.leftAction.action g v) := by
  rw [x.cov.group.left_compatible, hyp.fix]

omit [IsScalarTower ℂ N N] [SMulCommClass ℂ N N] [IsScalarTower ℂ 𝒟 𝒟] [SMulCommClass ℂ 𝒟 𝒟]
    [CompleteSpace 𝒟] [ν.StronglyContinuous] in
include hyp in
theorem tensor_hUR (g : G) (b : 𝒞) (v : x.E.Right) :
    x.cov.group.rightAction.action g (x.E.right b v) =
      x.E.right b (x.cov.group.rightAction.action g v) := by
  rw [x.cov.group.right_compatible, hyp.fix]

def tensorSrc : modPair x.E :=
  ⟨x.cov.sourceOperator 1, mem_modPair_of_isModuleOperator x.E (x.cov.module_operator 1)⟩

def tensorGr : modPair x.E := ⟨x.grading, mem_modPair_of_isModuleOperator x.E x.grading_module⟩

def tensorOpr : modPair x.E := ⟨x.op, mem_modPair_of_isModuleOperator x.E x.op_module⟩

theorem tensorSrc_left_idem :
    commComp x.E.left x.E.left x.E.left (modLL x.E (x.tensorSrc)) (modLL x.E (x.tensorSrc)) =
      modLL x.E (x.tensorSrc) :=
  Subtype.ext (ContinuousLinearMap.ext fun v => by
    show x.cov.left 1 (x.cov.left 1 v) = x.cov.left 1 v
    rw [← x.cov.left_mul, mul_one])

theorem tensorSrc_right_idem :
    commComp x.E.right x.E.right x.E.right (modRL x.E (x.tensorSrc)) (modRL x.E (x.tensorSrc)) =
      modRL x.E (x.tensorSrc) :=
  Subtype.ext (ContinuousLinearMap.ext fun v => by
    show x.cov.right.representation 1 (x.cov.right.representation 1 v) =
      x.cov.right.representation 1 v
    rw [← mul_apply_eq_comp, ← map_mul, mul_one])

def tensorLeftT : N →L[ℂ] (D.Side x.E.left →L[ℂ] D.Side x.E.left) :=
  (D.sideMapT x.E.left x.E.left (modLL x.E (x.tensorSrc))).comp (mulR N)

def tensorRepL : N →L[ℂ] (D.Side x.E.right →L[ℂ] D.Side x.E.right) :=
  (D.sideMapT x.E.right x.E.right (modRL x.E (x.tensorSrc))).comp (mulL N)

omit [IsScalarTower ℂ 𝒟 𝒟] [SMulCommClass ℂ 𝒟 𝒟] [CompleteSpace 𝒟] in
theorem tensorRepL_mul (a b : N) :
    x.tensorRepL D (a * b) = (x.tensorRepL D a).comp (x.tensorRepL D b) := by
  show D.sideMap _ _ _ (mulL N (a * b)) = (D.sideMap _ _ _ (mulL N a)).comp (D.sideMap _ _ _ (mulL N b))
  rw [D.sideMap_comp, x.tensorSrc_right_idem, mulL_comp]

def tensorRep : N →ₙₐ[ℂ] (D.Side x.E.right →L[ℂ] D.Side x.E.right) where
  toFun a := x.tensorRepL D a
  map_smul' c a := map_smul (x.tensorRepL D) c a
  map_zero' := map_zero (x.tensorRepL D)
  map_add' := map_add (x.tensorRepL D)
  map_mul' a b := x.tensorRepL_mul D a b

omit [IsScalarTower ℂ 𝒟 𝒟] [SMulCommClass ℂ 𝒟 𝒟] [CompleteSpace 𝒟] in
theorem norm_tensorLeftT_le (a : N) : ‖x.tensorLeftT D a‖ ≤ ‖a‖ :=
  (D.norm_sideMap_le _ _ _ _).trans ((mul_le_mul ((x.cov.left_bound 1).trans_eq norm_one)
    (norm_mulR_le a) (norm_nonneg _) zero_le_one).trans_eq (one_mul _))

omit [IsScalarTower ℂ 𝒟 𝒟] [SMulCommClass ℂ 𝒟 𝒟] [CompleteSpace 𝒟] in
theorem norm_tensorRep_le (a : N) : ‖x.tensorRep D a‖ ≤ ‖a‖ :=
  (D.norm_sideMap_le _ _ _ _).trans ((mul_le_mul
    ((x.cov.right.representation_bound 1).trans_eq norm_one)
    (norm_mulL_le a) (norm_nonneg _) zero_le_one).trans_eq (one_mul _))

def tensorGroup : WeightedBanachPairAction L 𝔼 β'.toMonoidHom where
  leftAction := D.sideAction x.E.left x.cov.group.leftAction (x.tensor_hUL D hyp) ν
  rightAction := D.sideAction x.E.right x.cov.group.rightAction (x.tensor_hUR D hyp) ν
  left_compatible g a v :=
    D.sideMap_sideAct_apply x.E.left x.E.left (mulL N) (x.tensor_hL D) norm_mulL_le
      (x.tensor_hL D) _ (isoCLM ν g) (isoCLM β' g) (ν g) (hyp.compat g)
      (fun m n => map_mul (ν g) m n) a v
  right_compatible g a v :=
    D.sideMap_sideAct_apply x.E.right x.E.right (mulR N) (x.tensor_hR D) norm_mulR_le
      (x.tensor_hR D) _ (isoCLM ν g) (isoCLM β' g) (ν g) (hyp.compat g)
      (fun m n => map_mul (ν g) n m) a v
  pairing_compatible g v y := by
    have key : ((ContinuousLinearMap.compL ℂ (D.Side x.E.right) (D.Side x.E.right) 𝒟).flip
        (D.sideAt x.E.right x.cov.group.rightAction (x.tensor_hUR D hyp) ν g)).comp
          ((D.tensorPairing x.E).comp
            (D.sideAt x.E.left x.cov.group.leftAction (x.tensor_hUL D hyp) ν g)) =
        (ContinuousLinearMap.compL ℂ (D.Side x.E.right) 𝒟 𝒟 (isoCLM β' g)).comp
          (D.tensorPairing x.E) :=
      D.pair_ext x.E _ _ fun v m w n => by
        show D.tensorPairing x.E
            (D.sideAt x.E.left x.cov.group.leftAction (x.tensor_hUL D hyp) ν g (D.sideTm x.E.left v m))
            (D.sideAt x.E.right x.cov.group.rightAction (x.tensor_hUR D hyp) ν g
              (D.sideTm x.E.right w n)) =
          isoCLM β' g (D.tensorPairing x.E (D.sideTm x.E.left v m) (D.sideTm x.E.right w n))
        rw [D.sideAt_tm, D.sideAt_tm, D.tensorPairing_tm, D.tensorPairing_tm, isoCLM_apply,
          hyp.compat, x.cov.group.pairing_compatible, hyp.fix, map_mul (ν g) m n]
    exact congrArg (fun F : D.Side x.E.left →L[ℂ] D.Side x.E.right →L[ℂ] 𝒟 => F v y) key

theorem tensorGroup_left (g : G) (v : (𝔼).Left) :
    (x.tensorGroup D hyp).leftAction.action g v =
      D.sideAt x.E.left x.cov.group.leftAction (x.tensor_hUL D hyp) ν g v := rfl

theorem tensorGroup_right (g : G) (v : (𝔼).Right) :
    (x.tensorGroup D hyp).rightAction.action g v =
      D.sideAt x.E.right x.cov.group.rightAction (x.tensor_hUR D hyp) ν g v := rfl

def tensorRight : WeightedCovariantRepresentation ν L (𝔼).Right where
  action := (x.tensorGroup D hyp).rightAction
  representation := x.tensorRep D
  representation_bound a := x.norm_tensorRep_le D a
  covariant g a v := by
    have h1 : commComp x.E.right x.E.right x.E.right
        (CoeffData.actComm x.E.right x.cov.group.rightAction (x.tensor_hUR D hyp) g)
          (modRL x.E (x.tensorSrc)) =
        commComp x.E.right x.E.right x.E.right (modRL x.E (x.tensorSrc))
          (CoeffData.actComm x.E.right x.cov.group.rightAction (x.tensor_hUR D hyp) g) :=
      Subtype.ext (ContinuousLinearMap.ext fun y => by
        show x.cov.group.rightAction.action g (x.cov.right.representation 1 y) =
          x.cov.right.representation 1 (x.cov.group.rightAction.action g y)
        have h := x.cov.right.covariant g 1 y
        rw [x.cov.right_group, IsometricAction.trivial_apply] at h
        exact h)
    have h2 : (isoCLM ν g).comp (mulL N a) = (mulL N (ν g a)).comp (isoCLM ν g) :=
      ContinuousLinearMap.ext fun n => map_mul (ν g) a n
    have key : (D.sideMap _ _ (CoeffData.actComm x.E.right x.cov.group.rightAction
        (x.tensor_hUR D hyp) g) (isoCLM ν g)).comp
          (D.sideMap _ _ (modRL x.E (x.tensorSrc)) (mulL N a)) =
        (D.sideMap _ _ (modRL x.E (x.tensorSrc)) (mulL N (ν g a))).comp
          (D.sideMap _ _ (CoeffData.actComm x.E.right x.cov.group.rightAction
            (x.tensor_hUR D hyp) g) (isoCLM ν g)) := by
      rw [D.sideMap_comp, D.sideMap_comp, h1, h2]
    exact congrArg (fun F : D.Side x.E.right →L[ℂ] D.Side x.E.right => F v) key

theorem tensorRight_rep (a : N) (v : (𝔼).Right) :
    (x.tensorRight D hyp).representation a v =
      D.sideMap x.E.right x.E.right (modRL x.E (x.tensorSrc)) (mulL N a) v := rfl

def tensorCov : WeightedPairedCovariance ν β' L 𝔼 where
  group := x.tensorGroup D hyp
  right := x.tensorRight D hyp
  right_group := rfl
  left := x.tensorLeftT D
  left_bound a := x.norm_tensorLeftT_le D a
  left_mul a b v := by
    have key : x.tensorLeftT D (a * b) = (x.tensorLeftT D b).comp (x.tensorLeftT D a) := by
      show D.sideMap _ _ (modLL x.E (x.tensorSrc)) (mulR N (a * b)) =
        (D.sideMap _ _ (modLL x.E (x.tensorSrc)) (mulR N b)).comp
          (D.sideMap _ _ (modLL x.E (x.tensorSrc)) (mulR N a))
      rw [D.sideMap_comp, x.tensorSrc_left_idem, mulR_comp]
    exact congrArg (fun F : D.Side x.E.left →L[ℂ] D.Side x.E.left => F v) key
  left_covariance g a v := by
    have h1 : commComp x.E.left x.E.left x.E.left
        (CoeffData.actComm x.E.left x.cov.group.leftAction (x.tensor_hUL D hyp) g)
          (modLL x.E (x.tensorSrc)) =
        commComp x.E.left x.E.left x.E.left (modLL x.E (x.tensorSrc))
          (CoeffData.actComm x.E.left x.cov.group.leftAction (x.tensor_hUL D hyp) g) :=
      Subtype.ext (ContinuousLinearMap.ext fun y => by
        show x.cov.group.leftAction.action g (x.cov.left 1 y) =
          x.cov.left 1 (x.cov.group.leftAction.action g y)
        rw [x.cov.left_covariance, IsometricAction.trivial_apply])
    have h2 : (isoCLM ν g).comp (mulR N a) = (mulR N (ν g a)).comp (isoCLM ν g) :=
      ContinuousLinearMap.ext fun n => map_mul (ν g) n a
    have key : (D.sideMap _ _ (CoeffData.actComm x.E.left x.cov.group.leftAction
        (x.tensor_hUL D hyp) g) (isoCLM ν g)).comp
          (D.sideMap _ _ (modLL x.E (x.tensorSrc)) (mulR N a)) =
        (D.sideMap _ _ (modLL x.E (x.tensorSrc)) (mulR N (ν g a))).comp
          (D.sideMap _ _ (CoeffData.actComm x.E.left x.cov.group.leftAction
            (x.tensor_hUL D hyp) g) (isoCLM ν g)) := by
      rw [D.sideMap_comp, D.sideMap_comp, h1, h2]
    exact congrArg (fun F : D.Side x.E.left →L[ℂ] D.Side x.E.left => F v) key
  module_operator a :=
    D.isModuleOperator_tensorOp x.E (x.tensor_hL D) (x.tensor_hR D) (x.tensorSrc)
      (x.cov.module_operator 1) (mulR N a) (mulL N a) (fun m n => mul_assoc m n a)
      (fun m n => (mul_assoc a n m).symm) (fun m n => mul_assoc m a n)

theorem tensorCov_src (a : N) :
    (x.tensorCov D hyp).sourceOperator a =
      D.tensorOp x.E (x.tensor_hL D) (x.tensor_hR D) (x.tensorSrc) (mulR N a) (mulL N a) := rfl

theorem tensor_compose_src (S : modPair x.E) (a : N) :
    composeOperator (D.tensorOp x.E (x.tensor_hL D) (x.tensor_hR D) S (ContinuousLinearMap.id ℂ N)
      (ContinuousLinearMap.id ℂ N)) ((x.tensorCov D hyp).sourceOperator a) =
      D.tensorOp x.E (x.tensor_hL D) (x.tensor_hR D) (modCompose x.E S (x.tensorSrc))
        (mulR N a) (mulL N a) := by
  rw [tensorCov_src, D.compose_tensorOp, ContinuousLinearMap.comp_id, ContinuousLinearMap.id_comp]

theorem tensor_src_compose (S : modPair x.E) (a : N) :
    composeOperator ((x.tensorCov D hyp).sourceOperator a)
      (D.tensorOp x.E (x.tensor_hL D) (x.tensor_hR D) S (ContinuousLinearMap.id ℂ N)
        (ContinuousLinearMap.id ℂ N)) =
      D.tensorOp x.E (x.tensor_hL D) (x.tensor_hR D) (modCompose x.E (x.tensorSrc) S)
        (mulR N a) (mulL N a) := by
  rw [tensorCov_src, D.compose_tensorOp, ContinuousLinearMap.comp_id, ContinuousLinearMap.id_comp]

include hyp in
omit [IsScalarTower ℂ N N] [SMulCommClass ℂ N N] [IsScalarTower ℂ 𝒟 𝒟] [SMulCommClass ℂ 𝒟 𝒟]
    [CompleteSpace 𝒟] [ν.StronglyContinuous] in
theorem translate_mem_modPair (g : G) (S : modPair x.E) :
    x.cov.group.translate g (S : x.E.Operator) ∈ modPair x.E := by
  have hS := (mem_modPair x.E).mp S.2
  refine (mem_modPair x.E).mpr ⟨fun b v => ?_, fun b v => ?_⟩
  · show x.cov.group.leftAction.action g ((S : x.E.Operator).1
        (x.cov.group.leftAction.action g⁻¹ (x.E.left b v))) =
      x.E.left b (x.cov.group.leftAction.action g ((S : x.E.Operator).1
        (x.cov.group.leftAction.action g⁻¹ v)))
    rw [x.tensor_hUL D hyp, hS.1 b, x.tensor_hUL D hyp]
  · show x.cov.group.rightAction.action g ((S : x.E.Operator).2
        (x.cov.group.rightAction.action g⁻¹ (x.E.right b v))) =
      x.E.right b (x.cov.group.rightAction.action g ((S : x.E.Operator).2
        (x.cov.group.rightAction.action g⁻¹ v)))
    rw [x.tensor_hUR D hyp, hS.2 b, x.tensor_hUR D hyp]

def modTranslate (g : G) (S : modPair x.E) : modPair x.E :=
  ⟨x.cov.group.translate g (S : x.E.Operator), x.translate_mem_modPair D hyp g S⟩

theorem tensor_translate (g : G) (S : modPair x.E) :
    (x.tensorCov D hyp).group.translate g (D.tensorOp x.E (x.tensor_hL D) (x.tensor_hR D) S
      (ContinuousLinearMap.id ℂ N) (ContinuousLinearMap.id ℂ N)) =
      D.tensorOp x.E (x.tensor_hL D) (x.tensor_hR D) (x.modTranslate D hyp g S)
        (ContinuousLinearMap.id ℂ N) (ContinuousLinearMap.id ℂ N) :=
  D.tensorOp_ext x.E (x.tensor_hL D) (x.tensor_hR D)
    (fun v n => by
      show D.sideAt x.E.left x.cov.group.leftAction (x.tensor_hUL D hyp) ν g
          ((D.tensorOp x.E (x.tensor_hL D) (x.tensor_hR D) S (ContinuousLinearMap.id ℂ N)
            (ContinuousLinearMap.id ℂ N)).1
            (D.sideAt x.E.left x.cov.group.leftAction (x.tensor_hUL D hyp) ν g⁻¹
              (D.sideTm x.E.left v n))) = _
      rw [D.sideAt_tm, D.tensorOp_fst_tm, D.sideAt_tm, D.tensorOp_fst_tm,
        ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply, ← ν.mul_apply, mul_inv_cancel,
        ν.one_apply]
      rfl)
    (fun v n => by
      show D.sideAt x.E.right x.cov.group.rightAction (x.tensor_hUR D hyp) ν g
          ((D.tensorOp x.E (x.tensor_hL D) (x.tensor_hR D) S (ContinuousLinearMap.id ℂ N)
            (ContinuousLinearMap.id ℂ N)).2
            (D.sideAt x.E.right x.cov.group.rightAction (x.tensor_hUR D hyp) ν g⁻¹
              (D.sideTm x.E.right v n))) = _
      rw [D.sideAt_tm, D.tensorOp_snd_tm, D.sideAt_tm, D.tensorOp_snd_tm,
        ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply, ← ν.mul_apply, mul_inv_cancel,
        ν.one_apply]
      rfl)

def tensorGen : BanachCycle.{max w u} ν β' L where
  E := 𝔼
  cov := x.tensorCov D hyp
  dense_left := D.dense_sideAct x.E.left (mulL N) (x.tensor_hL D) norm_mulL_le hyp.approx_left
  dense_right := D.dense_sideAct x.E.right (mulR N) (x.tensor_hR D) norm_mulR_le hyp.approx_right
  grading := D.tensorOp x.E (x.tensor_hL D) (x.tensor_hR D) (x.tensorGr)
    (ContinuousLinearMap.id ℂ N) (ContinuousLinearMap.id ℂ N)
  grading_module := D.isModuleOperator_tensorOp x.E (x.tensor_hL D) (x.tensor_hR D) (x.tensorGr)
    x.grading_module _ _ (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
  grading_sq := by
    rw [D.compose_tensorOp, ContinuousLinearMap.id_comp,
      D.tensorOp_eq_of_coe x.E _ _ _ (modId x.E) x.grading_sq, D.tensorOp_id]
  grading_source a := by
    rw [x.tensor_compose_src D hyp, x.tensor_src_compose D hyp]
    exact D.tensorOp_eq_of_coe x.E _ _ _ _ (x.grading_source 1) _ _
  grading_translate g := by
    rw [x.tensor_translate D hyp]
    exact D.tensorOp_eq_of_coe x.E _ _ _ _ (x.grading_translate g) _ _
  op := D.tensorOp x.E (x.tensor_hL D) (x.tensor_hR D) (x.tensorOpr)
    (ContinuousLinearMap.id ℂ N) (ContinuousLinearMap.id ℂ N)
  op_module := D.isModuleOperator_tensorOp x.E (x.tensor_hL D) (x.tensor_hR D) (x.tensorOpr)
    x.op_module _ _ (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
  op_odd := by
    rw [D.compose_tensorOp, D.compose_tensorOp, ContinuousLinearMap.id_comp, ← D.tensorOp_neg]
    exact D.tensorOp_eq_of_coe x.E _ _ _ _ x.op_odd _ _
  defects :=
    { commutator := fun a => by
        rw [x.tensor_compose_src D hyp, x.tensor_src_compose D hyp, ← D.tensorOp_sub]
        exact D.tensorOp_mem_compact x.E _ _ hyp.approx_right _ (x.defects.commutator 1) a
      localizedConjugate := fun g a => by
        rw [x.tensor_translate D hyp, ← D.tensorOp_sub, x.tensor_compose_src D hyp]
        exact D.tensorOp_mem_compact x.E _ _ hyp.approx_right _ (x.defects.localizedConjugate g 1) a
      continuous_localizedConjugate := fun a => by
        have h : (fun g => composeOperator ((x.tensorCov D hyp).group.translate g
            (D.tensorOp x.E (x.tensor_hL D) (x.tensor_hR D) (x.tensorOpr)
              (ContinuousLinearMap.id ℂ N) (ContinuousLinearMap.id ℂ N)) -
            D.tensorOp x.E (x.tensor_hL D) (x.tensor_hR D) (x.tensorOpr)
              (ContinuousLinearMap.id ℂ N) (ContinuousLinearMap.id ℂ N))
            ((x.tensorCov D hyp).sourceOperator a)) = fun g =>
            D.tensorOpL x.E (x.tensor_hL D) (x.tensor_hR D) (mulR N a) (mulL N a)
              (modCompose x.E (x.modTranslate D hyp g (x.tensorOpr) - x.tensorOpr) (x.tensorSrc)) := by
          funext g
          rw [D.tensorOpL_apply]
          rw [x.tensor_translate D hyp, ← D.tensorOp_sub, x.tensor_compose_src D hyp]
        rw [h]
        exact (D.tensorOpL x.E _ _ _ _).continuous.comp
          ((x.defects.continuous_localizedConjugate 1).subtype_mk _) }
  square a := by
    rw [D.compose_tensorOp, ContinuousLinearMap.id_comp, ← D.tensorOp_id, ← D.tensorOp_sub,
      x.tensor_compose_src D hyp]
    exact D.tensorOp_mem_compact x.E _ _ hyp.approx_right _ (x.square 1) a

end BanachCycle

end Bost.Lafforgue
