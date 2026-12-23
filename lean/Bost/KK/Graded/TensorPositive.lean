module

public import Bost.KK.Graded.TensorPairing
public import Bost.KK.Existence.TensorPositive

@[expose] public noncomputable section

namespace Bost.Analytic.KasparovCorrespondence

open Bost.KK.Existence Bost.KK Bost.Analytic Bost.Statement

section RealGram

open ComplexModule RealComplexification

variable {𝕜 : Type} [RCLike 𝕜] {G B C : Type*} [Group G]
  [NonUnitalNormedRing B] [NormedSpace 𝕜 B] [StarRing B] [CStarRing B] [StarModule 𝕜 B]
  [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)]
  [NonUnitalNormedRing C] [NormedSpace 𝕜 C] [StarRing C] [CStarRing C] [StarModule 𝕜 C]
  [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C] [CompleteSpace C] [Fact (IsCStar 𝕜 C)]
  {β : IsometricAction 𝕜 G B} {γ : IsometricAction 𝕜 G C} (c : KasparovCorrespondence β γ)
  (M : HilbertModule 𝕜 B)

local instance gradedTensorGramBReal : NormedSpace ℝ B := NormedSpace.restrictScalars ℝ 𝕜 _
local instance gradedTensorGramBTower : IsScalarTower ℝ 𝕜 B := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
local instance gradedTensorGramBStar : StarModule ℝ B := RealCStar.starModule_real (𝕜 := 𝕜)
local instance gradedTensorGramBScalarTower : IsScalarTower ℝ B B := ⟨fun r a b => smul_mul_assoc (algebraMap ℝ 𝕜 r) a b⟩
local instance gradedTensorGramBSMulComm : SMulCommClass ℝ B B := ⟨fun r a b => smul_comm (algebraMap ℝ 𝕜 r) a b⟩
local instance gradedTensorGramBIsCStar : Fact (IsCStar ℝ B) := ⟨RealCStar.isCStar_real (Fact.out : IsCStar 𝕜 B)⟩
local instance gradedTensorGramCReal : NormedSpace ℝ C := NormedSpace.restrictScalars ℝ 𝕜 _
local instance gradedTensorGramCTower : IsScalarTower ℝ 𝕜 C := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
local instance gradedTensorGramCStar : StarModule ℝ C := RealCStar.starModule_real (𝕜 := 𝕜)
local instance gradedTensorGramCScalarTower : IsScalarTower ℝ C C := ⟨fun r a b => smul_mul_assoc (algebraMap ℝ 𝕜 r) a b⟩
local instance gradedTensorGramCSMulComm : SMulCommClass ℝ C C := ⟨fun r a b => smul_comm (algebraMap ℝ 𝕜 r) a b⟩
local instance gradedTensorGramCIsCStar : Fact (IsCStar ℝ C) := ⟨RealCStar.isCStar_real (Fact.out : IsCStar 𝕜 C)⟩

local notation "BC" => Cx B
local notation "CC" => Cx C
local notation "U" => Unitization ℂ (Cx B)
local instance gradedTensorGramBCOrder : PartialOrder BC := CStarAlgebra.spectralOrder _
local instance gradedTensorGramBCStarOrder : StarOrderedRing BC := CStarAlgebra.spectralOrderedRing _
local instance gradedTensorGramCCOrder : PartialOrder CC := CStarAlgebra.spectralOrder _
local instance gradedTensorGramCCStarOrder : StarOrderedRing CC := CStarAlgebra.spectralOrderedRing _
local instance gradedTensorGramUOrder : PartialOrder U := CStarAlgebra.spectralOrder _
local instance gradedTensorGramUStarOrder : StarOrderedRing U := CStarAlgebra.spectralOrderedRing _


theorem finite_pairing_positive (n : ℕ) (x : Fin n → M.V) (y : Fin n → c.E.hilbert.V) :
    RealCStar.IsPos (∑ i, ∑ j, c.E.hilbert.inner (y i) (c.representation (M.inner (x i) (x j)) (y j))) := by
  let RB := RealComplexification.realForm (B := B)
  let RC := RealComplexification.realForm (B := C)
  let MR := RealRestriction.module M
  let NR := RealRestriction.module c.E.hilbert
  let MC := ComplexModule.module RB MR
  let NC := ComplexModule.module RC NR
  let : NormedSpace ℝ c.E.hilbert.V := NormedSpace.restrictScalars ℝ 𝕜 _
  let : IsScalarTower ℝ 𝕜 c.E.hilbert.V := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  let πr : B →⋆ₙₐ[ℝ] NR.adjointable :=
    { toFun := fun a => ⟨(c.representation a).restrictScalars ℝ,
        (c.representation (star a)).restrictScalars ℝ,c.representation_star a⟩
      map_zero' := Subtype.ext (ContinuousLinearMap.ext fun x => congrArg (fun T => T x) (map_zero c.representation))
      map_add' a b := Subtype.ext (ContinuousLinearMap.ext fun x => congrArg (fun T => T x) (map_add c.representation a b))
      map_mul' a b := Subtype.ext (ContinuousLinearMap.ext fun x => congrArg (fun T => T x) (map_mul c.representation a b))
      map_smul' r a := Subtype.ext (ContinuousLinearMap.ext fun x => congrArg (fun T => T x) (map_smul c.representation (r : 𝕜) a))
      map_star' a := by
        let T : NR.adjointable := ⟨(c.representation a).restrictScalars ℝ,
          (c.representation (star a)).restrictScalars ℝ,c.representation_star a⟩
        have h : NR.IsAdjoint T.val ((c.representation (star a)).restrictScalars ℝ) :=
          fun x y => c.representation_star a x y
        exact Subtype.ext ((NR.isAdjoint_star T).unique h).symm }
  let πc := complexRepresentation RB RC NR πr
  let πu : U →⋆ₐ[ℂ] NC.adjointable := Unitization.starLift πc
  let xu (i : Fin n) := realEmbed RB MR (x i)
  let yu (i : Fin n) := realEmbed RC NR (y i)
  have hπ (b : B) (v : NR.V) : (πu (RB.ι b : U)).val (realEmbed RC NR v)=
      realEmbed RC NR ((πr b).val v) := by
    have he : πu (RB.ι b : U)=πc (RB.ι b) := congrArg (fun f => f (RB.ι b)) (Unitization.starLift.symm_apply_apply πc)
    rw [he,show πc (RB.ι b)=complexifyAdj RC NR (πr b) from complexRepresentation_ι RB RC NR πr b,
      complexifyAdj_val,complexify_realEmbed]
  have hGram := gram_pairing_positive MC.unitizedHilbertModule NC πu n xu yu
  let p := ∑ i, ∑ j, c.E.hilbert.inner (y i) (c.representation (M.inner (x i) (x j)) (y j))
  have hEq : RC.ι p=∑ i, ∑ j, NC.inner (yu i) ((πu (MC.unitizedHilbertModule.inner (xu i) (xu j))).val (yu j)) := by
    dsimp only [p]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j _
    change RC.ι (c.E.hilbert.inner (y i) (c.representation (M.inner (x i) (x j)) (y j))) =
      NC.inner (realEmbed RC NR (y i)) ((πu ((MC.inner (xu i) (xu j)) : U)).val (realEmbed RC NR (y j)))
    rw [show MC.inner (xu i) (xu j)=RB.ι (M.inner (x i) (x j)) from inner_realEmbed RB MR (x i) (x j),hπ,
      inner_realEmbed]
    rfl
  have hp : 0 ≤ RC.ι p := by rw [hEq]; exact hGram
  obtain ⟨a,ha⟩ := RC.exists_eq_ι_star_mul_self hp (RC.conj_ι p)
  exact ⟨a,RC.ι_injective ha⟩

end RealGram
end Bost.Analytic.KasparovCorrespondence

namespace Bost.Analytic.KasparovCorrespondence

open Bost.KK.Existence Bost.KK.Fiber Bost.KK.RealCStar Bost.Statement

variable {𝕜 : Type} [RCLike 𝕜] {G B C : Type*} [Group G]
  [NonUnitalNormedRing B] [NormedSpace 𝕜 B] [StarRing B] [CStarRing B] [StarModule 𝕜 B]
  [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)]
  [NonUnitalNormedRing C] [NormedSpace 𝕜 C] [StarRing C] [CStarRing C] [StarModule 𝕜 C]
  [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C] [CompleteSpace C] [Fact (IsCStar 𝕜 C)]
  {β : IsometricAction 𝕜 G B} {γ : IsometricAction 𝕜 G C} (c : KasparovCorrespondence β γ)
  (M : HilbertModule 𝕜 B)

def rawPairingRightLin (p : c.rawTensor M) : c.rawTensor M →ₗ[𝕜] C where
  toFun := c.rawInternalPairing M p
  map_add' := c.rawInternalPairing_add_right M p
  map_smul' r q := c.rawInternalPairing_smul_right M r p q

def rawPairingAddLeft (q : c.rawTensor M) : c.rawTensor M →+ C where
  toFun := fun p => c.rawInternalPairing M p q
  map_zero' := by rw [rawInternalPairing,map_zero,star_zero]
  map_add' p p' := c.rawInternalPairing_add_left M p p' q

omit [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)] [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C] [CompleteSpace C] [Fact (IsCStar 𝕜 C)] in
theorem rawPairing_sum_tmul (n : ℕ) (x : Fin n → M.V) (y : Fin n → c.E.hilbert.V) :
    c.rawInternalPairing M (∑ i, c.rawInternalTmul M (x i) (y i)) (∑ j, c.rawInternalTmul M (x j) (y j))=
      ∑ i, ∑ j, c.E.hilbert.inner (y i) (c.representation (M.inner (x i) (x j)) (y j)) := by
  rw [show c.rawInternalPairing M (∑ i, c.rawInternalTmul M (x i) (y i)) (∑ j, c.rawInternalTmul M (x j) (y j))=
      ∑ i, c.rawInternalPairing M (c.rawInternalTmul M (x i) (y i)) (∑ j, c.rawInternalTmul M (x j) (y j)) from
    map_sum (c.rawPairingAddLeft M _) _ _]
  apply Finset.sum_congr rfl
  intro i _
  rw [show c.rawInternalPairing M (c.rawInternalTmul M (x i) (y i)) (∑ j, c.rawInternalTmul M (x j) (y j))=
      ∑ j, c.rawInternalPairing M (c.rawInternalTmul M (x i) (y i)) (c.rawInternalTmul M (x j) (y j)) from
    map_sum (c.rawPairingRightLin M _) _ _]
  simp only [rawInternalPairing_tmul_left,rawInternalPairingOn_tmul]

theorem rawPairing_nonneg (p : c.rawTensor M) : IsPos (c.rawInternalPairing M p p) := by
  obtain ⟨n,x,y,rfl⟩ := TensorProduct.exists_sum_tmul_eq p
  change IsPos (c.rawInternalPairing M (∑ i, c.rawInternalTmul M (x i) (y i))
    (∑ i, c.rawInternalTmul M (x i) (y i)))
  rw [c.rawPairing_sum_tmul M]
  exact KasparovCorrespondence.finite_pairing_positive c M n x y

def rawTensorPreHilbert : PreHilbert 𝕜 C where
  X := c.rawTensor M
  pair := c.rawPairingRightLin M
  pair_star := c.rawInternalPairing_star M
  pair_nonneg := c.rawPairing_nonneg M
  right := {
    toFun := c.rawInternalRight M
    map_add' := c.rawInternalRight_add M
    map_smul' r b := c.rawInternalRight_smul M r b }
  right_mul b d x := congrArg (fun T : c.rawTensor M →ₗ[𝕜] c.rawTensor M => T x) (c.rawInternalRight_mul M b d)
  pair_right := c.rawInternalPairing_right M

end Bost.Analytic.KasparovCorrespondence
