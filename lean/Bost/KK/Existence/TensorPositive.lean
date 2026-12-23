module

public import Bost.KK.Existence.TensorPairing
public import Bost.KK.Existence.RealRestriction
public import Bost.KK.Existence.RealComplexification
public import Bost.Analytic.HilbertModuleGram
public import Bost.Analytic.HilbertModuleUnitization

@[expose] public noncomputable section

namespace Bost.KK.Existence

open Complex Analytic Statement
open scoped BigOperators CStarAlgebra

section ComplexGram

variable {B C : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [NonUnitalCStarAlgebra C] [PartialOrder C] [StarOrderedRing C]
  (M : HilbertModule ℂ B) (N : HilbertModule ℂ C) (π : B →⋆ₐ[ℂ] N.adjointable)

omit [PartialOrder C] [StarOrderedRing C] in
private theorem sumInner (n : ℕ) (w : Fin n → N.V) :
    (∑ i, ∑ j, N.inner (w i) (w j)) = N.inner (∑ i, w i) (∑ j, w j) := by
  let f : N.V →+ C := ⟨⟨fun x => N.inner x (∑ j, w j), N.inner_zero_left _⟩,
    fun x y => N.inner_add_left x y _⟩
  rw [show N.inner (∑ i, w i) (∑ j, w j) = ∑ i, N.inner (w i) (∑ j, w j) from map_sum f _ _]
  apply Finset.sum_congr rfl
  intro i _
  exact (map_sum (N.innerLinear (w i)) _ _).symm

theorem gram_pairing_positive (n : ℕ) (x : Fin n → M.V) (y : Fin n → N.V) :
    0 ≤ ∑ i, ∑ j, N.inner (y i) ((π (M.inner (x i) (x j))).val (y j)) := by
  obtain ⟨S,hS⟩ := M.gramMatrix_factor x
  have hentry (i j : Fin n) : M.inner (x i) (x j)=∑ k, star (S k i)*S k j := by
    have h := congrArg (fun T : CStarMatrix (Fin n) (Fin n) B => T i j) hS
    simpa only [M.gramMatrix_apply,CStarMatrix.mul_apply,CStarMatrix.star_apply] using h
  let w (k i : Fin n) := (π (S k i)).val (y i)
  have hs (i j : Fin n) : N.inner (y i) ((π (M.inner (x i) (x j))).val (y j))=
      ∑ k, N.inner (w k i) (w k j) := by
    rw [hentry,map_sum]
    let ev : N.adjointable →+ N.V := ⟨⟨fun T => T.val (y j),rfl⟩,fun _ _ => rfl⟩
    have he : ((∑ k, π (star (S k i)*S k j)) : N.adjointable).val (y j)=
        ∑ k, (π (star (S k i)*S k j)).val (y j) := map_sum ev _ _
    rw [he,show N.inner (y i) (∑ k, (π (star (S k i)*S k j)).val (y j))=
      ∑ k, N.inner (y i) ((π (star (S k i)*S k j)).val (y j)) from map_sum (N.innerLinear (y i)) _ _]
    apply Finset.sum_congr rfl
    intro k _
    rw [map_mul,map_star]
    exact ((N.isAdjoint_star (π (S k i))) (y i) ((π (S k j)).val (y j))).symm
  simp only [hs]
  calc 0 ≤ ∑ k, N.inner (∑ i, w k i) (∑ j, w k j) := Finset.sum_nonneg fun k _ => by
        obtain ⟨a,ha⟩ := N.inner_positive (∑ i, w k i)
        rw [ha]; exact star_mul_self_nonneg _
    _ = ∑ k, ∑ i, ∑ j, N.inner (w k i) (w k j) := by simp only [sumInner N]
    _ = ∑ i, ∑ k, ∑ j, N.inner (w k i) (w k j) := Finset.sum_comm
    _ = _ := by apply Finset.sum_congr rfl; intro i _; exact Finset.sum_comm

end ComplexGram

section ComplexRepresentation


open ComplexModule

variable {B C B' C' : Type*} [NonUnitalNormedRing B] [StarRing B] [NormedSpace ℝ B]
  [IsScalarTower ℝ B B] [SMulCommClass ℝ B B]
  [NonUnitalNormedRing C] [StarRing C] [CStarRing C] [NormedSpace ℝ C] [StarModule ℝ C]
  [NonUnitalCStarAlgebra B'] [NonUnitalCStarAlgebra C'] [PartialOrder C'] [StarOrderedRing C']
  (RB : RealForm B B') (RC : RealForm C C') (N : HilbertModule ℝ C) (π : B →⋆ₙₐ[ℝ] N.adjointable)

omit [IsScalarTower ℝ B B] [SMulCommClass ℝ B B] in
theorem representationLiftData : RealForm.LiftData (fun b : B => complexifyAdj RC N (π b)) where
  map_add a b := by apply Subtype.ext; simp only [map_add,AddMemClass.coe_add,complexifyAdj_val,complexify_add]
  map_mul a b := by rw [map_mul,complexifyAdj_mul]
  map_smul r a := by
    apply Subtype.ext
    rw [map_smul]
    exact complexify_smul RC N r (π a).val

def complexRepresentation : B' →⋆ₙₐ[ℂ] (module RC N).adjointable :=
  let f : B' →ₙₐ[ℂ] (module RC N).adjointable := RB.lift (representationLiftData RC N π)
  { f with
    map_star' := RB.lift_star (representationLiftData RC N π) fun a => by rw [map_star,complexify_star] }

omit [IsScalarTower ℝ B B] [SMulCommClass ℝ B B] in
theorem complexRepresentation_ι (a : B) : complexRepresentation RB RC N π (RB.ι a)=complexifyAdj RC N (π a) :=
  RB.lift_ι (representationLiftData RC N π) a

end ComplexRepresentation

section RealGram

open ComplexModule RealComplexification

variable {𝕜 : Type} [RCLike 𝕜] {G B C : Type*} [Group G]
  [NonUnitalNormedRing B] [NormedSpace 𝕜 B] [StarRing B] [CStarRing B] [StarModule 𝕜 B]
  [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)]
  [NonUnitalNormedRing C] [NormedSpace 𝕜 C] [StarRing C] [CStarRing C] [StarModule 𝕜 C]
  [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C] [CompleteSpace C] [Fact (IsCStar 𝕜 C)]
  {β : IsometricAction 𝕜 G B} {γ : IsometricAction 𝕜 G C} (c : KasparovCycle β γ)
  (M : HilbertModule 𝕜 B)

local instance tensorGramBReal : NormedSpace ℝ B := NormedSpace.restrictScalars ℝ 𝕜 _
local instance tensorGramBTower : IsScalarTower ℝ 𝕜 B := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
local instance tensorGramBStar : StarModule ℝ B := RealCStar.starModule_real (𝕜 := 𝕜)
local instance tensorGramBScalarTower : IsScalarTower ℝ B B := ⟨fun r a b => smul_mul_assoc (algebraMap ℝ 𝕜 r) a b⟩
local instance tensorGramBSMulComm : SMulCommClass ℝ B B := ⟨fun r a b => smul_comm (algebraMap ℝ 𝕜 r) a b⟩
local instance tensorGramBIsCStar : Fact (IsCStar ℝ B) := ⟨RealCStar.isCStar_real (Fact.out : IsCStar 𝕜 B)⟩
local instance tensorGramCReal : NormedSpace ℝ C := NormedSpace.restrictScalars ℝ 𝕜 _
local instance tensorGramCTower : IsScalarTower ℝ 𝕜 C := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
local instance tensorGramCStar : StarModule ℝ C := RealCStar.starModule_real (𝕜 := 𝕜)
local instance tensorGramCScalarTower : IsScalarTower ℝ C C := ⟨fun r a b => smul_mul_assoc (algebraMap ℝ 𝕜 r) a b⟩
local instance tensorGramCSMulComm : SMulCommClass ℝ C C := ⟨fun r a b => smul_comm (algebraMap ℝ 𝕜 r) a b⟩
local instance tensorGramCIsCStar : Fact (IsCStar ℝ C) := ⟨RealCStar.isCStar_real (Fact.out : IsCStar 𝕜 C)⟩

local notation "BC" => Cx B
local notation "CC" => Cx C
local notation "U" => Unitization ℂ (Cx B)
local instance tensorGramBCOrder : PartialOrder BC := CStarAlgebra.spectralOrder _
local instance tensorGramBCStarOrder : StarOrderedRing BC := CStarAlgebra.spectralOrderedRing _
local instance tensorGramCCOrder : PartialOrder CC := CStarAlgebra.spectralOrder _
local instance tensorGramCCStarOrder : StarOrderedRing CC := CStarAlgebra.spectralOrderedRing _
local instance tensorGramUOrder : PartialOrder U := CStarAlgebra.spectralOrder _
local instance tensorGramUStarOrder : StarOrderedRing U := CStarAlgebra.spectralOrderedRing _


theorem finite_pairing_positive (n : ℕ) (x : Fin n → M.V) (y : Fin n → c.E.hilbert.V) :
    RealCStar.IsPos (∑ i, ∑ j, c.E.hilbert.inner (y i) (c.representation (M.inner (x i) (x j)) (y j))) := by
  let RB := RealComplexification.realForm (B := B)
  let RC := RealComplexification.realForm (B := C)
  let MR := RealRestriction.module M
  let NR := RealRestriction.module c.E.hilbert
  let MC := ComplexModule.module RB MR
  let NC := ComplexModule.module RC NR
  let πr := RealRestriction.representation c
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

end Bost.KK.Existence

namespace Bost.Analytic.KasparovCycle

open Bost.KK.Existence Bost.KK.Fiber Bost.KK.RealCStar Bost.Statement

variable {𝕜 : Type} [RCLike 𝕜] {G B C : Type*} [Group G]
  [NonUnitalNormedRing B] [NormedSpace 𝕜 B] [StarRing B] [CStarRing B] [StarModule 𝕜 B]
  [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)]
  [NonUnitalNormedRing C] [NormedSpace 𝕜 C] [StarRing C] [CStarRing C] [StarModule 𝕜 C]
  [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C] [CompleteSpace C] [Fact (IsCStar 𝕜 C)]
  {β : IsometricAction 𝕜 G B} {γ : IsometricAction 𝕜 G C} (c : KasparovCycle β γ)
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
  exact finite_pairing_positive c M n x y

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

end Bost.Analytic.KasparovCycle
