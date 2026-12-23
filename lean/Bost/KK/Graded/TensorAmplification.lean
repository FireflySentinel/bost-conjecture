module

public import Bost.KK.Graded.TensorModule
public import Bost.KK.RealCStar.Adjointable
public import Bost.KK.RealCStar.Foundation

@[expose] public noncomputable section

namespace Bost.Analytic.KasparovCorrespondence

open Bost.KK.Fiber Bost.KK.RealCStar Bost.Statement ContinuousLinearMap

variable {𝕜 : Type} [RCLike 𝕜] {G B C : Type*} [Group G]
  [NonUnitalNormedRing B] [NormedSpace 𝕜 B] [StarRing B] [CStarRing B] [StarModule 𝕜 B]
  [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)]
  [NonUnitalNormedRing C] [NormedSpace 𝕜 C] [StarRing C] [CStarRing C] [StarModule 𝕜 C]
  [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C] [CompleteSpace C] [Fact (IsCStar 𝕜 C)]
  {β : IsometricAction 𝕜 G B} {γ : IsometricAction 𝕜 G C} (c : KasparovCorrespondence β γ)
  (M : HilbertModule 𝕜 B)

local notation "P" => c.rawTensorPreHilbert M
local notation "H" => c.tensorHilbert M
local notation "D" => M.adjointable

local instance tensorAmpRealAlgebra : NormedAlgebra ℝ D := NormedAlgebra.restrictScalars ℝ 𝕜 _
local instance tensorAmpRealStar : StarModule ℝ D where
  star_smul r S := by
    change star ((r : 𝕜) • S) = (r : 𝕜) • star S
    rw [star_smul,RCLike.star_def,RCLike.conj_ofReal]


def rawAmp (S : D) : c.rawTensor M →ₗ[𝕜] c.rawTensor M :=
  TensorProduct.map S.val.toLinearMap LinearMap.id

omit [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)] [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C] [CompleteSpace C] [Fact (IsCStar 𝕜 C)] [StarModule 𝕜 C] in
@[simp] theorem rawAmp_tmul (S : D) (x : M.V) (y : c.E.hilbert.V) :
    c.rawAmp M S (c.rawInternalTmul M x y)=c.rawInternalTmul M (S.val x) y := rfl

omit [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)] [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C] [CompleteSpace C] [Fact (IsCStar 𝕜 C)] [StarModule 𝕜 C] in
theorem rawAmp_add (S T : D) : c.rawAmp M (S+T)=c.rawAmp M S+c.rawAmp M T := by
  apply TensorProduct.ext'
  intro x y
  change c.rawInternalTmul M (S.val x+T.val x) y=c.rawInternalTmul M (S.val x) y+c.rawInternalTmul M (T.val x) y
  exact TensorProduct.add_tmul _ _ _

omit [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)] [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C] [CompleteSpace C] [Fact (IsCStar 𝕜 C)] [StarModule 𝕜 C] in
theorem rawAmp_smul (r : 𝕜) (S : D) : c.rawAmp M (r • S)=r • c.rawAmp M S := by
  apply TensorProduct.ext'
  intro x y
  change c.rawInternalTmul M (r • S.val x) y=r • c.rawInternalTmul M (S.val x) y
  exact TensorProduct.smul_tmul' _ _ _

omit [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)] [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C] [CompleteSpace C] [Fact (IsCStar 𝕜 C)] [StarModule 𝕜 C] in
theorem rawAmp_zero : c.rawAmp M 0=0 := by
  apply TensorProduct.ext'
  intro x y
  change TensorProduct.tmul 𝕜 (0 : M.V) y=0
  exact TensorProduct.zero_tmul _ _

omit [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)] [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C] [CompleteSpace C] [Fact (IsCStar 𝕜 C)] [StarModule 𝕜 C] in
theorem rawAmp_one : c.rawAmp M 1=LinearMap.id := by
  apply TensorProduct.ext'
  intro x y
  rfl

omit [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)] [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C] [CompleteSpace C] [Fact (IsCStar 𝕜 C)] [StarModule 𝕜 C] in
theorem rawAmp_mul (S T : D) : c.rawAmp M (S*T)=(c.rawAmp M S).comp (c.rawAmp M T) := by
  apply TensorProduct.ext'
  intro x y
  rfl

omit [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)] [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C] [CompleteSpace C] [Fact (IsCStar 𝕜 C)] [StarModule 𝕜 C] in
theorem rawAmp_sub (S T : D) : c.rawAmp M (S-T)=c.rawAmp M S-c.rawAmp M T := by
  have hneg : c.rawAmp M (-T)=-(c.rawAmp M T) := by
    rw [← neg_one_smul 𝕜,← neg_one_smul 𝕜 (c.rawAmp M T),rawAmp_smul]
  rw [sub_eq_add_neg,rawAmp_add,hneg,sub_eq_add_neg]

theorem rawAmp_pair (S : D) (p q : c.rawTensor M) :
    (P).pair (c.rawAmp M S p) q=(P).pair p (c.rawAmp M (star S) q) := by
  change c.rawInternalPairing M (c.rawAmp M S p) q=c.rawInternalPairing M p (c.rawAmp M (star S) q)
  induction p using TensorProduct.inductionOn with
  | tmul x y =>
    induction q using TensorProduct.inductionOn with
    | tmul x' y' =>
      change c.rawInternalPairing M (c.rawAmp M S (c.rawInternalTmul M x y)) (c.rawInternalTmul M x' y')=
        c.rawInternalPairing M (c.rawInternalTmul M x y) (c.rawAmp M (star S) (c.rawInternalTmul M x' y'))
      rw [rawAmp_tmul,rawAmp_tmul,rawInternalPairing_tmul_left,rawInternalPairing_tmul_left,
        rawInternalPairingOn_tmul,rawInternalPairingOn_tmul,M.isAdjoint_star S]
    | add p q hp hq => rw [map_add,rawInternalPairing_add_right,rawInternalPairing_add_right,hp,hq]
  | add p q hp hq => rw [map_add,rawInternalPairing_add_left,rawInternalPairing_add_left,hp,hq]

theorem rawAmp_bound (S : D) (p : c.rawTensor M) :
    ‖(P).pair (c.rawAmp M S p) (c.rawAmp M S p)‖≤‖S‖^2*‖(P).pair p p‖ := by
  rcases subsingleton_or_nontrivial ↥(M.adjointable) with htr | hntr
  · have hS : S=0 := Subsingleton.elim _ _
    have hzero : c.rawAmp M S p = 0 := by rw [hS,rawAmp_zero,LinearMap.zero_apply]
    have hp : (P).pair (c.rawAmp M S p) (c.rawAmp M S p)=0 := by
      change c.rawInternalPairing M (c.rawAmp M S p) (c.rawAmp M S p)=0
      rw [hzero]
      exact map_zero (c.rawPairingRightLin M 0)
    rw [hp,norm_zero]
    exact mul_nonneg (sq_nonneg _) (norm_nonneg _)
  let : Nontrivial ↥(M.adjointable) := hntr
  let A := algebraMap ℝ D ‖star S*S‖-star S*S
  have hA : Pos A := pos_algebraMap_norm_sub (IsSelfAdjoint.star_mul_self S)
  obtain ⟨Q,hQ,hQQ,-⟩ := hA.sqrt (adjointable_specReal M)
  have hQ' : star Q*Q=A := by rw [hQ.1.star_eq,hQQ]
  have hmul (R : D) : (P).pair (c.rawAmp M R p) (c.rawAmp M R p)=(P).pair p (c.rawAmp M (star R*R) p) := by
    rw [rawAmp_pair,rawAmp_mul,LinearMap.comp_apply]
  have htr : c.rawAmp M A p=((‖S‖^2 : ℝ) : 𝕜) • p-c.rawAmp M (star S*S) p := by
    dsimp only [A]
    rw [rawAmp_sub,LinearMap.sub_apply,Algebra.algebraMap_eq_smul_one,show (‖star S*S‖ : ℝ) • (1:D) =
      ((‖star S*S‖ : ℝ) : 𝕜) • (1:D) from rfl,rawAmp_smul,rawAmp_one,LinearMap.smul_apply,LinearMap.id_apply,
      CStarRing.norm_star_mul_self,← pow_two]
  have hh : IsPos (((‖S‖^2 : ℝ) : 𝕜) • (P).pair p p-(P).pair (c.rawAmp M S p) (c.rawAmp M S p)) := by
    have h := (P).pair_nonneg (c.rawAmp M Q p)
    rw [hmul Q,hQ'] at h
    have heq : (P).pair p (c.rawAmp M A p) = ((‖S‖^2 : ℝ) : 𝕜) • (P).pair p p-(P).pair (c.rawAmp M S p) (c.rawAmp M S p) := by
      change c.rawPairingRightLin M p (c.rawAmp M A p) = _
      rw [htr,map_sub,map_smul]
      exact congrArg (((‖S‖^2 : ℝ) : 𝕜) • (P).pair p p - ·) (hmul S).symm
    exact heq ▸ h
  have h := IsPos.norm_le (Fact.out : IsCStar 𝕜 C) ((P).pair_nonneg (c.rawAmp M S p)) hh
  rw [norm_smul,RCLike.norm_ofReal,abs_of_nonneg (sq_nonneg _)] at h
  exact h

def tensorAmp (S : D) : (H).adjointable where
  val := (P).extend (P) (c.rawAmp M S) ‖S‖ (norm_nonneg _) (c.rawAmp_bound M S)
  property := ⟨(P).extend (P) (c.rawAmp M (star S)) ‖star S‖ (norm_nonneg _) (c.rawAmp_bound M (star S)),
    (P).inner_extend_adjoint (P) _ _ _ _ _ _ _ _ (c.rawAmp_pair M S)⟩

theorem tensorAmp_creation (S : D) (x : M.V) (y : c.E.hilbert.V) :
    (c.tensorAmp M S).val (c.generalTensorCreation M x y)=c.generalTensorCreation M (S.val x) y := by
  change (P).extend (P) (c.rawAmp M S) ‖S‖ (norm_nonneg _) _ ((P).embed (c.rawInternalTmul M x y))=
    (P).embed (c.rawInternalTmul M (S.val x) y)
  exact ((P).extend_embed (P) _ _ _ _ _).trans (congrArg (P).embed (c.rawAmp_tmul M S x y))

end Bost.Analytic.KasparovCorrespondence
