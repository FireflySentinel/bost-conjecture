module

public import Bost.Analytic.InternalTensorGrading
public import Bost.Analytic.InternalTensorGeneralConnection
public import Bost.Analytic.HilbertModuleMixedIdeal

@[expose] public section

noncomputable section
open ContinuousLinearMap TopologicalSpace

namespace Bost.Analytic.KasparovCycle

variable {G B C : Type*} [Group G] [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    [NonUnitalCStarAlgebra C] [PartialOrder C] [StarOrderedRing C]
    {β : IsometricAction ℂ G B} {γ : IsometricAction ℂ G C} (c : KasparovCycle β γ)
    (hunit : c.representation 1 = 1) (M : HilbertModule ℂ B)

local notation "N" => c.E.hilbert
local notation "T" => c.internalTensorHilbertModule hunit M

abbrev connectionColumn (x : M.V) : (N).V →L[ℂ] (T).V :=
  c.tensorCreation hunit M x

local notation "J" => c.connectionColumn hunit M


theorem exists_selfAdjointGradedConnectionOfOperator [SeparableSpace M.V] (S : (N).adjointable)
    (hF : IsSelfAdjoint S) (hComm : ∀ b : B, S.val*c.representation b-c.representation b*S.val ∈ (N).compactOperators)
    (hOddS : c.grading*S=-(S*c.grading))
    (Γ : M.adjointable) (hΓstar : star Γ=Γ) (hΓsq : Γ*Γ=1) :
    ∃ Q : (T).adjointable, IsSelfAdjoint Q ∧
      c.internalTensorGrading hunit M Γ * Q = -(Q * c.internalTensorGrading hunit M Γ) ∧
      ∀ x, Q.val.comp ((J) x)-((J) (Γ.val x)).comp S.val ∈ (N).mixedCompactOperators (T) := by
  obtain ⟨H,hH,hConnection⟩ := c.exists_selfAdjointConnectionOfBounded hunit M S hF hComm
  let A := c.completedAmplificationHom hunit M Γ
  let D := c.internalTensorGrading hunit M Γ
  let d := c.grading.val
  let F := S.val
  let r : ℂ := ((1/2 : ℝ) : ℂ)
  let K : (T).adjointable := r • (A*H+H*A)
  let Q : (T).adjointable := r • (K-D*K*D)
  have hrStar : star r=r := by unfold r; rw [Complex.star_def,Complex.conj_ofReal]
  have hrAdd : r+r=1 := by unfold r; norm_num
  have hAStar : star A=A := by unfold A; rw [← map_star,hΓstar]
  have hDStar : star D=D := c.internalTensorGrading_star hunit M Γ hΓstar
  have hDSquare : D*D=1 := c.internalTensorGrading_square hunit M Γ hΓsq
  have hKStar : star K=K := by
    unfold K
    rw [star_smul,hrStar,star_add,star_mul,star_mul,hAStar,hH.star_eq,add_comm]
  have hQStar : star Q=Q := by
    unfold Q
    rw [star_smul,hrStar,star_sub,hKStar,star_mul,star_mul,hDStar,hKStar,mul_assoc]
  have hOdd : D*Q = -(Q*D) := by
    have h₁ : D*(D*K*D) = K*D := by
      calc
        _ = (D*D)*K*D := by simp only [mul_assoc]
        _ = _ := by rw [hDSquare,one_mul]
    have h₂ : D*K*D*D = D*K := by rw [mul_assoc (D*K),hDSquare,mul_one]
    unfold Q
    rw [mul_smul_comm,smul_mul_assoc,mul_sub,sub_mul,h₁,h₂,← smul_neg]
    abel
  refine ⟨Q,hQStar,hOdd,fun x => ?_⟩
  let I := (N).mixedCompactOperators (T)
  have hA (y : M.V) : A.val.comp ((J) y) = (J) (Γ.val y) := by
    apply ContinuousLinearMap.ext
    exact c.completedAmplificationOn_creation hunit M Γ y
  have hD (y : M.V) : D.val.comp ((J) y) = ((J) (Γ.val y)).comp d := by
    apply ContinuousLinearMap.ext
    exact c.internalTensorGrading_creation hunit M Γ y
  have hΓx (y : M.V) : Γ.val (Γ.val y) = y :=
    congrArg (fun S : M.adjointable => S.val y) hΓsq
  have hK (y : M.V) : K.val.comp ((J) y)-((J) (Γ.val y)).comp F ∈ I := by
    have hPost : A.val.comp (H.val.comp ((J) y)-((J) y).comp F) ∈ I :=
      (N).adjointable_postcomp_mixedCompact (T) A (hConnection y)
    have hSum := I.smul_mem r (I.add_mem hPost (hConnection (Γ.val y)))
    have hEq : K.val.comp ((J) y)-((J) (Γ.val y)).comp F =
        r • (A.val.comp (H.val.comp ((J) y)-((J) y).comp F)+
          (H.val.comp ((J) (Γ.val y))-((J) (Γ.val y)).comp F)) := by
      let U := A.val.comp (H.val.comp ((J) y))
      let V := H.val.comp ((J) (Γ.val y))
      let L := ((J) (Γ.val y)).comp F
      have hL : L=r • L+r • L := by rw [← add_smul,hrAdd,one_smul]
      calc
        _ = r • (U+V)-L := by
          change (r • (A.val.comp H.val+H.val.comp A.val)).comp ((J) y)-L = _
          simp only [smul_comp,add_comp,ContinuousLinearMap.comp_assoc,hA,U,V]
        _ = r • (U+V)-(r • L+r • L) := congrArg (fun l => r • (U+V)-l) hL
        _ = r • ((U-L)+(V-L)) := by simp only [smul_add,smul_sub]; abel
        _ = _ := by
          simp only [U,V,L,comp_sub,← ContinuousLinearMap.comp_assoc A.val ((J) y) F,hA]
    rw [hEq]
    exact hSum
  have hdF : d.comp (F.comp d) = -F := by
    change c.grading.val*(S.val*c.grading.val) = -S.val
    have h := congrArg Subtype.val hOddS
    have hs := congrArg Subtype.val c.grading_square
    change c.grading.val*S.val = -(S.val*c.grading.val) at h
    change c.grading.val*c.grading.val = 1 at hs
    rw [← mul_assoc,h,neg_mul,mul_assoc,hs,mul_one]
  have hDC : (D*K*D).val.comp ((J) x)+((J) (Γ.val x)).comp F ∈ I := by
    have hi := (N).adjointable_precomp_mixedCompact (T) c.grading (hK (Γ.val x))
    have hi' := (N).adjointable_postcomp_mixedCompact (T) D hi
    have hEq : D.val.comp ((K.val.comp ((J) (Γ.val x))-
        ((J) (Γ.val (Γ.val x))).comp F).comp d) =
          (D*K*D).val.comp ((J) x)+((J) (Γ.val x)).comp F := by
      have hComp : D.val.comp ((K.val.comp ((J) (Γ.val x))).comp d) =
          (D*K*D).val.comp ((J) x) := by
        change _ = ((D.val.comp K.val).comp D.val).comp ((J) x)
        simp only [ContinuousLinearMap.comp_assoc,hD]
      have hDL : D.val.comp ((((J) x).comp F).comp d) = -(((J) (Γ.val x)).comp F) := by
        rw [ContinuousLinearMap.comp_assoc ((J) x),← ContinuousLinearMap.comp_assoc D.val,
          hD,ContinuousLinearMap.comp_assoc,hdF,comp_neg]
      rw [sub_comp,comp_sub,hΓx,hComp,hDL,sub_neg_eq_add]
    rw [← hEq]
    exact hi'
  have hEq : Q.val.comp ((J) x)-((J) (Γ.val x)).comp F =
      r • ((K.val.comp ((J) x)-((J) (Γ.val x)).comp F)-
        ((D*K*D).val.comp ((J) x)+((J) (Γ.val x)).comp F)) := by
    change (r • (K.val-(D*K*D).val)).comp ((J) x)-_ = _
    rw [smul_comp,sub_comp]
    let L := ((J) (Γ.val x)).comp F
    change r • (K.val.comp ((J) x)-(D*K*D).val.comp ((J) x))-L =
      r • ((K.val.comp ((J) x)-L)-((D*K*D).val.comp ((J) x)+L))
    have hL : L=r • L+r • L := by rw [← add_smul,hrAdd,one_smul]
    calc
      _ = r • (K.val.comp ((J) x)-(D*K*D).val.comp ((J) x))-(r • L+r • L) :=
        congrArg (fun l => r • (K.val.comp ((J) x)-(D*K*D).val.comp ((J) x))-l) hL
      _ = _ := by simp only [smul_add,smul_sub]; abel
  rw [hEq]
  exact I.smul_mem r (I.sub_mem (hK x) hDC)

theorem exists_selfAdjointGradedConnectionOfBounded [SeparableSpace M.V] (hF : IsSelfAdjoint c.operator)
    (Γ : M.adjointable) (hΓstar : star Γ=Γ) (hΓsq : Γ*Γ=1) :
    ∃ Q : (T).adjointable, IsSelfAdjoint Q ∧
      c.internalTensorGrading hunit M Γ * Q = -(Q * c.internalTensorGrading hunit M Γ) ∧
      ∀ x, Q.val.comp ((J) x)-((J) (Γ.val x)).comp c.operator.val ∈ (N).mixedCompactOperators (T) :=
  c.exists_selfAdjointGradedConnectionOfOperator hunit M c.operator hF c.compact_commutator
    c.operator_odd Γ hΓstar hΓsq

theorem exists_selfAdjointGradedConnection [SeparableSpace M.V] (hF : IsSelfAdjoint c.operator)
    (_hNorm : ‖c.operator‖ ≤ 1) (Γ : M.adjointable) (hΓstar : star Γ=Γ) (hΓsq : Γ*Γ=1) :
    ∃ Q : (T).adjointable, IsSelfAdjoint Q ∧
      c.internalTensorGrading hunit M Γ * Q = -(Q * c.internalTensorGrading hunit M Γ) ∧
      ∀ x, Q.val.comp ((J) x)-((J) (Γ.val x)).comp c.operator.val ∈ (N).mixedCompactOperators (T) :=
  c.exists_selfAdjointGradedConnectionOfBounded hunit M hF Γ hΓstar hΓsq

end Bost.Analytic.KasparovCycle
