module

public import Bost.KK.Graded.ConnectionLimit
public import Bost.KK.Graded.ConnectionEquivariance
public import Bost.KK.Graded.MixedGrade

@[expose] public noncomputable section

open Bost.KK.RealCStar Bost.Statement ContinuousLinearMap

namespace Bost.Analytic.GradedKasparovCycle

variable {G A B C : Type*} [Group G] [TopologicalSpace G]
  [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra C]
  {α : IsometricAction ℂ G A} {β : IsometricAction ℂ G B} {γ : IsometricAction ℂ G C}
  {κA : CoefficientGrading α} {κB : CoefficientGrading β} {κC : CoefficientGrading γ}
  (d : GradedKasparovCycle κA κB) (c : GradedKasparovCycle κB κC)
  [Fact (IsCStar ℂ B)] [Fact (IsCStar ℂ C)]

local notation "M" => d.E.hilbert
local notation "N" => c.E.hilbert
local notation "H" => c.correspondence.tensorHilbert d.E.hilbert
local notation "D" => HilbertModule.adjointable (H)
local notation "T" => c.correspondence.generalTensorCreation d.E.hilbert
local notation "K" => HilbertModule.mixedCompactOperators (N) (H)
local notation "E" => c.correspondence.tensorEquivariant d.E
local notation "F" => c.operator

local instance gradedConnectionNormAlgebra : NormedAlgebra ℝ (N).adjointable :=
  NormedAlgebra.restrictScalars ℝ ℂ _
local instance gradedConnectionNormStar : StarModule ℝ (N).adjointable where
  star_smul r S := by
    change star ((r:ℂ) • S)=(r:ℂ) • star S
    rw [star_smul,Complex.star_def,Complex.conj_ofReal]

theorem exists_scaledHalfConnection [TopologicalSpace.SeparableSpace (M).V] (R : (N).adjointable)
    (hR : IsSelfAdjoint R) (hNorm : ‖R‖≤1)
    (hComm : ∀ b, R.val*c.representation b-c.representation (κB.grade b)*R.val ∈ (N).compactOperators) :
    ∃ Q : D, star Q=Q ∧ ∀ x, Q.val.comp ((T) x)-((T) (d.grading x)).comp R.val ∈ K := by
  have hpNorm : ‖algebraMap ℝ (N).adjointable 1-(1+R)‖≤1 := by
    rw [map_one,sub_add_cancel_left,norm_neg]
    exact hNorm
  have hnNorm : ‖algebraMap ℝ (N).adjointable 1-(1-R)‖≤1 := by
    rw [map_one,sub_sub_cancel]
    exact hNorm
  obtain ⟨u,hu,huu,-,-⟩ := exists_sqrt_of_norm_sub_le ((IsSelfAdjoint.one _).add hR) zero_lt_one hpNorm
  obtain ⟨v,hv,hvv,-,-⟩ := exists_sqrt_of_norm_sub_le ((IsSelfAdjoint.one _).sub hR) zero_lt_one hnNorm
  have hp : IsPos (1+R) := ⟨u,by rw [hu.star_eq,huu]⟩
  have hn : IsPos (1-R) := ⟨v,by rw [hv.star_eq,hvv]⟩
  have hP : IsPos ((1/2:ℂ) • (1+R)) := by
    rw [show (1/2:ℂ)=((1/2:ℝ):ℂ) by norm_num]
    exact IsPos.smul_real (𝕜:=ℂ) hp (by norm_num : (0:ℝ)≤1/2)
  have hQ : IsPos ((1/2:ℂ) • (1-R)) := by
    rw [show (1/2:ℂ)=((1/2:ℝ):ℂ) by norm_num]
    exact IsPos.smul_real (𝕜:=ℂ) hn (by norm_num : (0:ℝ)≤1/2)
  have hcomp : 1-(1/2:ℂ) • (1+R)=(1/2:ℂ) • (1-R) := by module
  have hcomp' : 1-(1/2:ℂ) • (1-R)=(1/2:ℂ) • (1+R) := by module
  obtain ⟨P₀,hH,hConn⟩ := exists_gradedConnectionHalf d c R hComm hP (hcomp.symm ▸ hQ) hQ (hcomp'.symm ▸ hP)
  let Q := P₀+P₀-1
  refine ⟨Q,by dsimp [Q]; rw [star_sub,star_add,hH,star_one],fun x => ?_⟩
  have he : Q.val.comp ((T) x)-((T) (d.grading x)).comp R.val =
      (P₀.val.comp ((T) x)-(1/2:ℂ) • ((T) x+((T) (d.grading x)).comp R.val))+
      (P₀.val.comp ((T) x)-(1/2:ℂ) • ((T) x+((T) (d.grading x)).comp R.val)) := by
    change (P₀.val+P₀.val-1).comp ((T) x)-_ = _
    rw [sub_comp,add_comp,ContinuousLinearMap.one_def,id_comp]
    module
  rw [he]
  exact (K).add_mem (hConn x) (hConn x)

theorem exists_gradedConnection [TopologicalSpace.SeparableSpace (M).V] (hc : star (F)=(F)) :
    ∃ Q : D, star Q=Q ∧ c.GeneralTensorConnection d Q := by
  let r : ℝ := 1+‖(F)‖
  let s : ℂ := (r:ℂ)
  have hr : 0<r := by dsimp [r]; positivity
  have hs : s≠0 := Complex.ofReal_ne_zero.mpr hr.ne'
  let R := s⁻¹ • (F)
  have hR : IsSelfAdjoint R := by
    show star (s⁻¹ • (F))=_
    rw [star_smul,star_inv₀,show star s=s from Complex.conj_ofReal r,hc]
  have hNorm : ‖R‖≤1 := by
    change ‖s⁻¹ • (F)‖≤1
    rw [norm_smul,norm_inv,show ‖s‖=r from Complex.norm_real r |>.trans (Real.norm_of_nonneg hr.le),
      inv_mul_eq_div]
    exact (div_le_one hr).mpr (by dsimp [r]; linarith)
  have hComm (b : B) : R.val*c.representation b-c.representation (κB.grade b)*R.val ∈ (N).compactOperators := by
    change (s⁻¹ • (F).val)*c.representation b-c.representation (κB.grade b)*(s⁻¹ • (F).val) ∈ _
    rw [smul_mul_assoc,mul_smul_comm,←smul_sub]
    exact (N).compactOperators.smul_mem _ (c.compact_commutator b)
  obtain ⟨Q,hQ,hConn⟩ := exists_scaledHalfConnection d c R hR hNorm hComm
  refine ⟨s • Q,?_,fun x => ?_⟩
  · show star (s • Q)=s • Q
    rw [star_smul,show star s=s from Complex.conj_ofReal r,hQ]
  · have he : (s • Q).val.comp ((T) x)-((T) (d.grading x)).comp (F).val =
        s • (Q.val.comp ((T) x)-((T) (d.grading x)).comp R.val) := by
      change (s • Q.val).comp ((T) x)-_ = s • (Q.val.comp ((T) x)-((T) (d.grading x)).comp (s⁻¹ • (F).val))
      rw [smul_comp,comp_smul,smul_sub,smul_smul,mul_inv_cancel₀ hs,one_smul]
    rw [he]
    exact (K).smul_mem _ (hConn x)

theorem oddConnection [β.PreservesStar] [γ.PreservesStar] (Q : D)
    (hQ : star Q=Q) (hConn : c.GeneralTensorConnection d Q) :
    let R : D := (1/2:ℂ) • (Q-(d.tensorModuleGrading c).gradeConj Q)
    star R=R ∧ (d.tensorModuleGrading c).gradeConj R=-R ∧
      c.GeneralTensorConnection d R := by
  let j := d.tensorModuleGrading c
  let τ := j.gradeConjHom
  let R := (1/2:ℂ) • (Q-τ Q)
  have hτ : τ (τ Q)=Q := j.gradeConj_square Q
  refine ⟨?_,?_,fun x => ?_⟩
  · show star ((1/2:ℂ) • (Q-τ Q)) = (1/2:ℂ) • (Q-τ Q)
    rw [star_smul,show star (1/2:ℂ)=1/2 by norm_num,star_sub,← map_star,hQ]
  · show τ ((1/2:ℂ) • (Q-τ Q)) = -((1/2:ℂ) • (Q-τ Q))
    rw [map_smul,map_sub,hτ,← smul_neg,neg_sub]
  · have hK := c.moduleGrading.mixedGradeConj_mem_compact j _
        (hConn (d.grading x))
    have he : c.moduleGrading.mixedGradeConj j
        (Q.val.comp ((T) (d.grading x))-((T) (d.grading (d.grading x))).comp (F).val) =
          (τ Q).val.comp ((T) x)+((T) (d.grading x)).comp (F).val := by
      ext y
      rw [GradedModuleData.mixedGradeConj_apply,sub_apply,comp_apply,comp_apply,map_sub]
      change j.grading (Q.val ((T) (d.grading x) (c.grading y))) -
          j.grading ((T) (d.grading (d.grading x)) ((F).val (c.grading y))) =
        j.grading (Q.val (j.grading ((T) x y))) + ((T) (d.grading x)) ((F).val y)
      have hgrade (u : (M).V) (v : (N).V) :
          j.grading ((T) u v)=(T) (d.grading u) (c.grading v) := tensorGradeMap_creation d c u v
      rw [hgrade,d.grading_square,hgrade,c.operator_odd,c.grading_square,map_neg,sub_neg_eq_add]
    rw [he] at hK
    have h := (K).smul_mem (1/2:ℂ) ((K).sub_mem (hConn x) hK)
    have hEq : R.val.comp ((T) x)-((T) (d.grading x)).comp (F).val =
        (1/2:ℂ) • ((Q.val.comp ((T) x)-((T) (d.grading x)).comp (F).val)-
          ((τ Q).val.comp ((T) x)+((T) (d.grading x)).comp (F).val)) := by
      change ((1/2:ℂ) • (Q.val-(τ Q).val)).comp ((T) x)-_ = _
      rw [smul_comp,sub_comp]
      module
    exact hEq.symm ▸ h

end Bost.Analytic.GradedKasparovCycle
