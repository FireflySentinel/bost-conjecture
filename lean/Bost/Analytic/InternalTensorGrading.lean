module

public import Bost.Analytic.InternalTensorSecondProjection

@[expose] public section

noncomputable section
open ContinuousLinearMap

namespace Bost.Analytic.KasparovCycle

variable {G B C : Type*} [Group G] [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    [NonUnitalCStarAlgebra C] [PartialOrder C] [StarOrderedRing C]
    {β : IsometricAction ℂ G B} {γ : IsometricAction ℂ G C} (c : KasparovCycle β γ)
    (hunit : c.representation 1 = 1) (M : HilbertModule ℂ B)

local notation "N" => c.E.hilbert
local notation "T" => c.internalTensorHilbertModule hunit M


def evenProjection : (N).adjointable :=
  ((1/2 : ℝ) : ℂ) • (1 + c.grading)

omit [PartialOrder B] [StarOrderedRing B] [PartialOrder C] [StarOrderedRing C] in
theorem evenProjection_star : star c.evenProjection = c.evenProjection := by
  unfold evenProjection
  rw [star_smul,Complex.star_def,Complex.conj_ofReal,star_add,star_one,c.grading_star]

omit [PartialOrder B] [StarOrderedRing B] [PartialOrder C] [StarOrderedRing C] in
theorem evenProjection_square : c.evenProjection * c.evenProjection = c.evenProjection := by
  let r : ℂ := ((1/2 : ℝ) : ℂ)
  unfold evenProjection
  change (r • (1+c.grading))*(r • (1+c.grading)) = r • (1+c.grading)
  simp only [smul_mul_assoc,mul_smul_comm,add_mul,mul_add,one_mul,mul_one,c.grading_square]
  have h : r • ((1 : (N).adjointable)+c.grading)+r • (c.grading+1) = 1+c.grading := by
    rw [add_comm c.grading 1,← add_smul,show r+r=1 by unfold r; norm_num,one_smul]
  rw [h]

omit [PartialOrder B] [StarOrderedRing B] [PartialOrder C] [StarOrderedRing C] in
theorem evenProjection_commutes (b : B) :
    c.evenProjection.val * c.representation b = c.representation b * c.evenProjection.val := by
  change (((1/2 : ℝ) : ℂ) • (1+c.grading.val))*c.representation b =
    c.representation b*(((1/2 : ℝ) : ℂ) • (1+c.grading.val))
  rw [smul_mul_assoc,mul_smul_comm,add_mul,mul_add,one_mul,mul_one,c.representation_even]

def secondEvenProjection : (T).adjointable :=
  c.completedSecondProjection hunit M c.evenProjection (c.evenProjection_commutes)
    c.evenProjection_star c.evenProjection_square

def secondTensorGrading : (T).adjointable :=
  c.secondEvenProjection hunit M+c.secondEvenProjection hunit M-1

theorem secondTensorGrading_star :
    star (c.secondTensorGrading hunit M) = c.secondTensorGrading hunit M := by
  have hp : IsSelfAdjoint (c.secondEvenProjection hunit M) :=
    c.completedSecondProjection_isSelfAdjoint hunit M c.evenProjection (c.evenProjection_commutes)
      c.evenProjection_star c.evenProjection_square
  unfold secondTensorGrading
  rw [star_sub,star_add,hp.star_eq,star_one]

theorem secondTensorGrading_square :
    c.secondTensorGrading hunit M * c.secondTensorGrading hunit M = 1 := by
  let P := c.secondEvenProjection hunit M
  have hP : P*P=P := c.completedSecondProjection_square hunit M c.evenProjection
    (c.evenProjection_commutes) c.evenProjection_star c.evenProjection_square
  change (P+P-1)*(P+P-1) = 1
  simp only [sub_mul,mul_sub,mul_add,add_mul,hP,one_mul,mul_one]
  abel

theorem secondTensorGrading_creation (x : M.V) (y : (N).V) :
    (c.secondTensorGrading hunit M).val (c.tensorCreation hunit M x y) =
      c.tensorCreation hunit M x (c.grading.val y) := by
  let J : (N).V →L[ℂ] (T).V := c.tensorCreation hunit M x
  let P := c.secondEvenProjection hunit M
  have hP : P.val (J y) = J (c.evenProjection.val y) :=
    c.completedSecondProjectionOn_creation hunit M c.evenProjection (c.evenProjection_commutes)
      c.evenProjection_star c.evenProjection_square x y
  change P.val (J y) + P.val (J y) - (J y) = _
  rw [hP,← map_add,← map_sub]
  apply congrArg J
  let u : (N).V := c.grading.val y
  change ((1/2 : ℝ) : ℂ) • (y+u) + ((1/2 : ℝ) : ℂ) • (y+u) - y = u
  rw [← add_smul,show (((1/2 : ℝ) : ℂ) + ((1/2 : ℝ) : ℂ)) = 1 by norm_num,one_smul]
  abel

variable (Γ : M.adjointable)

def internalTensorGrading : (T).adjointable :=
  c.completedAmplificationHom hunit M Γ * c.secondTensorGrading hunit M

theorem tensorGrading_factors_commute :
    Commute (c.completedAmplificationHom hunit M Γ) (c.secondTensorGrading hunit M) := by
  apply Subtype.ext
  apply c.tensorOperator_ext hunit M
  intro x y
  let A : (T).V →L[ℂ] (T).V := (c.completedAmplificationHom hunit M Γ).val
  let D : (T).V →L[ℂ] (T).V := (c.secondTensorGrading hunit M).val
  change A (D (c.tensorCreation hunit M x y)) = D (A (c.tensorCreation hunit M x y))
  have hA (z : M.V) (w : (N).V) : A (c.tensorCreation hunit M z w) =
      c.tensorCreation hunit M (Γ.val z) w := c.completedAmplificationOn_creation hunit M Γ z w
  have hD (z : M.V) (w : (N).V) : D (c.tensorCreation hunit M z w) =
      c.tensorCreation hunit M z (c.grading.val w) := c.secondTensorGrading_creation hunit M z w
  rw [hD,hA,hA,hD]

theorem internalTensorGrading_star (hΓ : star Γ = Γ) :
    star (c.internalTensorGrading hunit M Γ) = c.internalTensorGrading hunit M Γ := by
  unfold internalTensorGrading
  rw [star_mul,c.secondTensorGrading_star,← map_star,hΓ,(c.tensorGrading_factors_commute hunit M Γ).eq]

theorem internalTensorGrading_square (hΓ : Γ*Γ=1) :
    c.internalTensorGrading hunit M Γ * c.internalTensorGrading hunit M Γ = 1 := by
  unfold internalTensorGrading
  let A := c.completedAmplificationHom hunit M Γ
  let D := c.secondTensorGrading hunit M
  change (A*D)*(A*D) = 1
  calc
    _ = A*(D*A)*D := by simp only [mul_assoc]
    _ = (A*A)*(D*D) := by
      rw [show D*A = A*D from (c.tensorGrading_factors_commute hunit M Γ).eq.symm]
      simp only [mul_assoc]
    _ = 1 := by rw [show A*A = 1 by unfold A; rw [← map_mul,hΓ,map_one],show D*D=1 from
      c.secondTensorGrading_square hunit M,one_mul]

theorem internalTensorGrading_creation (x : M.V) (y : (N).V) :
    (c.internalTensorGrading hunit M Γ).val (c.tensorCreation hunit M x y) =
      c.tensorCreation hunit M (Γ.val x) (c.grading.val y) := by
  let A : (T).V →L[ℂ] (T).V := (c.completedAmplificationHom hunit M Γ).val
  let D : (T).V →L[ℂ] (T).V := (c.secondTensorGrading hunit M).val
  change A (D (c.tensorCreation hunit M x y)) = _
  rw [show D (c.tensorCreation hunit M x y) = c.tensorCreation hunit M x (c.grading.val y) from
    c.secondTensorGrading_creation hunit M x y]
  exact c.completedAmplificationOn_creation hunit M Γ x (c.grading.val y)

end Bost.Analytic.KasparovCycle
