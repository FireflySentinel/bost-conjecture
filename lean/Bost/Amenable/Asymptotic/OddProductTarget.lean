module

public import Bost.Amenable.Asymptotic.OddProductSlots
public import Bost.Amenable.Asymptotic.OddProductPositivity
public import Bost.Amenable.Asymptotic.WeightCycle
public import Bost.Amenable.Asymptotic.OddKK

@[expose] public section

noncomputable section
open TopologicalSpace ContinuousLinearMap
open scoped ZeroAtInfty BoundedContinuousFunction

namespace Bost.Asymptotic

open Analytic Statement KK KK.Group Criterion.Universal Amenable.HigsonKasparov.OddSuspension

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] {B : Obj.{u} ℂ G} (E : HilbertObj B)

local instance oddTargetCoefficient : Fact (IsCStar ℂ B.alg.carrier) := ⟨B.admissible.2.1⟩

local notation "D" => E.module.hilbert.adjointable

theorem squareValue_doubleField (S : D) (w : (squareModule E).V) (s r : openCube 1) :
    squareValue E ((doubleField E S).val w) s r =
      (cosineWeight s * cosineWeight r) • S.val (squareValue E w s r) := by
  change ((outerScalar E cosineWeight.toBCF * innerSymbol E S) s r).val
    (squareValue E w s r) = _
  rw [doubleField_apply]
  rfl

theorem squareValue_outerSine (w : (squareModule E).V) (s r : openCube 1) :
    squareValue E ((outerSine E).val w) s r = sineWeight s • squareValue E w s r := rfl

theorem squareValue_cosineSine (w : (squareModule E).V) (s r : openCube 1) :
    squareValue E ((outerCosine E * innerSine E).val w) s r =
      cosineWeight s • (sineWeight r • squareValue E w s r) := rfl

theorem squareValue_sum_two (v w : (squareModule E).V) (s r : openCube 1) :
    squareValue E (v + w) s r = squareValue E v s r + squareValue E w s r := rfl

theorem squareValue_scalar (c : ℂ) (w : (squareModule E).V) (s r : openCube 1) :
    squareValue E (c • w) s r = c • squareValue E w s r := rfl

theorem cliffordValue_clifford (Y : Fin 4 → (squareModule E).adjointable)
    (z : (cliffordModule E).V) (p : CliffordIndex) (s r : openCube 1) :
    cliffordValue E (((cliffordSlots E).clifford Y).val z) p s r =
      ∑ k, squareValue E ((Y k).val
        (∑ q, cliffordGamma k p q • cliffordComp E q z)) s r := by
  change squareValue E ((cliffordSlots E).comp p (((cliffordSlots E).clifford Y).val z)) s r = _
  rw [(cliffordSlots E).comp_clifford]
  rfl

theorem cliffordValue_grade (z : (cliffordModule E).V) (p : CliffordIndex) (s r : openCube 1) :
    cliffordValue E (((cliffordSlots E).scalarMatrix cliffordGrade).val z) p s r =
      (![1, -1] p.1 : ℂ) • cliffordValue E z p s r := by
  change squareValue E ((cliffordSlots E).comp p
    (((cliffordSlots E).scalarMatrix cliffordGrade).val z)) s r = _
  rw [(cliffordSlots E).comp_scalarMatrix, Finset.sum_eq_single p]
  · have h : cliffordGrade p p = (![1, -1] p.1 : ℂ) := by
      obtain ⟨i, j⟩ := p
      fin_cases i <;> fin_cases j <;> simp [cliffordGrade, pauliThree]
    rw [h]
    rfl
  · intro q _ hq
    have h : cliffordGrade p q = 0 := by
      obtain ⟨i, j⟩ := p
      obtain ⟨k, l⟩ := q
      fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> first
        | exact absurd rfl hq
        | simp [cliffordGrade, pauliThree]
    rw [h, zero_smul]
  · exact fun h => absurd (Finset.mem_univ p) h

variable (F : E.module.hilbert.adjointable) (h : ScalarFredholm E F)

variable [IsTopologicalGroup G]

def targetCycle : (Obj.unit (G := G) : Obj.{u} ℂ G).Cycle B.susp.susp :=
  (weightCycle E (star F) (h.adjoint E)).suspensionCycle

def targetSymmetry (r : openCube 1) : E.double.module.hilbert.adjointable :=
  weightFamily E (star F) r + weightFamily E (star F) r - 1

omit [IsTopologicalGroup G] in
theorem targetSymmetry_apply (r : openCube 1)
    (w : (sumModule E.module.hilbert E.module.hilbert).V) :
    ((targetSymmetry E F r).val w).1 = sineWeight r • w.1 + cosineWeight r • F.val w.2 ∧
      ((targetSymmetry E F r).val w).2 =
        cosineWeight r • (star F).val w.1 + (-sineWeight r) • w.2 := by
  have h1 : (2 : ℂ) * weightDiagonalFirst r - 1 = sineWeight r := by
    rw [weightDiagonalFirst_apply]
    ring
  have h2 : (2 : ℂ) * weightDiagonalSecond r - 1 = -sineWeight r := by
    rw [weightDiagonalSecond_apply]
    ring
  have ho : (2 : ℂ) * weightOffDiagonal r = cosineWeight r := by
    rw [weightOffDiagonal_apply, ← mul_assoc, mul_inv_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0),
      one_mul]
  have e : (weightFamily E (star F) r).val w = sumMk E.module.hilbert E.module.hilbert
      (weightDiagonalFirst r • w.1 + weightOffDiagonal r • (star (star F)).val w.2)
      (weightOffDiagonal r • (star F).val w.1 + weightDiagonalSecond r • w.2) := by
    rw [weightFamily_apply, matrixOp_apply]
    rfl
  rw [star_star] at e
  refine ⟨?_, ?_⟩
  · change ((weightFamily E (star F) r).val w).1 + ((weightFamily E (star F) r).val w).1 - w.1 = _
    rw [e]
    change (weightDiagonalFirst r • w.1 + weightOffDiagonal r • F.val w.2) +
        (weightDiagonalFirst r • w.1 + weightOffDiagonal r • F.val w.2) - w.1 = _
    rw [← h1, ← ho]
    module
  · change ((weightFamily E (star F) r).val w).2 + ((weightFamily E (star F) r).val w).2 - w.2 = _
    rw [e]
    change (weightOffDiagonal r • (star F).val w.1 + weightDiagonalSecond r • w.2) +
        (weightOffDiagonal r • (star F).val w.1 + weightDiagonalSecond r • w.2) - w.2 = _
    rw [← h2, ← ho]
    module

def innerVector (z : (cliffordModule E).V) (i : Fin 2) (s r : openCube 1) :
    (sumModule E.module.hilbert E.module.hilbert).V :=
  (show C₀(openCube 1, (sumModule E.module.hilbert E.module.hilbert).V) from
    sumProjection E.double.suspension.module.hilbert i
      ((show C₀(openCube 1, (sumModule E.double.suspension.module.hilbert
        E.double.suspension.module.hilbert).V) from z) s)) r

theorem targetCycle_value (z : (cliffordModule E).V) (p : CliffordIndex) (s r : openCube 1) :
    cliffordValue E ((targetCycle E F h).operator.val z) p s r =
      cosineWeight s • sumProjection E.module.hilbert p.2
          ((targetSymmetry E F r).val (innerVector E z (![1, 0] p.1) s r)) +
        sineWeight s • (Complex.I •
          ![cliffordValue E z (1, p.2) s r, -cliffordValue E z (0, p.2) s r] p.1) := by
  have hsymm : (weightCycle E (star F) (h.adjoint E)).symmetry =
      fieldHom E.double (weightFamily E (star F) + weightFamily E (star F) - 1) := by
    have hs : star (weightFamily E (star F)) = weightFamily E (star F) :=
      BoundedContinuousFunction.ext fun x => weightFamily_star E (star F) x
    have hstar : star (fieldHom E.double (weightFamily E (star F))) =
        fieldHom E.double (weightFamily E (star F)) :=
      (map_star (fieldHom E.double) (weightFamily E (star F))).symm.trans (congrArg _ hs)
    change fieldHom E.double (weightFamily E (star F)) +
      star (fieldHom E.double (weightFamily E (star F))) - 1 = _
    rw [hstar]
    exact ((map_sub (fieldHom E.double) (weightFamily E (star F) + weightFamily E (star F)) 1).trans
      (congrArg₂ (· - ·) (map_add (fieldHom E.double) (weightFamily E (star F))
        (weightFamily E (star F))) (map_one (fieldHom E.double)))).symm
  obtain ⟨i, j⟩ := p
  have hz : ∀ s, (show C₀(openCube 1, (sumModule E.double.suspension.module.hilbert
        E.double.suspension.module.hilbert).V) from (targetCycle E F h).operator.val z) s =
      (suspendedOperatorAt E.double.suspension.module.hilbert
        (weightCycle E (star F) (h.adjoint E)).symmetry s).val
        ((show C₀(openCube 1, (sumModule E.double.suspension.module.hilbert
          E.double.suspension.module.hilbert).V) from z) s) := fun _ => rfl
  change sumProjection E.module.hilbert j ((show C₀(openCube 1, (sumModule E.module.hilbert
      E.module.hilbert).V) from sumProjection E.double.suspension.module.hilbert i
        ((show C₀(openCube 1, (sumModule E.double.suspension.module.hilbert
          E.double.suspension.module.hilbert).V) from (targetCycle E F h).operator.val z) s)) r) = _
  rw [hz, hsymm]
  fin_cases i <;> fin_cases j <;> rfl

theorem targetCycle_grading :
    (targetCycle E F h).grading = (cliffordSlots E).scalarMatrix cliffordGrade := by
  refine Subtype.ext (ContinuousLinearMap.ext fun z => ?_)
  change (targetCycle E F h).grading.val z =
    ((cliffordSlots E).scalarMatrix cliffordGrade).val (show (cliffordModule E).V from z)
  refine cliffordValue_ext E fun p s r => ?_
  refine Eq.trans ?_ (cliffordValue_grade E z p s r).symm
  obtain ⟨i, j⟩ := p
  fin_cases i <;> fin_cases j
  · exact (one_smul ℂ _).symm
  · exact (one_smul ℂ _).symm
  · exact (neg_one_smul ℂ _).symm
  · exact (neg_one_smul ℂ _).symm

theorem targetCycle_representation (a : (Obj.unit (G := G) : Obj.{u} ℂ G).alg.carrier)
    (z : (cliffordModule E).V) :
    (show (cliffordModule E).V from (targetCycle E F h).representation a z) =
      (Obj.unitDown (G := G) a : ℂ) • z := by
  refine cliffordValue_ext E fun p s r => ?_
  obtain ⟨i, j⟩ := p
  fin_cases i <;> fin_cases j <;> rfl

theorem targetCycle_operator :
    (targetCycle E F h).operator = (cliffordSlots E).clifford (targetCoefficient E F) := by
  refine Subtype.ext (ContinuousLinearMap.ext fun z => ?_)
  change (targetCycle E F h).operator.val z =
    ((cliffordSlots E).clifford (targetCoefficient E F)).val (show (cliffordModule E).V from z)
  refine cliffordValue_ext E fun p s r => ?_
  refine Eq.trans ?_ (cliffordValue_clifford E _ z p s r).symm
  let v (q : CliffordIndex) := cliffordValue E z q s r
  let c := cosineWeight s
  let σ := sineWeight s
  let c' := cosineWeight r
  let τ := sineWeight r
  let re : D := (2⁻¹ : ℂ) • (F + star F)
  let im : D := (-(Complex.I * 2⁻¹) : ℂ) • (F - star F)
  have hre (x : E.module.hilbert.V) :
      re.val x = (2⁻¹ : ℂ) • (F.val x + (star F).val x) := rfl
  have him (x : E.module.hilbert.V) :
      im.val x = (-(Complex.I * 2⁻¹) : ℂ) • (F.val x - (star F).val x) := rfl
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  have hsum (x : E.module.hilbert.V) :
      re.val x + Complex.I • im.val x = F.val x := by
    have e : Complex.I * (-(Complex.I * 2⁻¹)) = 2⁻¹ := by
      linear_combination (-(2⁻¹ : ℂ)) * hI
    rw [hre, him, smul_smul, e]
    module
  have hdiff (x : E.module.hilbert.V) :
      re.val x - Complex.I • im.val x = (star F).val x := by
    have e : Complex.I * (-(Complex.I * 2⁻¹)) = 2⁻¹ := by
      linear_combination (-(2⁻¹ : ℂ)) * hI
    rw [hre, him, smul_smul, e]
    module
  have hright (k : Fin 4) (q : CliffordIndex) (hq : ∀ q', q' ≠ q → cliffordGamma k p q' = 0) :
      (∑ q', cliffordGamma k p q' • cliffordComp E q' z) =
        cliffordGamma k p q • cliffordComp E q z :=
    Finset.sum_eq_single q (fun q' _ h' => by rw [hq q' h', zero_smul])
      fun h' => absurd (Finset.mem_univ q) h'
  have hrow (k : Fin 4) (q : CliffordIndex) (g : ℂ) (hg : cliffordGamma k p q = g)
      (hq : ∀ q', q' ≠ q → cliffordGamma k p q' = 0) :
      (∑ q', cliffordGamma k p q' • cliffordComp E q' z) = g • cliffordComp E q z := by
    rw [hright k q hq, hg]
  have key (q0 q1 q2 q3 : CliffordIndex) (g0 g1 g2 g3 : ℂ)
      (h0 : cliffordGamma 0 p q0 = g0 ∧ ∀ q', q' ≠ q0 → cliffordGamma 0 p q' = 0)
      (h1 : cliffordGamma 1 p q1 = g1 ∧ ∀ q', q' ≠ q1 → cliffordGamma 1 p q' = 0)
      (h2 : cliffordGamma 2 p q2 = g2 ∧ ∀ q', q' ≠ q2 → cliffordGamma 2 p q' = 0)
      (h3 : cliffordGamma 3 p q3 = g3 ∧ ∀ q', q' ≠ q3 → cliffordGamma 3 p q' = 0) :
      (∑ k, squareValue E ((targetCoefficient E F k).val
          (∑ q, cliffordGamma k p q • cliffordComp E q z)) s r) =
        (c * c') • re.val (g0 • v q0) + σ • (g1 • v q1) + (c * c') • im.val (g2 • v q2) +
          c • (τ • (g3 • v q3)) := by
    rw [Fin.sum_univ_four, hrow 0 q0 g0 h0.1 h0.2, hrow 1 q1 g1 h1.1 h1.2,
      hrow 2 q2 g2 h2.1 h2.2, hrow 3 q3 g3 h3.1 h3.2]
    change squareValue E ((doubleField E re).val (g0 • cliffordComp E q0 z)) s r +
        squareValue E ((outerSine E).val (g1 • cliffordComp E q1 z)) s r +
        squareValue E ((doubleField E im).val (g2 • cliffordComp E q2 z)) s r +
        squareValue E ((outerCosine E * innerSine E).val (g3 • cliffordComp E q3 z)) s r = _
    rw [squareValue_doubleField, squareValue_outerSine, squareValue_doubleField,
      squareValue_cosineSine, squareValue_scalar, squareValue_scalar, squareValue_scalar,
      squareValue_scalar]
    rfl
  have row (k : Fin 4) (p0 q0 : CliffordIndex) (g : ℂ)
      (hg : ∀ i j : Fin 2, cliffordGamma k p0 (i, j) = if (i, j) = q0 then g else 0) :
      cliffordGamma k p0 q0 = g ∧ ∀ q', q' ≠ q0 → cliffordGamma k p0 q' = 0 :=
    ⟨(hg q0.1 q0.2).trans (ite_eq_left rfl),
      fun q' hq' => (hg q'.1 q'.2).trans (ite_eq_right hq')⟩
  have left00 : cliffordValue E ((targetCycle E F h).operator.val z) (0, 0) s r =
      c • (τ • v (1, 0) + c' • F.val (v (1, 1))) + σ • (Complex.I • v (1, 0)) := by
    refine (targetCycle_value E F h z (0, 0) s r).trans ?_
    exact congrArg (fun a => c • a + _)
      (targetSymmetry_apply E F r (innerVector E z 1 s r)).1
  have left01 : cliffordValue E ((targetCycle E F h).operator.val z) (0, 1) s r =
      c • (c' • (star F).val (v (1, 0)) + (-τ) • v (1, 1)) + σ • (Complex.I • v (1, 1)) := by
    refine (targetCycle_value E F h z (0, 1) s r).trans ?_
    exact congrArg (fun a => c • a + _)
      (targetSymmetry_apply E F r (innerVector E z 1 s r)).2
  have left10 : cliffordValue E ((targetCycle E F h).operator.val z) (1, 0) s r =
      c • (τ • v (0, 0) + c' • F.val (v (0, 1))) + σ • (Complex.I • (-v (0, 0))) := by
    refine (targetCycle_value E F h z (1, 0) s r).trans ?_
    exact congrArg (fun a => c • a + _)
      (targetSymmetry_apply E F r (innerVector E z 0 s r)).1
  have left11 : cliffordValue E ((targetCycle E F h).operator.val z) (1, 1) s r =
      c • (c' • (star F).val (v (0, 0)) + (-τ) • v (0, 1)) + σ • (Complex.I • (-v (0, 1))) := by
    refine (targetCycle_value E F h z (1, 1) s r).trans ?_
    exact congrArg (fun a => c • a + _)
      (targetSymmetry_apply E F r (innerVector E z 0 s r)).2
  obtain ⟨i, j⟩ := p
  fin_cases i <;> fin_cases j
  · have h0 := row 0 (0, 0) (1, 1) 1 (fun i j => by
      fin_cases i <;> fin_cases j <;> simp [cliffordGamma, pauliOne])
    have h1 := row 1 (0, 0) (1, 0) Complex.I (fun i j => by
      fin_cases i <;> fin_cases j <;> simp [cliffordGamma, pauliTwo])
    have h2 := row 2 (0, 0) (1, 1) Complex.I (fun i j => by
      fin_cases i <;> fin_cases j <;> simp [cliffordGamma, pauliOne, pauliTwo])
    have h3 := row 3 (0, 0) (1, 0) 1 (fun i j => by
      fin_cases i <;> fin_cases j <;> simp [cliffordGamma, pauliOne, pauliThree])
    refine left00.trans (Eq.symm ((key (1, 1) (1, 0) (1, 1) (1, 0) 1 Complex.I Complex.I 1
      h0 h1 h2 h3).trans ?_))
    rw [one_smul, one_smul, map_smul, ← hsum]
    module
  · have h0 := row 0 (0, 1) (1, 0) 1 (fun i j => by
      fin_cases i <;> fin_cases j <;> simp [cliffordGamma, pauliOne])
    have h1 := row 1 (0, 1) (1, 1) Complex.I (fun i j => by
      fin_cases i <;> fin_cases j <;> simp [cliffordGamma, pauliTwo])
    have h2 := row 2 (0, 1) (1, 0) (-Complex.I) (fun i j => by
      fin_cases i <;> fin_cases j <;> simp [cliffordGamma, pauliOne, pauliTwo])
    have h3 := row 3 (0, 1) (1, 1) (-1) (fun i j => by
      fin_cases i <;> fin_cases j <;> simp [cliffordGamma, pauliOne, pauliThree])
    refine left01.trans (Eq.symm ((key (1, 0) (1, 1) (1, 0) (1, 1) 1 Complex.I (-Complex.I) (-1)
      h0 h1 h2 h3).trans ?_))
    rw [one_smul, neg_one_smul, map_smul, ← hdiff]
    module
  · have h0 := row 0 (1, 0) (0, 1) 1 (fun i j => by
      fin_cases i <;> fin_cases j <;> simp [cliffordGamma, pauliOne])
    have h1 := row 1 (1, 0) (0, 0) (-Complex.I) (fun i j => by
      fin_cases i <;> fin_cases j <;> simp [cliffordGamma, pauliTwo])
    have h2 := row 2 (1, 0) (0, 1) Complex.I (fun i j => by
      fin_cases i <;> fin_cases j <;> simp [cliffordGamma, pauliOne, pauliTwo])
    have h3 := row 3 (1, 0) (0, 0) 1 (fun i j => by
      fin_cases i <;> fin_cases j <;> simp [cliffordGamma, pauliOne, pauliThree])
    refine left10.trans (Eq.symm ((key (0, 1) (0, 0) (0, 1) (0, 0) 1 (-Complex.I) Complex.I 1
      h0 h1 h2 h3).trans ?_))
    rw [one_smul, one_smul, map_smul, ← hsum]
    module
  · have h0 := row 0 (1, 1) (0, 0) 1 (fun i j => by
      fin_cases i <;> fin_cases j <;> simp [cliffordGamma, pauliOne])
    have h1 := row 1 (1, 1) (0, 1) (-Complex.I) (fun i j => by
      fin_cases i <;> fin_cases j <;> simp [cliffordGamma, pauliTwo])
    have h2 := row 2 (1, 1) (0, 0) (-Complex.I) (fun i j => by
      fin_cases i <;> fin_cases j <;> simp [cliffordGamma, pauliOne, pauliTwo])
    have h3 := row 3 (1, 1) (0, 1) (-1) (fun i j => by
      fin_cases i <;> fin_cases j <;> simp [cliffordGamma, pauliOne, pauliThree])
    refine left11.trans (Eq.symm ((key (0, 0) (0, 1) (0, 0) (0, 1) 1 (-Complex.I) (-Complex.I)
      (-1) h0 h1 h2 h3).trans ?_))
    rw [one_smul, neg_one_smul, map_smul, ← hdiff]
    module

end Bost.Asymptotic
