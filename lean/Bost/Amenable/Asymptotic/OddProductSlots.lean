module

public import Bost.Amenable.Asymptotic.CliffordSlots
public import Bost.Amenable.Asymptotic.MatrixFamily
public import Bost.Amenable.Asymptotic.RhoModule

@[expose] public section

noncomputable section
open TopologicalSpace ContinuousLinearMap
open scoped ZeroAtInfty

namespace Bost.Asymptotic

open Analytic Statement KK KK.Group KK.Suspension Criterion.Universal

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] {B : Obj.{u} ℂ G} (E : HilbertObj B)

local instance oddSlotsCoefficient : Fact (IsCStar ℂ B.alg.carrier) := ⟨B.admissible.2.1⟩

local notation "M" => E.module.hilbert

abbrev squareModule : HilbertModule ℂ (B.susp.susp).alg.carrier :=
  E.suspension.suspension.module.hilbert

abbrev cliffordModule : HilbertModule ℂ (B.susp.susp).alg.carrier :=
  c0Module B.susp.admissible.2.1
    (sumModule E.double.suspension.module.hilbert E.double.suspension.module.hilbert) (openCube 1)

def sumProjection {C : Type*} [NonUnitalCStarAlgebra C] [Fact (IsCStar ℂ C)] (N : HilbertModule ℂ C) :
    Fin 2 → (sumModule N N).V →L[ℂ] N.V :=
  ![(ContinuousLinearMap.fst ℂ N.V N.V).comp (sumToProd N N),
    (ContinuousLinearMap.snd ℂ N.V N.V).comp (sumToProd N N)]

def sumInjection {C : Type*} [NonUnitalCStarAlgebra C] [Fact (IsCStar ℂ C)] (N : HilbertModule ℂ C) :
    Fin 2 → N.V →L[ℂ] (sumModule N N).V :=
  ![(prodToSum N N).comp (ContinuousLinearMap.inl ℂ N.V N.V),
    (prodToSum N N).comp (ContinuousLinearMap.inr ℂ N.V N.V)]

def cliffordComp (p : CliffordIndex) : (cliffordModule E).V →L[ℂ] (squareModule E).V :=
  constField (Y := openCube 1)
    ((constField (Y := openCube 1) (sumProjection M p.2)).comp
      (sumProjection E.double.suspension.module.hilbert p.1))

def cliffordIns (p : CliffordIndex) : (squareModule E).V →L[ℂ] (cliffordModule E).V :=
  constField (Y := openCube 1)
    ((sumInjection E.double.suspension.module.hilbert p.1).comp
      (constField (Y := openCube 1) (sumInjection M p.2)))

def squareValue (w : (squareModule E).V) (s r : openCube 1) : (M).V :=
  (show C₀(openCube 1, (M).V) from (show C₀(openCube 1, E.suspension.module.hilbert.V) from w) s) r

def cliffordValue (z : (cliffordModule E).V) (p : CliffordIndex) (s r : openCube 1) : (M).V :=
  squareValue E (cliffordComp E p z) s r

theorem squareValue_ext {v w : (squareModule E).V} (h : ∀ s r, squareValue E v s r = squareValue E w s r) :
    v = w :=
  ZeroAtInftyContinuousMap.ext fun s => ZeroAtInftyContinuousMap.ext fun r => h s r

theorem squareValue_cliffordIns (p q : CliffordIndex) (w : (squareModule E).V) (s r : openCube 1) :
    squareValue E (cliffordComp E p (cliffordIns E q w)) s r =
      if p = q then squareValue E w s r else 0 := by
  obtain ⟨i, j⟩ := p
  obtain ⟨k, l⟩ := q
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> rfl

theorem cliffordInner_apply (x y : (cliffordModule E).V) (s r : openCube 1) :
    (show C₀(openCube 1, B.alg.carrier) from
        (show C₀(openCube 1, C₀(openCube 1, B.alg.carrier)) from
          (cliffordModule E).inner x y) s) r =
      (M).inner (cliffordValue E x (0, 0) s r) (cliffordValue E y (0, 0) s r) +
        (M).inner (cliffordValue E x (0, 1) s r) (cliffordValue E y (0, 1) s r) +
      ((M).inner (cliffordValue E x (1, 0) s r) (cliffordValue E y (1, 0) s r) +
        (M).inner (cliffordValue E x (1, 1) s r) (cliffordValue E y (1, 1) s r)) := rfl

theorem squareInner_apply (x y : (squareModule E).V) (s r : openCube 1) :
    (show C₀(openCube 1, B.alg.carrier) from
        (show C₀(openCube 1, C₀(openCube 1, B.alg.carrier)) from
          (squareModule E).inner x y) s) r =
      (M).inner (squareValue E x s r) (squareValue E y s r) := rfl

theorem cliffordValue_ext {x y : (cliffordModule E).V}
    (h : ∀ p s r, cliffordValue E x p s r = cliffordValue E y p s r) : x = y :=
  ZeroAtInftyContinuousMap.ext fun s => by
    refine SumSpace.ext ?_ ?_
    · refine ZeroAtInftyContinuousMap.ext fun r => SumSpace.ext ?_ ?_
      · exact h (0, 0) s r
      · exact h (0, 1) s r
    · refine ZeroAtInftyContinuousMap.ext fun r => SumSpace.ext ?_ ?_
      · exact h (1, 0) s r
      · exact h (1, 1) s r

def cliffordSlots : Slots (squareModule E) (cliffordModule E) CliffordIndex where
  comp := cliffordComp E
  ins := cliffordIns E
  comp_ins p q w _ := squareValue_ext E fun s r => by
    rw [squareValue_cliffordIns]
    split <;> rfl
  inner p w z := ZeroAtInftyContinuousMap.ext fun s => ZeroAtInftyContinuousMap.ext fun r => by
    change (show C₀(openCube 1, B.alg.carrier) from
        (show C₀(openCube 1, C₀(openCube 1, B.alg.carrier)) from
          (cliffordModule E).inner (cliffordIns E p w) z) s) r =
      (show C₀(openCube 1, B.alg.carrier) from
        (show C₀(openCube 1, C₀(openCube 1, B.alg.carrier)) from
          (squareModule E).inner w (cliffordComp E p z)) s) r
    have h (q : CliffordIndex) : cliffordValue E (cliffordIns E p w) q s r =
        if q = p then squareValue E w s r else 0 := squareValue_cliffordIns E q p w s r
    rw [cliffordInner_apply, squareInner_apply, h, h, h, h]
    clear h
    change _ = (M).inner (squareValue E w s r) (cliffordValue E z p s r)
    obtain ⟨i, j⟩ := p
    fin_cases i <;> fin_cases j <;> simp [(M).inner_zero_left]
  right p b w := ZeroAtInftyContinuousMap.ext fun s => by
    obtain ⟨i, j⟩ := p
    refine SumSpace.ext ?_ ?_ <;>
      refine ZeroAtInftyContinuousMap.ext fun r => SumSpace.ext ?_ ?_ <;>
      fin_cases i <;> fin_cases j <;> first
        | rfl
        | exact (map_zero ((M).right _)).symm
  total z := cliffordValue_ext E fun p s r => by
    rw [cliffordValue, map_sum, Finset.sum_eq_single p]
    · exact (squareValue_cliffordIns E p p _ s r).trans (ite_eq_left rfl)
    · intro q _ hq
      have h : cliffordComp E p (cliffordIns E q (cliffordComp E q z)) = 0 :=
        squareValue_ext E fun s r =>
          (squareValue_cliffordIns E p q _ s r).trans (ite_eq_right (Ne.symm hq))
      exact h
    · exact fun h => absurd (Finset.mem_univ p) h

end Bost.Asymptotic
