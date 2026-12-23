module

public import Bost.Amenable.Asymptotic.OddProductMapCore

@[expose] public section

noncomputable section
open TopologicalSpace ContinuousLinearMap Matrix
open scoped ZeroAtInfty BoundedContinuousFunction

namespace Bost.Asymptotic

open Analytic Statement KK KK.Group KK.Suspension Criterion.Universal
  Amenable.HigsonKasparov.OddSuspension

universe u v

set_option Elab.async false
set_option quotPrecheck false

variable {G : Type v} [Group G] [TopologicalSpace G] {A B : Obj.{u} ℂ G}
  (x : OddCycle (Obj.unit (G := G) : Obj.{u} ℂ G) A) (y : OddCycle A B)
  (κ : x.target.module.hilbert.V ≃L[ℂ] A.alg.carrier)

local instance oddCoefficientASymm : Fact (IsCStar ℂ A.alg.carrier) := ⟨A.admissible.2.1⟩
local instance oddCoefficientBSymm : Fact (IsCStar ℂ B.alg.carrier) := ⟨B.admissible.2.1⟩

local notation "E" => y.target
local notation "π" => y.representation
local notation "M" => y.target.module.hilbert
local notation "Mx" => x.target.module.hilbert
local notation "W" => squareModule y.target
local notation "Z" => cliffordModule y.target
local notation "Vx" => C₀(openCube 1, (sumModule x.target.module.hilbert x.target.module.hilbert).V)
local notation "Vy" => C₀(openCube 1, C₀(openCube 1,
  (sumModule y.target.module.hilbert y.target.module.hilbert).V))
local notation "Uc" => oddUnitary

variable [IsTopologicalGroup G]

local notation "x'" => (OddCycle.suspensionCycle x)
local notation "y'" => (Bost.KK.Suspension.suspCycle B.susp.admissible.2.1 1
  (OddCycle.suspensionCycle y))

variable (F : y.target.module.hilbert.adjointable) (hF : ScalarFredholm y.target F)

local notation "z'" => (OddCycle.suspensionCycle (weightCycle y.target F hF))

theorem oddProduct_rep (hx : SelfIdentification x κ)
    (a : (Obj.unit (G := G) : Obj.{u} ℂ G).alg.carrier) (e : Vx) (η : Vy) :
    (z').representation a (oddProductMap x y κ e η) =
      oddProductMap x y κ ((x').representation a e) η := by
  have hxa : (x').representation a e = (Obj.unitDown (G := G) a : ℂ) • e := by
    refine ZeroAtInftyContinuousMap.ext fun t => SumSpace.ext ?_ ?_
    · exact hx.unital a _
    · exact hx.unital a _
  have hz (v : (Z).V) : (z').representation a v = (Obj.unitDown (G := G) a : ℂ) • v :=
    ZeroAtInftyContinuousMap.ext fun t => SumSpace.ext rfl rfl
  rw [hxa, hz, map_smul, _root_.smul_apply]

theorem cliffordBasis_sign (p q : CliffordIndex) :
    Uc p q * (cliffordSign q.1 * cliffordSign q.2) = cliffordSign p.1 * Uc p q := by
  unfold oddUnitary
  have h := congrFun (congrFun cliffordGrade_mul_basis p) q
  have hg : cliffordGrade = Matrix.diagonal fun p : CliffordIndex => cliffordSign p.1 := by
    ext ⟨a, b⟩ ⟨c, d⟩
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
      simp [cliffordGrade, pauliThree, cliffordSign]
  have hs : sourceGrade =
      Matrix.diagonal fun q : CliffordIndex => cliffordSign q.1 * cliffordSign q.2 := by
    ext ⟨a, b⟩ ⟨c, d⟩
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
      simp [sourceGrade, pauliThree, cliffordSign]
  rw [hg, hs, diagonal_mul, mul_diagonal] at h
  exact h.symm

theorem kappaPr_grading (a : Fin 2) (e : Vx) :
    kappaPr x κ a ((x').grading.val e) = cliffordSign a • kappaPr x κ a e := by
  refine ZeroAtInftyContinuousMap.ext fun t => ?_
  change κ (sumProjection Mx a ((pairGrade Mx).val (e t))) =
    cliffordSign a • κ (sumProjection Mx a (e t))
  rw [← map_smul]
  refine congrArg κ ?_
  fin_cases a
  · change (e t).1 = (1 : ℂ) • (e t).1
    rw [one_smul]
  · change -(e t).2 = (-1 : ℂ) • (e t).2
    rw [neg_one_smul]

theorem targetPr_grading (b : Fin 2) (η : Vy) :
    targetPr y b ((y').grading.val η) = cliffordSign b • targetPr y b η := by
  refine squareValue_ext E fun s r => ?_
  change sumProjection M b ((pairGrade M).val (η s r)) =
    cliffordSign b • sumProjection M b (η s r)
  fin_cases b
  · change (η s r).1 = (1 : ℂ) • (η s r).1
    rw [one_smul]
  · change -(η s r).2 = (-1 : ℂ) • (η s r).2
    rw [neg_one_smul]

omit [IsTopologicalGroup G] in
theorem oddPhi_smul (c : ℂ) (f : C₀(openCube 1, A.alg.carrier)) (w : (W).V) :
    (oddPhi y (c • f)).val w = c • (oddPhi y f).val w := by
  change oddPhiCLM y (c • f) w = c • oddPhiCLM y f w
  rw [map_smul, _root_.smul_apply]

theorem oddProduct_grading (e : Vx) (η : Vy) :
    (z').grading.val (oddProductMap x y κ e η) =
      oddProductMap x y κ ((x').grading.val e) ((y').grading.val η) := by
  have hz (v : (Z).V) (p : CliffordIndex) :
      cliffordComp E p ((z').grading.val v) = cliffordSign p.1 • cliffordComp E p v := by
    refine squareValue_ext E fun s r => ?_
    obtain ⟨a, b⟩ := p
    fin_cases a
    · change cliffordValue E v (0, b) s r = (1 : ℂ) • cliffordValue E v (0, b) s r
      rw [one_smul]
    · let w : C₀(openCube 1, (sumModule M M).V) :=
        sumProjection (E).double.suspension.module.hilbert 1
          ((show C₀(openCube 1, (sumModule (E).double.suspension.module.hilbert
            (E).double.suspension.module.hilbert).V) from v) s)
      have h1 : cliffordValue E ((z').grading.val v) (1, b) s r = sumProjection M b (-(w r)) := by
        rfl
      have h2 : cliffordValue E v (1, b) s r = sumProjection M b (w r) := by rfl
      change cliffordValue E ((z').grading.val v) (1, b) s r =
        (-1 : ℂ) • cliffordValue E v (1, b) s r
      rw [h1, h2, map_neg, neg_one_smul]
  refine (cliffordSlots E).ext fun p => ?_
  let e1 : Vx := (x').grading.val e
  let η1 : Vy := (y').grading.val η
  change cliffordComp E p ((z').grading.val (oddProductMap x y κ e η)) =
    cliffordComp E p (oddProductMap x y κ e1 η1)
  rw [hz, comp_oddProductMap, comp_oddProductMap, Finset.smul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  have h : oddProductTerm x y κ e1 η1 q =
      (cliffordSign q.1 * cliffordSign q.2) • oddProductTerm x y κ e η q := by
    have h1 : kappaPr x κ q.1 e1 = cliffordSign q.1 • kappaPr x κ q.1 e :=
      kappaPr_grading x κ q.1 e
    have h2 : targetPr y q.2 η1 = cliffordSign q.2 • targetPr y q.2 η := targetPr_grading y q.2 η
    rw [oddProductTerm, oddProductTerm, h1, h2, oddPhi_smul, map_smul, smul_smul]
  rw [h, smul_smul, smul_smul, cliffordBasis_sign]

omit [IsTopologicalGroup G] in
theorem representation_act (hπ : EssentialRepresentation E π) (g : G) (a : A.alg.carrier)
    (m : (M).V) : y.target.module.act g ((π a).val m) =
      (π (A.alg.action g a)).val (y.target.module.act g m) := by
  rw [← hπ.equivariant g a]
  change _ = y.target.module.act g ((π a).val
    (y.target.module.act g⁻¹ (y.target.module.act g m)))
  rw [← y.target.module.act_mul g⁻¹, inv_mul_cancel, y.target.module.act_one]

theorem oddProduct_act (hx : SelfIdentification x κ) (hπ : EssentialRepresentation E π) (g : G)
    (e : Vx) (η : Vy) :
    (z').E.act g (oddProductMap x y κ e η) =
      oddProductMap x y κ ((x').E.act g e) ((y').E.act g η) := by
  refine cliffordValue_ext E fun p s r => ?_
  have hz (v : (Z).V) : cliffordValue E ((z').E.act g v) p s r =
      y.target.module.act g (cliffordValue E v p s r) := by
    obtain ⟨a, b⟩ := p
    fin_cases a <;> fin_cases b <;> rfl
  let e1 : Vx := (x').E.act g e
  let η1 : Vy := (y').E.act g η
  change cliffordValue E ((z').E.act g (oddProductMap x y κ e η)) p s r =
    cliffordValue E (oddProductMap x y κ e1 η1) p s r
  have hxa (a : Fin 2) : κ (sumProjection Mx a (e1 s)) =
      A.alg.action g (κ (sumProjection Mx a (e s))) := by
    have h : sumProjection Mx a (e1 s) = x.target.module.act g (sumProjection Mx a (e s)) := by
      fin_cases a <;> rfl
    rw [h, hx.act]
  have hya (b : Fin 2) : sumProjection M b (η1 s r) =
      y.target.module.act g (sumProjection M b (η s r)) := by
    fin_cases b <;> rfl
  have hsum (f : CliffordIndex → (M).V) :
      y.target.module.act g (∑ q, f q) = ∑ q, y.target.module.act g (f q) :=
    map_sum (y.target.module.act g) f Finset.univ
  rw [hz, cliffordValue_oddProductMap, cliffordValue_oddProductMap, hsum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [map_smul]
  rw [representation_act y hπ, hxa, hya]

end Bost.Asymptotic
