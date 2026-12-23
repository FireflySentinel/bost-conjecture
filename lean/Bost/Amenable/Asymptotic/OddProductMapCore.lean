module

public import Bost.Amenable.Asymptotic.OddProductMapBase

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

local instance oddCoefficientACore : Fact (IsCStar ℂ A.alg.carrier) := ⟨A.admissible.2.1⟩
local instance oddCoefficientBCore : Fact (IsCStar ℂ B.alg.carrier) := ⟨B.admissible.2.1⟩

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

def oddProductMap :=
  slotBilinear (cliffordSlots E) Uc (fun q => (oddPhiCLM y).comp (kappaPr x κ q.1))
    (fun q => targetPr y q.2)

def oddProductTerm (e : Vx) (η : Vy) (q : CliffordIndex) : (W).V :=
  (oddPhi y (kappaPr x κ q.1 e)).val (targetPr y q.2 η)

theorem oddProductMap_apply (e : Vx) (η : Vy) :
    oddProductMap x y κ e η =
      ∑ p, ∑ q, Uc p q • (cliffordSlots E).ins p (oddProductTerm x y κ e η q) :=
  slotBilinear_apply _ _ _ _ e η

theorem comp_oddProductMap (e : Vx) (η : Vy) (p : CliffordIndex) :
    cliffordComp E p (oddProductMap x y κ e η) = ∑ q, Uc p q • oddProductTerm x y κ e η q := by
  have h (p' q : CliffordIndex) :
      cliffordComp E p ((cliffordSlots E).ins p' (oddProductTerm x y κ e η q)) =
        if p = p' then oddProductTerm x y κ e η q else 0 :=
    (cliffordSlots E).comp_ins p p' _
  rw [oddProductMap_apply]
  simp only [map_sum, map_smul, h]
  rw [Finset.sum_eq_single p]
  · simp only [ite_eq_left]
  · intro p' _ hp'
    simp only [ite_eq_right (Ne.symm hp'), smul_zero, Finset.sum_const_zero]
  · exact fun hp => absurd (Finset.mem_univ p) hp

theorem cliffordValue_oddProductMap (e : Vx) (η : Vy) (p : CliffordIndex) (s r : openCube 1) :
    cliffordValue E (oddProductMap x y κ e η) p s r =
      ∑ q, Uc p q • (π (κ (sumProjection Mx q.1 (e s)))).val (sumProjection M q.2 (η s r)) := by
  rw [cliffordValue, comp_oddProductMap, squareValue_sum]
  rfl

theorem source_sum_zero {V : Type*} [AddCommGroup V] [Module ℂ V] (F : CliffordIndex → V)
    (a b : Fin 2) : ∑ q, oddSource 0 (a, b) q • F q = F (a.rev, b) := by
  fin_cases a <;> fin_cases b <;>
    simp [oddSource, cliffordSource, pauliOne, Fintype.sum_prod_type, Fin.sum_univ_two]

theorem source_sum_one {V : Type*} [AddCommGroup V] [Module ℂ V] (F : CliffordIndex → V)
    (a b : Fin 2) : ∑ q, oddSource 1 (a, b) q • F q = cliffordPhase a • F (a.rev, b) := by
  fin_cases a <;> fin_cases b <;>
    simp [oddSource, cliffordSource, pauliTwo, cliffordPhase, Fintype.sum_prod_type, Fin.sum_univ_two]

theorem source_sum_two {V : Type*} [AddCommGroup V] [Module ℂ V] (F : CliffordIndex → V)
    (a b : Fin 2) : ∑ q, oddSource 2 (a, b) q • F q = cliffordSign a • F (a, b.rev) := by
  fin_cases a <;> fin_cases b <;>
    simp [oddSource, cliffordSource, pauliOne, pauliThree, cliffordSign, Fintype.sum_prod_type,
      Fin.sum_univ_two]

theorem source_sum_three {V : Type*} [AddCommGroup V] [Module ℂ V] (F : CliffordIndex → V)
    (a b : Fin 2) :
    ∑ q, oddSource 3 (a, b) q • F q = (cliffordSign a * cliffordPhase b) • F (a, b.rev) := by
  fin_cases a <;> fin_cases b <;>
    simp [oddSource, cliffordSource, pauliTwo, pauliThree, cliffordSign, cliffordPhase, Fintype.sum_prod_type,
      Fin.sum_univ_two]

theorem comp_clifford_oddProductMap (X : Fin 4 → (W).adjointable) (e : Vx) (η : Vy)
    (p : CliffordIndex) :
    cliffordComp E p (((cliffordSlots E).clifford X).val (oddProductMap x y κ e η)) =
      ∑ q, Uc p q • ∑ k, ∑ q', oddSource k q q' • (X k).val (oddProductTerm x y κ e η q') := by
  have h1 : cliffordComp E p (((cliffordSlots E).clifford X).val (oddProductMap x y κ e η)) =
      ∑ k, (X k).val (∑ q, oddGamma k p q •
        cliffordComp E q (oddProductMap x y κ e η)) :=
    Slots.comp_clifford (cliffordSlots E) X p (oddProductMap x y κ e η)
  have h2 (q : CliffordIndex) : cliffordComp E q (oddProductMap x y κ e η) =
      ∑ q', Uc q q' • oddProductTerm x y κ e η q' := comp_oddProductMap x y κ e η q
  rw [h1]
  simp only [h2]
  exact sum_exchange oddGamma oddSource oddUnitary oddGamma_unitary
    (fun k => ((X k).val : (W).V →L[ℂ] (W).V).toLinearMap) (oddProductTerm x y κ e η) p

end Bost.Asymptotic
