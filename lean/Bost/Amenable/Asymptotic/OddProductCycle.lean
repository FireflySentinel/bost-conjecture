module

public import Bost.Amenable.Asymptotic.OddProductCoefficients
public import Bost.Amenable.Asymptotic.OddProductTarget
public import Bost.KK.Uniqueness

@[expose] public section

noncomputable section
open TopologicalSpace ContinuousLinearMap
open scoped ZeroAtInfty BoundedContinuousFunction

namespace Bost.Asymptotic

open Analytic Statement KK KK.Group Criterion.Universal Amenable.HigsonKasparov.OddSuspension

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {B : Obj.{u} ℂ G}
  (E : HilbertObj B) (F : E.module.hilbert.adjointable) (h : ScalarFredholm E F)

local instance oddCycleCoefficient : Fact (IsCStar ℂ B.alg.carrier) := ⟨B.admissible.2.1⟩

local notation "W" => E.suspension.suspension.module.hilbert.adjointable
local notation "Ψ" => targetCycle E F h

theorem targetCycle_act (g : G) (v : (cliffordModule E).V) (p : CliffordIndex) :
    cliffordComp E p (show (cliffordModule E).V from (targetCycle E F h).E.act g v) =
      E.suspension.suspension.module.act g (cliffordComp E p v) :=
  squareValue_ext E fun s r => by
    obtain ⟨i, j⟩ := p
    fin_cases i <;> fin_cases j <;> rfl

theorem targetCycle_translate_clifford (g : G) (X : Fin 4 → W) :
    (targetCycle E F h).E.translate g ((cliffordSlots E).clifford X) =
      (cliffordSlots E).clifford (fun k => E.suspension.suspension.module.translate g (X k)) := by
  refine Subtype.ext (ContinuousLinearMap.ext fun v => ?_)
  change (targetCycle E F h).E.act g (((cliffordSlots E).clifford X).val
      ((targetCycle E F h).E.act g⁻¹ v)) =
    ((cliffordSlots E).clifford
      (fun k => E.suspension.suspension.module.translate g (X k))).val
        (show (cliffordModule E).V from v)
  refine (cliffordSlots E).ext fun p => ?_
  change cliffordComp E p (show (cliffordModule E).V from (targetCycle E F h).E.act g
      (((cliffordSlots E).clifford X).val
        (show (cliffordModule E).V from (targetCycle E F h).E.act g⁻¹ v))) =
    (cliffordSlots E).comp p (((cliffordSlots E).clifford
      (fun k => E.suspension.suspension.module.translate g (X k))).val
        (show (cliffordModule E).V from v))
  rw [targetCycle_act]
  change E.suspension.suspension.module.act g ((cliffordSlots E).comp p
      (((cliffordSlots E).clifford X).val
        (show (cliffordModule E).V from (targetCycle E F h).E.act g⁻¹ v))) = _
  rw [(cliffordSlots E).comp_clifford, (cliffordSlots E).comp_clifford, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have e : (∑ q, cliffordGamma k p q • (cliffordSlots E).comp q
        (show (cliffordModule E).V from (targetCycle E F h).E.act g⁻¹ v)) =
      E.suspension.suspension.module.act g⁻¹
        (∑ q, cliffordGamma k p q • (cliffordSlots E).comp q
          (show (cliffordModule E).V from v)) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [map_smul]
    exact congrArg _ (targetCycle_act E F h g⁻¹ v q)
  rw [e]
  rfl

theorem targetCycle_translate_val (g : G) (X : Fin 4 → W) :
    (show (cliffordModule E).V →L[ℂ] (cliffordModule E).V from
        (targetCycle E F h).E.translateMap g ((cliffordSlots E).clifford X).val) =
      ((cliffordSlots E).clifford
        (fun k => E.suspension.suspension.module.translate g (X k))).val :=
  congrArg Subtype.val (targetCycle_translate_clifford E F h g X)

omit [IsTopologicalGroup G] in
theorem clifford_sub (X Y : Fin 4 → W) :
    (cliffordSlots E).clifford X - (cliffordSlots E).clifford Y =
      (cliffordSlots E).clifford (fun k => X k - Y k) := by
  simp only [Slots.clifford, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_sub, sub_mul]

omit [IsTopologicalGroup G] in
theorem clifford_mem_compact (X : Fin 4 → W)
    (hX : ∀ k, (X k).val ∈ E.suspension.suspension.module.hilbert.compactOperators) :
    ((cliffordSlots E).clifford X).val ∈ (cliffordModule E).compactOperators := by
  have e : ((cliffordSlots E).clifford X).val =
      ∑ k, ((cliffordSlots E).lift (X k) *
        (cliffordSlots E).scalarMatrix (cliffordGamma k)).val :=
    map_sum (cliffordModule E).adjointable.val
      (fun k => (cliffordSlots E).lift (X k) *
        (cliffordSlots E).scalarMatrix (cliffordGamma k)) Finset.univ
  rw [e]
  exact (cliffordModule E).compactOperators.sum_mem fun k _ =>
    (cliffordModule E).mul_adjointable_mem_compact _ ((cliffordSlots E).lift_mem_compact (hX k))

omit [IsTopologicalGroup G] in
theorem lift_val (Y : W) : ((cliffordSlots E).lift Y).val =
    ∑ p, ((cliffordSlots E).ins p).comp (Y.val.comp ((cliffordSlots E).comp p)) := by
  refine ContinuousLinearMap.ext fun z => (cliffordSlots E).ext fun p => ?_
  rw [(cliffordSlots E).comp_lift, _root_.sum_apply, map_sum, Finset.sum_eq_single p]
  · exact (squareValue_ext E fun s r =>
      (squareValue_cliffordIns E p p _ s r).trans (ite_eq_left rfl)).symm
  · intro q _ hq
    exact squareValue_ext E fun s r =>
      (squareValue_cliffordIns E p q _ s r).trans (ite_eq_right (Ne.symm hq))
  · exact fun h => absurd (Finset.mem_univ p) h

omit [IsTopologicalGroup G] in
theorem continuous_clifford {X : G → Fin 4 → W} (hX : ∀ k, Continuous fun g => X g k) :
    Continuous fun g => (cliffordSlots E).clifford (X g) := by
  have hl (k : Fin 4) : Continuous fun g => (cliffordSlots E).lift (X g k) := by
    refine continuous_induced_rng.mpr ?_
    have e : (fun g => ((cliffordSlots E).lift (X g k)).val) = fun g =>
        ∑ p, ((cliffordSlots E).ins p).comp ((X g k).val.comp ((cliffordSlots E).comp p)) :=
      funext fun g => lift_val E (X g k)
    change Continuous fun g => ((cliffordSlots E).lift (X g k)).val
    rw [e]
    exact continuous_finsetSum _ fun p _ => continuous_const.clm_comp
      ((continuous_subtype_val.comp (hX k)).clm_comp continuous_const)
  exact continuous_finsetSum _ fun k _ => (hl k).mul continuous_const

theorem mem_compact_of_double {C : Type*} [NonUnitalCStarAlgebra C] (M : HilbertModule ℂ C)
    (a t : M.adjointable) (h1 : (a + a - t).val ∈ M.compactOperators)
    (h2 : (t - (1 + 1)).val ∈ M.compactOperators) : (a - 1).val ∈ M.compactOperators := by
  have h3 : (M.adjointable.val (a + a - t) + M.adjointable.val (t - (1 + 1))) ∈
      M.compactOperators := M.compactOperators.add_mem h1 h2
  have e : (a + a - t) + (t - (1 + 1)) = (2 : ℂ) • (a - 1) := by
    rw [two_smul]
    abel
  rw [← map_add, e, map_smul] at h3
  have h4 := M.compactOperators.smul_mem (2⁻¹ : ℂ) h3
  rwa [smul_smul, inv_mul_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0), one_smul] at h4

omit [IsTopologicalGroup G] in
theorem clifford_square_mem (X : Fin 4 → W)
    (hc : ∀ k l, k ≠ l → (X k * X l - X l * X k).val ∈
      E.suspension.suspension.module.hilbert.compactOperators)
    (hs : (∑ k, (X k * X k + X k * X k) - (1 + 1)).val ∈
      E.suspension.suspension.module.hilbert.compactOperators) :
    ((cliffordSlots E).clifford X * (cliffordSlots E).clifford X - 1).val ∈
      (cliffordModule E).compactOperators := by
  have h1 := (cliffordSlots E).clifford_anticommutator_mem X X hc
  have h2 := (cliffordSlots E).lift_mem_compact hs
  rw [map_sub, map_add, map_one] at h2
  exact mem_compact_of_double (cliffordModule E) _ _ h1 h2

theorem targetCycle_representation_eq (a : (Obj.unit (G := G) : Obj.{u} ℂ G).alg.carrier) :
    (show (cliffordModule E).V →L[ℂ] (cliffordModule E).V from
        (targetCycle E F h).representation a) =
      (Obj.unitDown (G := G) a : ℂ) • ContinuousLinearMap.id ℂ (cliffordModule E).V :=
  ContinuousLinearMap.ext fun z => targetCycle_representation E F h a z

end Bost.Asymptotic
