module

public import Bost.Amenable.HigsonKasparovCenterTransition
public import Bost.Amenable.HigsonKasparovStageLimit
public import Bost.Amenable.HigsonKasparovCenterNondegenerate

@[expose] public noncomputable section

open Filter Topology
open scoped ZeroAtInfty CStarAlgebra

namespace Bost.Amenable.HigsonKasparov

abbrev CenterStage (n : ℕ) := C₀(Center (RealVec n),ℂ)

def centerSuccessor (m : ℕ) := pullCenterAlgHom (leftCoordinateIncl m 1)

theorem norm_centerSuccessor (m : ℕ) (f : CenterStage m) : ‖centerSuccessor m f‖ = ‖f‖ :=
  norm_pullCenterFunction (leftCoordinateIncl m 1) (surjective_centerProjection_leftCoordinateIncl m 1) f

abbrev CenterSystem := IsometricSequence.maps (A:=CenterStage) centerSuccessor

instance centerSystemFact : Fact (∀ i j (h : i ≤ j) (a : CenterStage i), ‖CenterSystem i j h a‖ = ‖a‖) :=
  IsometricSequence.maps_normFact (A:=CenterStage) centerSuccessor norm_centerSuccessor

abbrev CenterInductiveLimit := AlgebraCompletion.Carrier (IsometricLimit.Carrier CenterSystem)

instance : NonUnitalCStarAlgebra CenterInductiveLimit := AlgebraCompletion.completionCStar

def centerStageInclude (i : ℕ) :=
  (AlgebraCompletion.coeHom (A:=IsometricLimit.Carrier CenterSystem)).comp
    (IsometricLimit.stageInclude CenterSystem i)

def centerStageTarget (i : ℕ) := (coordinateStageInclude i).comp (stageCenterHom i)

theorem centerStageTarget_step (i : ℕ) (f : CenterStage i) :
    centerStageTarget (i+1) (centerSuccessor i f) = centerStageTarget i f := by
  change coordinateStageInclude (i+1) (stageCenterFunction (pullCenterFunction (leftCoordinateIncl i 1) f)) =
    coordinateStageInclude i (stageCenterFunction f)
  rw [← stageTransition_center (m:=i) (n:=1) f]
  exact coordinateStageInclude_step i (stageCenterFunction f)

theorem centerStageTarget_maps (i j : ℕ) (h : i ≤ j) (f : CenterStage i) :
    centerStageTarget j (CenterSystem i j h f) = centerStageTarget i f :=
  IsometricSequence.maps_compatible (A:=CenterStage) centerSuccessor
    (fun k f => centerStageTarget k f) centerStageTarget_step h f

def algebraicCenterTarget :=
  IsometricLimit.liftStageHom CenterSystem centerStageTarget centerStageTarget_maps

def centerLimitInclude :=
  AlgebraCompletion.extendHom algebraicCenterTarget
    (AlgebraCompletion.continuous_of_contracting algebraicCenterTarget
      (IsometricLimit.norm_liftStageHom_le CenterSystem centerStageTarget centerStageTarget_maps))

theorem centerLimitInclude_stage (i : ℕ) (f : CenterStage i) :
    centerLimitInclude (centerStageInclude i f) = centerStageTarget i f := by
  change AlgebraCompletion.extendHom algebraicCenterTarget _ ((⟦⟨i,f⟩⟧ : IsometricLimit.Carrier CenterSystem) :
    CenterInductiveLimit) = _
  rw [AlgebraCompletion.extendHom_coe]
  rfl

theorem coordinateStageInclude_maps (i j : ℕ) (h : i ≤ j) (f : Stage i) :
    coordinateStageInclude j (CoordinateSystem i j h f) = coordinateStageInclude i f := by
  induction h with
  | refl =>
    change coordinateStageInclude i (IsometricSequence.maps (A:=Stage) coordinateSuccessor i i le_rfl f) = _
    rw [IsometricSequence.maps,Nat.leRecOn_self]
    rfl
  | @step k h ih =>
    change coordinateStageInclude (k+1) (IsometricSequence.maps (A:=Stage) coordinateSuccessor i (k+1) h.step f) = _
    rw [IsometricSequence.maps_succ (A:=Stage) coordinateSuccessor h]
    exact (coordinateStageInclude_step k (CoordinateSystem i k h f)).trans ih

theorem centerStageTarget_commute (i j : ℕ) (f : CenterStage i) (g : Stage j) :
    Commute (centerStageTarget i f) (coordinateStageInclude j g) := by
  let k := max i j
  let fk := CenterSystem i k (le_max_left _ _) f
  let gk := CoordinateSystem j k (le_max_right _ _) g
  rw [← centerStageTarget_maps i k (le_max_left _ _) f,← coordinateStageInclude_maps j k (le_max_right _ _) g]
  exact (stageCenterFunction_commute fk gk).map (coordinateStageInclude k)

theorem centerStageTarget_commute_all (i : ℕ) (f : CenterStage i) (x : CoordinateInductiveLimit) :
    Commute (centerStageTarget i f) x := by
  have hc : IsClosed {y : CoordinateInductiveLimit | Commute (centerStageTarget i f) y} :=
    isClosed_eq (continuous_const.mul continuous_id) (continuous_id.mul continuous_const)
  have hd : (⋃ j, Set.range (coordinateStageInclude j)) ⊆ {y | Commute (centerStageTarget i f) y} := by
    intro y hy
    obtain ⟨j,g,rfl⟩ := Set.mem_iUnion.mp hy
    exact centerStageTarget_commute i j f g
  have hm := closure_minimal hd hc
  rw [dense_coordinateStageIncludes.closure_eq] at hm
  exact hm (Set.mem_univ x)

theorem centerLimitInclude_central (z : CenterInductiveLimit) (x : CoordinateInductiveLimit) :
    Commute (centerLimitInclude z) x := by
  let F := centerLimitInclude
  have hF : Continuous F := map_continuous F
  have hc : IsClosed {z : CenterInductiveLimit | Commute (F z) x} :=
    isClosed_eq (hF.mul continuous_const) (continuous_const.mul hF)
  refine UniformSpace.Completion.induction_on z hc ?_
  intro a
  obtain ⟨i,f,rfl⟩ := DirectLimit.exists_eq_mk CenterSystem a
  change Commute (centerLimitInclude (centerStageInclude i f)) x
  rw [centerLimitInclude_stage]
  exact centerStageTarget_commute_all i f x

theorem centerLimit_nonDegenerate :
    Dense {a : CoordinateInductiveLimit | ∃ z b, centerLimitInclude z * b = a} := by
  have h : (⋃ i, Set.range (coordinateStageInclude i)) ⊆
      closure {a : CoordinateInductiveLimit | ∃ z b, centerLimitInclude z * b = a} := by
    intro x hx
    obtain ⟨i,f,rfl⟩ := Set.mem_iUnion.mp hx
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨g,⟨z,b,rfl⟩,hg⟩ := Metric.mem_closure_iff.mp (stageCenter_nonDegenerate i f) ε hε
    refine ⟨coordinateStageInclude i (stageCenterFunction z * b),?_,?_⟩
    · refine ⟨centerStageInclude i z,coordinateStageInclude i b,?_⟩
      rw [centerLimitInclude_stage,map_mul]
      rfl
    · exact ((coordinateStageInclude_isometry i).dist_eq _ _).trans_lt hg
  intro x
  have hm := closure_minimal h isClosed_closure
  rw [dense_coordinateStageIncludes.closure_eq] at hm
  exact hm (Set.mem_univ x)

end Bost.Amenable.HigsonKasparov
