module

public import Bost.Amenable.HigsonKasparovCompletion
public import Bost.Amenable.HigsonKasparovInductiveLimit
public import Bost.Amenable.HigsonKasparovTransitionIso

@[expose] public noncomputable section

namespace Bost.Amenable.HigsonKasparov

namespace IsometricSequence

variable {A : ℕ → Type*} [∀ n, NonUnitalCStarAlgebra (A n)]
  (step : ∀ n, A n →⋆ₙₐ[ℂ] A (n+1))

def maps (m n : ℕ) (h : m ≤ n) : A m →⋆ₙₐ[ℂ] A n :=
  Nat.leRecOn h (@fun k f => (step k).comp f) (NonUnitalStarAlgHom.id ℂ (A m))

theorem maps_succ {m n : ℕ} (h : m ≤ n) : maps step m (n+1) h.step = (step n).comp (maps step m n h) :=
  Nat.leRecOn_succ h _

instance sequenceDirected : DirectedSystem A (fun i j h => maps step i j h) where
  map_self i x := by rw [maps,Nat.leRecOn_self]; rfl
  map_map {k j i} hij hjk x := by
    induction hjk with
    | refl => rw [maps,Nat.leRecOn_self]; rfl
    | @step l hjl ih =>
      change maps step j (l+1) hjl.step (maps step i j hij x) = maps step i (l+1) (hij.trans hjl).step x
      rw [maps_succ step hjl,maps_succ step (hij.trans hjl)]
      exact congrArg (step l) ih

theorem maps_norm (hstep : ∀ n x, ‖step n x‖ = ‖x‖) {m n : ℕ} (h : m ≤ n) (x : A m) :
    ‖maps step m n h x‖ = ‖x‖ := by
  induction h with
  | refl => rw [maps,Nat.leRecOn_self]; rfl
  | @step l h ih =>
    rw [maps_succ]
    exact (hstep l (maps step m l h x)).trans ih

theorem maps_normFact (hstep : ∀ n x, ‖step n x‖ = ‖x‖) :
    Fact (∀ i j (h : i ≤ j) (a : A i), ‖maps step i j h a‖ = ‖a‖) :=
  ⟨fun _ _ h a => maps_norm step hstep h a⟩

theorem maps_compatible {T : Type*} (g : ∀ i, A i → T) (hg : ∀ i a, g (i+1) (step i a) = g i a)
    {i j : ℕ} (h : i ≤ j) (a : A i) : g j (maps step i j h a) = g i a := by
  induction h with
  | refl => rw [maps,Nat.leRecOn_self]; rfl
  | @step k h ih =>
    rw [maps_succ step h]
    exact (hg k (maps step i k h a)).trans ih

end IsometricSequence

def coordinateSuccessor (m : ℕ) := stageTransition m 1

theorem norm_coordinateSuccessor (m : ℕ) (x : Stage m) : ‖coordinateSuccessor m x‖ = ‖x‖ :=
  (isometry_stageTransition m 1).norm_map_of_map_zero (map_zero (coordinateSuccessor m)) x

abbrev CoordinateSystem := IsometricSequence.maps (A:=Stage) coordinateSuccessor

instance coordinateSystemFact : Fact (∀ i j (h : i ≤ j) (a : Stage i), ‖CoordinateSystem i j h a‖ = ‖a‖) where
  out := by
    intro i j h a
    induction h with
    | refl => rw [CoordinateSystem,IsometricSequence.maps,Nat.leRecOn_self]; rfl
    | @step k h ih =>
      change ‖IsometricSequence.maps (A:=Stage) coordinateSuccessor i (k+1) h.step a‖ = ‖a‖
      rw [IsometricSequence.maps_succ (A:=Stage) coordinateSuccessor h]
      exact (norm_coordinateSuccessor k (CoordinateSystem i k h a)).trans ih

abbrev CoordinateInductiveLimit := AlgebraCompletion.Carrier (IsometricLimit.Carrier CoordinateSystem)

instance : NonUnitalCStarAlgebra CoordinateInductiveLimit := AlgebraCompletion.completionCStar

def coordinateStageInclude (i : ℕ) :=
  (AlgebraCompletion.coeHom (A:=IsometricLimit.Carrier CoordinateSystem)).comp
    (IsometricLimit.stageInclude CoordinateSystem i)

theorem coordinateStageInclude_isometry (i : ℕ) : Isometry (coordinateStageInclude i) :=
  AlgebraCompletion.coe_isometry.comp (IsometricLimit.stageInclude_isometry CoordinateSystem i)

theorem coordinateStageInclude_step (i : ℕ) (a : Stage i) :
    coordinateStageInclude (i+1) (coordinateSuccessor i a) = coordinateStageInclude i a := by
  have h : CoordinateSystem i (i+1) (Nat.le_succ i) a = coordinateSuccessor i a := by
    rw [CoordinateSystem,IsometricSequence.maps_succ (A:=Stage) coordinateSuccessor (le_refl i)]
    change coordinateSuccessor i (IsometricSequence.maps (A:=Stage) coordinateSuccessor i i le_rfl a) = _
    rw [IsometricSequence.maps,Nat.leRecOn_self]
    rfl
  change ((⟦⟨i+1,coordinateSuccessor i a⟩⟧ : IsometricLimit.Carrier CoordinateSystem) : CoordinateInductiveLimit) =
    ((⟦⟨i,a⟩⟧ : IsometricLimit.Carrier CoordinateSystem) : CoordinateInductiveLimit)
  rw [← h,DirectLimit.mk_apply]

theorem dense_coordinateStageIncludes :
    Dense (⋃ i, Set.range (coordinateStageInclude i) : Set CoordinateInductiveLimit) := by
  have hd : Dense (Set.range ((↑) : IsometricLimit.Carrier CoordinateSystem → CoordinateInductiveLimit)) :=
    AlgebraCompletion.coe_dense
  apply hd.mono
  rintro _ ⟨x,rfl⟩
  obtain ⟨i,a,rfl⟩ := DirectLimit.exists_eq_mk CoordinateSystem x
  exact Set.mem_iUnion.mpr ⟨i,a,rfl⟩

end Bost.Amenable.HigsonKasparov
