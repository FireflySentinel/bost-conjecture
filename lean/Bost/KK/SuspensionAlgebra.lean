module

public import Bost.Statement.Algebra
public import Bost.KK.SuspensionSections
public import Bost.KK.RealCStar.Basic
public import Bost.TopSide.Separable
public import Bost.LocallyCompact.HaarConvolution
public import Bost.Analytic.CrossedInvolution
public import Mathlib.Topology.Homotopy.HomotopyGroup
public import Mathlib.Analysis.CStarAlgebra.Unitization
public import Mathlib.Analysis.Normed.Ring.Units
public import Mathlib.Tactic.NoncommRing

@[expose] public section

noncomputable section
open Set Filter Topology Metric TopologicalSpace OnePoint
open scoped ZeroAtInfty BoundedContinuousFunction

namespace Bost.KK.Suspension

open Statement

section Cube

theorem isOpen_openCube (m : ℕ) : IsOpen (openCube m) := by
  refine isOpen_compl_iff.mpr ?_
  have : Cube.boundary (Fin m) = ⋃ i, ({y | y i = 0} ∪ {y | y i = 1}) := by
    ext y
    simp [Cube.boundary]
  rw [this]
  exact isClosed_iUnion_of_finite fun i =>
    (isClosed_eq (_root_.continuous_apply i) continuous_const).union
      (isClosed_eq (_root_.continuous_apply i) continuous_const)

instance locallyCompactSpace_openCube (m : ℕ) : LocallyCompactSpace (openCube m) :=
  (isOpen_openCube m).locallyCompactSpace

end Cube

section Separable

variable {Y X : Type*} [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y]
  [SecondCountableTopology Y] [NormedAddCommGroup X] [SecondCountableTopology X]

omit [LocallyCompactSpace Y] [SecondCountableTopology Y] [SecondCountableTopology X] in
theorem norm_toOnePoint (f : C₀(Y, X)) : ‖ZeroAtInftyContinuousMap.toOnePoint f‖ = ‖f‖ := by
  apply le_antisymm
  · refine (ContinuousMap.norm_le _ (norm_nonneg f)).mpr fun p => ?_
    induction p using OnePoint.rec with
    | infty => simp
    | coe x => exact norm_apply_le f x
  · refine (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr fun x => ?_
    exact (ZeroAtInftyContinuousMap.toOnePoint f).norm_coe_le_norm (x : OnePoint Y)

instance secondCountableTopology_c0 : SecondCountableTopology C₀(Y, X) := by
  have h : Isometry (fun f : C₀(Y, X) => ZeroAtInftyContinuousMap.toOnePoint f) :=
    AddMonoidHomClass.isometry_of_norm (ZeroAtInftyContinuousMap.toOnePointAddMonoidHom Y X)
      fun f => norm_toOnePoint f
  exact h.isEmbedding.secondCountableTopology

end Separable

section Positive

variable {𝕜 : Type} [RCLike 𝕜] {Y B : Type*} [TopologicalSpace Y] [T2Space Y]
  [NonUnitalNormedRing B] [StarRing B] [CStarRing B] [NormedSpace 𝕜 B] [StarModule 𝕜 B]
  [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B]

omit [CompleteSpace B] in
theorem eq_zero_of_star_mul_self_eq_zero {b : B} (h : star b * b = 0) : b = 0 := by
  have : ‖b‖ * ‖b‖ = 0 := by rw [← CStarRing.norm_star_mul_self, h, norm_zero]
  exact norm_eq_zero.mp (mul_self_eq_zero.mp this)

theorem isPos_of_forall (hB : IsCStar 𝕜 B) (p : C₀(Y, B)) (hp : ∀ t, RealCStar.IsPos (p t)) :
    RealCStar.IsPos p := by
  obtain ⟨c, hc⟩ := RealCStar.isPos_continuousMap_of_forall hB
    (ZeroAtInftyContinuousMap.toOnePoint p) fun s => by
      induction s using OnePoint.rec with
      | infty => exact ⟨0, by simp⟩
      | coe t => exact hp t
  have hinf : c ∞ = 0 := by
    have h := congrArg (fun f : C(OnePoint Y, B) => f ∞) hc
    change (0 : B) = star (c ∞) * c ∞ at h
    exact eq_zero_of_star_mul_self_eq_zero h.symm
  refine ⟨c.toZeroAtInfty, ZeroAtInftyContinuousMap.ext fun t => ?_⟩
  change p t = star (c t - c ∞) * (c t - c ∞)
  rw [hinf, sub_zero]
  exact congrArg (fun f : C(OnePoint Y, B) => f t) hc

theorem one_add_inr_mul_one_add_inr {R : Type*} [NonUnitalRing R] [Module 𝕜 R]
    [IsScalarTower 𝕜 R R] [SMulCommClass 𝕜 R R] (r s : R) :
    (1 + (r : Unitization 𝕜 R)) * (1 + (s : Unitization 𝕜 R)) =
      1 + ((r + s + r * s : R) : Unitization 𝕜 R) := by
  rw [Unitization.inr_add, Unitization.inr_add, Unitization.inr_mul]
  noncomm_ring

variable (𝕜) in
def quasiInv (b : B) : B := (Ring.inverse (1 + (b : Unitization 𝕜 B))).snd

omit [StarRing B] [CStarRing B] [StarModule 𝕜 B] [CompleteSpace B] in
theorem inverse_one_add_inr (b : B) (h : IsUnit (1 + (b : Unitization 𝕜 B))) :
    Ring.inverse (1 + (b : Unitization 𝕜 B)) = 1 + ((quasiInv 𝕜 b : B) : Unitization 𝕜 B) := by
  have h1 := Ring.mul_inverse_cancel _ h
  have hf : (Ring.inverse (1 + (b : Unitization 𝕜 B))).fst = 1 := by
    have := congrArg (fun z : Unitization 𝕜 B => z.fst) h1
    simpa using this
  ext
  · simp [hf]
  · simp [quasiInv]

omit [StarRing B] [CStarRing B] [StarModule 𝕜 B] [CompleteSpace B] in
theorem quasiInv_spec (b : B) (h : IsUnit (1 + (b : Unitization 𝕜 B))) :
    b + quasiInv 𝕜 b + b * quasiInv 𝕜 b = 0 ∧ quasiInv 𝕜 b + b + quasiInv 𝕜 b * b = 0 := by
  have h1 := Ring.mul_inverse_cancel _ h
  have h2 := Ring.inverse_mul_cancel _ h
  rw [inverse_one_add_inr b h, one_add_inr_mul_one_add_inr] at h1 h2
  constructor
  · have := add_eq_left.mp h1
    exact Unitization.inr_injective (R := 𝕜) (by rw [this, Unitization.inr_zero])
  · have := add_eq_left.mp h2
    exact Unitization.inr_injective (R := 𝕜) (by rw [this, Unitization.inr_zero])

omit [StarModule 𝕜 B] in
theorem continuousAt_quasiInv (b : B) (h : IsUnit (1 + (b : Unitization 𝕜 B))) :
    ContinuousAt (quasiInv 𝕜) b := by
  have hf : ContinuousAt (fun c : B => 1 + (c : Unitization 𝕜 B)) b :=
    (continuous_const.add (Unitization.continuous_inr (𝕜 := 𝕜) (A := B))).continuousAt
  have hc : ContinuousAt (fun c : B => Ring.inverse (1 + (c : Unitization 𝕜 B))) b :=
    ContinuousAt.comp_of_eq (NormedRing.inverse_continuousAt h.unit) hf h.unit_spec.symm
  exact (Unitization.continuous_snd (𝕜 := 𝕜) (A := B)).continuousAt.comp hc

omit [StarModule 𝕜 B] in
omit [T2Space Y] in
theorem isCStar_c0 (hB : IsCStar 𝕜 B) : IsCStar 𝕜 C₀(Y, B) := by
  intro a
  let x : C₀(Y, B) := star a * a
  have hu (t : Y) : IsUnit (1 + ((x t : B) : Unitization 𝕜 B)) := by
    have h := hB (a t)
    rwa [← Unitization.inr_star, ← Unitization.inr_mul] at h
  have hu0 : IsUnit (1 + ((0 : B) : Unitization 𝕜 B)) := by simp
  have h0 : quasiInv 𝕜 (0 : B) = 0 := by
    have := (quasiInv_spec (0 : B) hu0).1
    simpa using this
  let y : C₀(Y, B) := ⟨⟨fun t => quasiInv 𝕜 (x t), continuous_iff_continuousAt.mpr fun t =>
      (continuousAt_quasiInv (x t) (hu t)).comp x.continuous.continuousAt⟩, by
    have := (continuousAt_quasiInv (0 : B) hu0).tendsto.comp
      (ZeroAtInftyContinuousMapClass.zero_at_infty x)
    rwa [h0] at this⟩
  have e1 : x + y + x * y = 0 :=
    ZeroAtInftyContinuousMap.ext fun t => (quasiInv_spec (x t) (hu t)).1
  have e2 : y + x + y * x = 0 :=
    ZeroAtInftyContinuousMap.ext fun t => (quasiInv_spec (x t) (hu t)).2
  refine ⟨⟨1 + (x : Unitization 𝕜 C₀(Y, B)), 1 + (y : Unitization 𝕜 C₀(Y, B)), ?_, ?_⟩, ?_⟩
  · rw [one_add_inr_mul_one_add_inr, e1, Unitization.inr_zero, add_zero]
  · rw [one_add_inr_mul_one_add_inr, e2, Unitization.inr_zero, add_zero]
  · change 1 + (x : Unitization 𝕜 C₀(Y, B)) = _
    rw [← Unitization.inr_star, ← Unitization.inr_mul]

end Positive

section Action

variable {𝕜 : Type} [RCLike 𝕜] {G : Type*} [Group G] {A : Type*} [NonUnitalNormedRing A]
  [NormedSpace 𝕜 A] [StarRing A] [CStarRing A] (α : IsometricAction 𝕜 G A)

instance preservesStar_suspensionAction [α.PreservesStar] (m : ℕ) :
    (suspensionAction α m).PreservesStar where
  map_star g f := ZeroAtInftyContinuousMap.ext fun x =>
    IsometricAction.PreservesStar.map_star g (f x)

instance stronglyContinuous_suspensionAction [TopologicalSpace G] [α.StronglyContinuous] (m : ℕ) :
    (suspensionAction α m).StronglyContinuous where
  continuous_orbit f := continuous_of_lipschitz_family (fun g a => α g a) 1 zero_le_one
    (fun g x y => by rw [one_mul, ← map_sub, α.norm_apply])
    (fun a => IsometricAction.StronglyContinuous.continuous_orbit a) f _ fun _ _ => rfl

end Action

end Bost.KK.Suspension
