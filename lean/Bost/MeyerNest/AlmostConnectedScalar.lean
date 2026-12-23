module

public import Bost.MeyerNest.GammaProper
public import Bost.MeyerNest.CoefficientUniverseShapes
public import Bost.LieQuotient.GlobalSlice
public import Bost.Analytic.C0OpenClosed

@[expose] public noncomputable section

open Set Topology CategoryTheory TopologicalSpace
open scoped ZeroAtInfty BoundedContinuousFunction

namespace Bost.MeyerNest

open Bost.KK Bost.KK.External Bost.Analytic

universe u v w

section LiftScalar

variable {X : Type} [TopologicalSpace X] (A : Type) [CStarAlgebra A]

def liftScalarSection (g : C₀(ULift.{w} X,ℂ)) : C₀(X,A) :=
  ⟨⟨fun y => g (ULift.up y) • (1 : A),
    (g.continuous.comp continuous_uliftUp).smul continuous_const⟩, by
    have h := (zero_at_infty g).comp
      (Homeomorph.ulift (X := X)).symm.isClosedEmbedding.tendsto_cocompact
    have h' := h.smul_const (1 : A)
    rw [zero_smul] at h'
    exact h'⟩

def liftScalarHom : C₀(ULift.{w} X,ℂ) →⋆ₙₐ[ℂ] C₀(X,A) where
  toFun := liftScalarSection A
  map_zero' := ZeroAtInftyContinuousMap.ext fun _ => zero_smul ℂ _
  map_add' _ _ := ZeroAtInftyContinuousMap.ext fun _ => add_smul _ _ _
  map_mul' a c := ZeroAtInftyContinuousMap.ext fun z => by
    change (a (ULift.up z) * c (ULift.up z)) • (1 : A) =
      (a (ULift.up z) • 1) * (c (ULift.up z) • 1)
    rw [smul_mul_smul_comm, mul_one]
  map_smul' r a := ZeroAtInftyContinuousMap.ext fun z => by
    change (r * a (ULift.up z)) • (1 : A) = r • a (ULift.up z) • 1
    rw [mul_smul]
  map_star' a := ZeroAtInftyContinuousMap.ext fun z => by
    change (star (a (ULift.up z))) • (1 : A) = star (a (ULift.up z) • 1)
    rw [star_smul, star_one]

theorem liftScalarHom_apply (g : C₀(ULift.{w} X,ℂ)) (z : X) :
    liftScalarHom A g z = g (ULift.up z) • (1 : A) := rfl

theorem liftScalarHom_commute (g : C₀(ULift.{w} X,ℂ)) (a : C₀(X,A)) :
    Commute (liftScalarHom A g) a := by
  refine ZeroAtInftyContinuousMap.ext fun z => ?_
  change (g (ULift.up z) • (1 : A)) * a z = a z * (g (ULift.up z) • 1)
  rw [smul_mul_assoc, one_mul, mul_smul_comm, mul_one]

theorem exists_liftScalarHom_mul_near [T2Space X] [LocallyCompactSpace X] (a : C₀(X,A))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : C₀(ULift.{w} X,ℂ), ‖a - liftScalarHom A φ * a‖ < ε := by
  have : LocallyCompactSpace (ULift.{w} X) := Homeomorph.ulift.isClosedEmbedding.locallyCompactSpace
  have hT : IsCompact {z : X | ε / 4 ≤ ‖a z‖} := isCompact_c0_superlevel a (by positivity)
  obtain ⟨φ, hφ, h1⟩ := exists_c0_one (Y := ULift.{w} X) _ (hT.image continuous_uliftUp)
  refine ⟨φ, lt_of_le_of_lt ((BoundedContinuousFunction.norm_le
    (f := (a - liftScalarHom A φ * a).toBCF) (half_pos hε).le).mpr fun z => ?_) (half_lt_self hε)⟩
  change ‖a z - (φ (ULift.up z) • (1 : A)) * a z‖ ≤ ε / 2
  rw [smul_mul_assoc, one_mul]
  by_cases hz : ε / 4 ≤ ‖a z‖
  · rw [h1 (mem_image_of_mem _ hz), Pi.one_apply, one_smul, sub_self, norm_zero]
    exact (half_pos hε).le
  · have h₁ : ‖φ (ULift.up z) • a z‖ ≤ ‖a z‖ := by
      rw [norm_smul]
      exact mul_le_of_le_one_left (norm_nonneg _) ((φ.toBCF.norm_coe_le_norm _).trans hφ)
    have h₂ := norm_sub_le (a z) (φ (ULift.up z) • a z)
    linarith [not_le.mp hz]

theorem liftScalarHom_dense [T2Space X] [LocallyCompactSpace X] :
    Dense {a : C₀(X,A) | ∃ (f : C₀(ULift.{w} X,ℂ)) (b : C₀(X,A)), liftScalarHom A f * b = a} := by
  intro a
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨φ, hφ⟩ := exists_liftScalarHom_mul_near.{w} A a hε
  exact ⟨liftScalarHom A φ * a, ⟨φ, a, rfl⟩, (dist_eq_norm _ _).trans_lt hφ⟩

theorem liftScalarHom_row {X A : Type} [TopologicalSpace X] [CStarAlgebra A] (T : X → A →⋆ₐ[ℂ] A)
    (σ : X → X) (R : C₀(X,A) → C₀(X,A)) (hR : ∀ b z, R b z = T z (b (σ z)))
    (f f' : C₀(ULift.{w} X,ℂ)) (hf : ∀ z, f' (ULift.up z) = f (ULift.up (σ z))) :
    R (liftScalarHom A f) = liftScalarHom A f' := by
  refine ZeroAtInftyContinuousMap.ext fun z => ?_
  rw [hR, liftScalarHom_apply, map_smul, map_one, ← hf, liftScalarHom_apply]

end LiftScalar

section CoefficientCenter

variable {K : Type v} [Group K] [TopologicalSpace K] (X : Obj.{0} ℂ K)
  {A : Type*} [NonUnitalCStarAlgebra A] (κ : A →⋆ₙₐ[ℂ] X.alg.carrier)

local instance : Small.{w} X.alg.carrier := by
  have : SeparableSpace X.alg.carrier := X.admissible.2.2
  exact smallOfSeparable X.alg.carrier

def coefficientCenter : A →⋆ₙₐ[ℂ] (CoefficientUniverse.obj.{0,w,v} X).alg.carrier :=
  (shrinkUp.{w} : X.alg.carrier →⋆ₙₐ[ℂ] (CoefficientUniverse.obj.{0,w,v} X).alg.carrier).comp κ

theorem coefficientCenter_commute (h : ∀ f a, Commute (κ f) a) (f : A)
    (a : (CoefficientUniverse.obj.{0,w,v} X).alg.carrier) :
    Commute (coefficientCenter.{v,w} X κ f) a := by
  have hs : (shrinkUp.{w} : X.alg.carrier →⋆ₙₐ[ℂ] (CoefficientUniverse.obj.{0,w,v} X).alg.carrier)
      (shrinkDown a) = a := Equiv.symm_apply_apply _ _
  rw [← hs]
  exact (h f (shrinkDown a)).map
    (shrinkUp.{w} : X.alg.carrier →⋆ₙₐ[ℂ] (CoefficientUniverse.obj.{0,w,v} X).alg.carrier)

theorem coefficientCenter_dense (h : Dense {a : X.alg.carrier | ∃ f b, κ f * b = a}) :
    Dense {a : (CoefficientUniverse.obj.{0,w,v} X).alg.carrier |
      ∃ f b, coefficientCenter.{v,w} X κ f * b = a} := by
  let up : X.alg.carrier →⋆ₙₐ[ℂ] (CoefficientUniverse.obj.{0,w,v} X).alg.carrier := shrinkUp.{w}
  have hs : Function.Surjective up := fun a => ⟨shrinkDown a, Equiv.symm_apply_apply _ _⟩
  have hc : Continuous up := OAI.WeakPureInfiniteness.nonUnitalStarHom_continuous up
  refine (hs.denseRange.dense_image hc h).mono ?_
  rintro _ ⟨_, ⟨f, b, rfl⟩, rfl⟩
  exact ⟨f, up b, (map_mul up (κ f) b).symm⟩

theorem coefficientCenter_action (k : K) (f f' : A) (h : X.alg.action k (κ f) = κ f') :
    (CoefficientUniverse.obj.{0,w,v} X).alg.action k (coefficientCenter.{v,w} X κ f) =
      coefficientCenter.{v,w} X κ f' := by
  change CoefficientUniverse.action X k (shrinkUp (κ f)) = shrinkUp (κ f')
  rw [← CoefficientUniverse.up_action]
  exact congrArg shrinkUp h

end CoefficientCenter

section LiftedAction

variable {ι : Type} [Fintype ι] [DecidableEq ι] (S : Lafforgue.SymGroup ι)
  {K : Type v} [Group K] [TopologicalSpace K] (ρ : K →* S.G)

@[instance_reducible]
def liftedAction : MulAction K (ULift.{w} S.V) where
  smul k y := ULift.up (ρ k • y.down)
  one_smul y := by
    change ULift.up (ρ 1 • y.down) = y
    rw [map_one, one_smul]
  mul_smul k l y := by
    change ULift.up (ρ (k * l) • y.down) = ULift.up (ρ k • ρ l • y.down)
    rw [map_mul, mul_smul]

theorem liftedContinuousSMul (hρ : Continuous ρ) :
    letI := liftedAction.{v,w} S ρ
    ContinuousSMul K (ULift.{w} S.V) := by
  let := liftedAction.{v,w} S ρ
  refine ⟨?_⟩
  change Continuous (fun p : K × ULift.{w} S.V => ULift.up.{w} (ρ p.1 • p.2.down))
  exact continuous_uliftUp.comp (Continuous.comp (g := fun p : S.G × S.V => p.1 • p.2)
    (f := fun p : K × ULift.{w} S.V => (ρ p.1, p.2.down)) Lafforgue.SymGroup.continuous_smulV
    ((hρ.comp continuous_fst).prodMk (continuous_uliftDown.comp continuous_snd)))

end LiftedAction

end Bost.MeyerNest
