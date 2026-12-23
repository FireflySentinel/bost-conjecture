module

public import Bost.Amenable.HigsonKasparovBottEquivariance
public import Bost.Amenable.HigsonKasparovLimitGrading
public import Bost.Amenable.HigsonKasparovProperAlgebra
public import Bost.Analytic.GradedMultiplierCycle

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace
open scoped MultiplierAlgebra

namespace Bost.Amenable.HigsonKasparov

variable {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [Group G] (A : AffineData H G)

theorem bottEquivarianceElement_mul (g h : G) :
    bottEquivarianceElement A (g*h) =
      hilbertAlgebraAction A g (bottEquivarianceElement A h)+bottEquivarianceElement A g := by
  let α := hilbertAlgebraAction A
  let u := globalBottApproximant H
  let D := bottEquivarianceElement A
  have h₁ := tendsto_bottEquivarianceElement A (g*h)
  have h₂ := ((α.continuous g).tendsto (D h)).comp (tendsto_bottEquivarianceElement A h)
  have h₃ := tendsto_bottEquivarianceElement A g
  apply tendsto_nhds_unique h₁
  have he (n : ℕ) : α (g*h) (u n)-u n = α g (α h (u n)-u n)+(α g (u n)-u n) := by
    rw [α.mul_apply,map_sub]
    abel
  change Tendsto (fun n => α g (α h (u n)-u n)) atTop _ at h₂
  rw [show (fun n => α (g*h) (u n)-u n) = (fun n => α g (α h (u n)-u n)+(α g (u n)-u n)) from funext he]
  exact h₂.add h₃

theorem bottEquivarianceElement_one : bottEquivarianceElement A 1 = 0 := by
  have h := norm_bottEquivarianceElement A 1
  rw [cocycle_one,norm_zero,mul_zero] at h
  exact norm_le_zero_iff.mp h

variable [TopologicalSpace G] [IsTopologicalGroup G]

theorem continuous_bottEquivarianceElement (hcocycle : Continuous A.cocycle) :
    Continuous (bottEquivarianceElement A) := by
  let D := bottEquivarianceElement A
  let α := hilbertAlgebraAction A
  have hzero : Tendsto D (𝓝 1) (𝓝 0) := by
    apply squeeze_zero_norm (a:=fun g => 2*‖A.cocycle g‖)
    · intro g
      exact norm_bottEquivarianceElement A g
    · have h := (hcocycle.tendsto 1).norm.const_mul 2
      rw [cocycle_one,norm_zero,mul_zero] at h
      exact h
  apply continuous_iff_continuousAt.mpr
  intro g
  have ht : Tendsto (fun h : G => g⁻¹*h) (𝓝 g) (𝓝 1) := by
    have h : Continuous (fun h : G => g⁻¹*h) := continuous_const.mul continuous_id
    have ht := h.tendsto g
    rwa [inv_mul_cancel] at ht
  have hu := ((α.continuous g).tendsto 0).comp (hzero.comp ht)
  rw [map_zero] at hu
  have hv := hu.add_const (D g)
  rw [zero_add] at hv
  have he (h : G) : D h = α g (D (g⁻¹*h))+D g := by
    rw [← bottEquivarianceElement_mul,← mul_assoc,mul_inv_cancel,one_mul]
  change Tendsto (fun h => α g (D (g⁻¹*h))+D g) (𝓝 g) (𝓝 (D g)) at hv
  change Tendsto D (𝓝 g) (𝓝 (D g))
  simpa only [← he] using hv

variable (H)
local notation "M" => Bost.Analytic.selfHilbertModule (𝕜:=ℂ) (B:=HilbertAlgebra H)

local instance bottAdjointableStar : StarRing (M).adjointable :=
  Bost.Analytic.HilbertModule.instStarRingSubtypeContinuousLinearMapIdVMemSubalgebraAdjointable M

theorem globalBottTransform_isAdjoint :
    (M).IsAdjoint (globalBottTransform H).fst (globalBottTransform H).fst := by
    intro x y
    change star ((globalBottTransform H).fst x)*y = star x*((globalBottTransform H).fst y)
    let u := globalBottApproximant H
    let F := globalBottTransform H
    have ht (z : HilbertAlgebra H) : Tendsto (fun n => u n*z) atTop (𝓝 (F.fst z)) :=
      StrictLimit.tendsto_left u 1 zero_le_one (norm_globalBottApproximant H) _ _ z
    have hx := (((continuous_star.tendsto _).comp (ht x))).mul_const y
    have hy := (ht y).const_mul (star x)
    have he (n : ℕ) : star (u n*x)*y = star x*(u n*y) := by
      rw [star_mul,globalBottApproximant_star,mul_assoc]
    change Tendsto (fun n => star (u n*x)*y) atTop _ at hx
    simp_rw [he] at hx
    exact tendsto_nhds_unique hx hy

def globalBottAdjointable : (M).adjointable :=
  ⟨(globalBottTransform H).fst, (globalBottTransform H).fst, globalBottTransform_isAdjoint H⟩

theorem globalBottAdjointable_star : star (globalBottAdjointable H) = globalBottAdjointable H := by
  apply Subtype.ext
  exact ((M).isAdjoint_star _).unique (globalBottTransform_isAdjoint H)

theorem globalBottAdjointable_square :
    (globalBottAdjointable H).val*(globalBottAdjointable H).val-1 =
      Bost.Analytic.selfLeft (𝕜:=ℂ) (-globalBottDefect H) := by
  apply ContinuousLinearMap.ext
  intro x
  change (globalBottTransform H).fst ((globalBottTransform H).fst x)-x = (-globalBottDefect H)*x
  rw [globalBottTransform_square,neg_mul]
  abel

variable {H}

local instance bottActionPreservesStar : (hilbertAlgebraAction A).PreservesStar :=
  hilbertAlgebraAction_preservesStar A

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem globalBottAdjointable_equivariance (g : G) :
    (Bost.Analytic.selfEquivariantModule (hilbertAlgebraAction A)).translateMap g (globalBottAdjointable H).val-
      (globalBottAdjointable H).val = Bost.Analytic.selfLeft (𝕜:=ℂ) (bottEquivarianceElement A g) := by
  apply ContinuousLinearMap.ext
  intro x
  exact globalBottTransform_equivariance A g x

variable [SeparableSpace H]

def dualDiracCycle (hlinear : ∀ x, Continuous fun g => A.linear g x)
    (hcocycle : Continuous A.cocycle) :
    Bost.Analytic.GradedKasparovCycle
      (Bost.Analytic.CoefficientGrading.trivial (Bost.IsometricAction.trivial : Bost.IsometricAction ℂ G ℂ))
      (hilbertAlgebraGrading A) := by
  let _ : SeparableSpace (HilbertAlgebra H) := hilbertAlgebra_separable H
  let _ : (hilbertAlgebraAction A).StronglyContinuous := hilbertAlgebraAction_stronglyContinuous A hlinear hcocycle
  exact Bost.Analytic.gradedMultiplierCycle (hilbertAlgebraGrading A) (globalBottAdjointable H)
    (globalBottTransform_odd H) (globalBottAdjointable_star H)
    ((globalBottAdjointable_square H).symm ▸ Bost.Analytic.cstarSelfLeft_compact (-globalBottDefect H))
    (fun g => (globalBottAdjointable_equivariance A g).symm ▸ Bost.Analytic.cstarSelfLeft_compact (bottEquivarianceElement A g))
    (((ContinuousLinearMap.mul ℂ (HilbertAlgebra H)).continuous.comp (continuous_bottEquivarianceElement A hcocycle)).congr
      fun g => (globalBottAdjointable_equivariance A g).symm)

end Bost.Amenable.HigsonKasparov
