module

public import Bost.KK.BottDirac.SpinorCompact
public import Bost.KK.BottDirac.CoefficientNorm
public import Bost.KK.BottScalarCycle
public import Bost.KK.BottCube
public import Mathlib.Analysis.Normed.Group.ZeroAtInfty
public import Bost.KK.BottDirac.SpinorUnit

@[expose] public noncomputable section
open CategoryTheory TopologicalSpace Set Filter ContinuousLinearMap
open scoped ZeroAtInfty BoundedContinuousFunction InnerProductSpace

namespace Bost.KK.BottDirac
open Analytic Statement Criterion.Universal BottTensor BottScalarCycle Suspension

universe u v
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  (X : Obj.{u} 𝕜 G)

local notation "B₀" => X.alg.carrier
local notation "M" => selfHilbertModule (𝕜:=𝕜) (B:=B₀)
local notation "H" => HS 𝕜
local notation "L" => HilbertTensor.hilb M H
local notation "W" => C₀(Euc,B₀)
local notation "CA" => C₀(openCube 8,B₀)

local instance coefficientFact : Fact (IsCStar 𝕜 B₀) := ⟨X.admissible.2.1⟩
local instance coefficientStar : StarRing (L).adjointable :=
  HilbertModule.instStarRingSubtypeContinuousLinearMapIdVMemSubalgebraAdjointable L

def unitVector : H := Classical.choose (exists_spinor_unit 𝕜)
theorem unitVector_norm : ‖unitVector (𝕜:=𝕜)‖ = 1 := Classical.choose_spec (exists_spinor_unit 𝕜)

abbrev diracModule : EquivariantHilbertModule X.alg.action :=
  tensorModule X H (unitVector (𝕜:=𝕜)) unitVector_norm

def pullHom : CA →ₙₐ[𝕜] W where
  toFun := BottCube.pull (BottCube.homeo 8).symm
  map_zero' := by ext x; rfl
  map_add' _ _ := by ext x; rfl
  map_smul' _ _ := by ext x; rfl
  map_mul' _ _ := by ext x; rfl

def diracOperator : (L).adjointable := matrixAmp X H (-F 𝕜)
def diracGrading : (L).adjointable := matrixAmp X H (gamma 𝕜)

theorem map_star_eq {k A D : Type*} [CommSemiring k] [Ring A] [Ring D]
    [Algebra k A] [Algebra k D] [StarRing A] [StarRing D]
    (f : A →⋆ₐ[k] D) (a : A) (h : star a = a) : star (f a) = f a :=
  (map_star f a).symm.trans (congrArg f h)

theorem map_square_one {k A D : Type*} [CommSemiring k] [Ring A] [Ring D]
    [Algebra k A] [Algebra k D] [StarRing A] [StarRing D]
    (f : A →⋆ₐ[k] D) (a : A) (h : a*a = 1) : f a * f a = 1 :=
  (map_mul f a a).symm.trans ((congrArg f h).trans (map_one f))

theorem map_odd {k A D : Type*} [CommSemiring k] [Ring A] [Ring D]
    [Algebra k A] [Algebra k D] [StarRing A] [StarRing D]
    (f : A →⋆ₐ[k] D) (a b : A) (h : a*b = -(b*a)) : f a * f b = -(f b*f a) := by
  rw [← map_mul, h,map_neg,map_mul]

theorem diracOperator_star : star (diracOperator X) = diracOperator X :=
  map_star_eq (ampHom X H) (-F 𝕜) (by rw [star_neg,F_star])

theorem diracGrading_star : star (diracGrading X) = diracGrading X :=
  map_star_eq (ampHom X H) (gamma 𝕜) (gamma_star 𝕜)

theorem diracGrading_square : diracGrading X * diracGrading X = 1 :=
  map_square_one (ampHom X H) (gamma 𝕜) (gamma_square 𝕜)

theorem diracOperator_odd : diracGrading X * diracOperator X =
    -(diracOperator X * diracGrading X) :=
  map_odd (ampHom X H) (gamma 𝕜) (-F 𝕜) (by rw [mul_neg,neg_mul,gamma_F])

theorem c0_vanishes (f : C₀(Euc,𝕜)) : Vanishes f.toBCF := by
  intro ε hε
  obtain ⟨r,hr⟩ := ZeroAtInftyContinuousMapClass.norm_le f ε hε
  refine ⟨max 1 r,lt_of_lt_of_le zero_lt_one (le_max_left _ _),fun t ht => ?_⟩
  exact (hr t ((le_max_right _ _).trans_lt ht)).le

theorem coeff_compact_of_scalar (T : SOp 𝕜) (hT : IsCompactOperator T) (b : B₀) :
    (matrixAmp X H T).val * (coeffAmp H B₀ M (leftAdj B₀ b)).val ∈ (L).compactOperators := by
  apply scalarCoeffAmpCompact H B₀ M
  · exact compactOperator_mem_scalar H _ hT
  · exact selfLeft_mem_compact (RealCStar.mem_closure_span_mul_star_rclike X.admissible.2.1 b)


end Bost.KK.BottDirac
