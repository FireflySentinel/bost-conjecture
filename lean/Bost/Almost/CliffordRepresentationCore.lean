module

public import Bost.Almost.Clifford
public import Mathlib.Analysis.CStarAlgebra.ContinuousMap
public import Bost.Almost.DeRhamHilbertMultiplication
public import Bost.Almost.DeRhamPhaseGrading
public import Bost.Almost.DeRhamGroupWedge

@[expose] public noncomputable section

open Bost.Lafforgue.Dirac ContinuousLinearMap MeasureTheory
open scoped ENNReal ZeroAtInfty InnerProductSpace

namespace Bost.Lafforgue.Chart

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]
  (C : Chart V Q)

local notation "L2" => Lp (Lam V) 2 C.vol
local notation "CS" => C₀(V, CliffordFibre V)
local instance cliffordRepresentationFibre : CStarAlgebra (CliffordFibre V) := cliffordFibreCStar V
local instance cliffordRepresentationFibreNonUnital : NonUnitalCStarAlgebra (CliffordFibre V) :=
  @CStarAlgebra.toNonUnitalCStarAlgebra (CliffordFibre V) (cliffordFibreCStar V)
local instance cliffordRepresentationSections : NonUnitalCStarAlgebra CS := inferInstance
@[instance_reducible] def sectionStar {X B : Type*} [TopologicalSpace X] [NonUnitalCStarAlgebra B] : Star C₀(X,B) := inferInstance
local instance (priority := 2000) cliffordRepresentationSectionStar : Star CS :=
  @sectionStar V (CliffordFibre V) _ (@CStarAlgebra.toNonUnitalCStarAlgebra (CliffordFibre V) (cliffordFibreCStar V))
local instance cliffordRepresentationLamNormedAdd : NormedAddCommGroup (Lam V) :=
  inferInstanceAs (NormedAddCommGroup (PiLp 2 fun k : Fin (Module.finrank ℝ V+1) => Fib V k))
local instance cliffordRepresentationLamComplex : NormedSpace ℂ (Lam V) :=
  inferInstanceAs (NormedSpace ℂ (PiLp 2 fun k : Fin (Module.finrank ℝ V+1) => Fib V k))
local instance cliffordRepresentationLamInner : InnerProductSpace ℂ (Lam V) := instInnerProductSpaceLam
local instance cliffordRepresentationLamComplete : CompleteSpace (Lam V) := instCompleteSpaceLam
local instance cliffordRepresentationExponent : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance cliffordRepresentationInner : InnerProductSpace ℂ L2 := MeasureTheory.L2.innerProductSpace
local instance cliffordRepresentationComplete : CompleteSpace L2 := MeasureTheory.Lp.instCompleteSpace


local instance cliffordRepresentationL2Norm : NormedAddCommGroup L2 := MeasureTheory.Lp.instNormedAddCommGroup
local instance cliffordRepresentationL2Complex : NormedSpace ℂ L2 := MeasureTheory.Lp.instNormedSpace
local instance cliffordRepresentationL2Star : Star (L2 →L[ℂ] L2) := ⟨fun T => T.adjoint⟩
local instance cliffordRepresentationL2Ring : NormedRing (L2 →L[ℂ] L2) := ContinuousLinearMap.toNormedRing
local instance cliffordRepresentationL2Algebra : NormedAlgebra ℂ (L2 →L[ℂ] L2) := inferInstance
local instance cliffordRepresentationSectionRing : NonUnitalNormedRing CS := cliffordRepresentationSections.toNonUnitalNormedRing
local instance cliffordRepresentationSectionAdd : NormedAddCommGroup CS :=
  @NonUnitalNormedRing.toNormedAddCommGroup CS cliffordRepresentationSectionRing
local instance cliffordRepresentationSectionAddMonoid : AddCommMonoid CS :=
  cliffordRepresentationSectionAdd.toAddCommGroup.toAddCommMonoid
local instance cliffordRepresentationSectionMonoid : AddMonoid CS := cliffordRepresentationSectionAddMonoid.toAddMonoid
local instance cliffordRepresentationSectionComplex : NormedSpace ℂ CS := cliffordRepresentationSections.toNormedSpace
local instance cliffordRepresentationSectionModule : Module ℂ CS := cliffordRepresentationSectionComplex.toModule
local instance cliffordRepresentationSectionDistrib : DistribMulAction ℂ CS := cliffordRepresentationSectionModule.toDistribMulAction

def cliffordMultiply (f : CS) : L2 →L[ℂ] L2 :=
  C.hilbertPointField 0 (fun x => (f x).val) (continuous_subtype_val.comp f.continuous)
    (norm_nonneg f) (fun x => f.toBCF.norm_coe_le_norm x)

theorem cliffordMultiply_coe (f : CS) (u : L2) :
    ((C.cliffordMultiply f u : L2) : V → Lam V) =ᵐ[C.vol] fun x => (f x).val (u x) :=
  C.hilbertPointField_coe _ _ _ _ _ u

set_option backward.isDefEq.respectTransparency false in
theorem cliffordMultiply_star (f : CS) : star (C.cliffordMultiply f) = C.cliffordMultiply (star f) := by
  let P := fun x => (f x).val
  have hP : Continuous P := continuous_subtype_val.comp f.continuous
  have hPb : ∀ x, ‖P x‖ ≤ ‖f‖ := fun x => f.toBCF.norm_coe_le_norm x
  change star (C.hilbertPointField 0 P hP (norm_nonneg f) hPb) = _
  rw [C.hilbertPointField_star]
  apply C.hilbertPointField_congr
  intro x
  rfl

section Generic

variable {X B H : Type*} [TopologicalSpace X] [MeasurableSpace X] (μ : Measure X)
  [NonUnitalCStarAlgebra B] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

local instance pointFieldInner : InnerProductSpace ℂ (Lp H 2 μ) := MeasureTheory.L2.innerProductSpace
local instance pointFieldComplete : CompleteSpace (Lp H 2 μ) := MeasureTheory.Lp.instCompleteSpace

variable (ρ : B →⋆ₙₐ[ℂ] (H →L[ℂ] H))
  (F : C₀(X,B) → (Lp H 2 μ →L[ℂ] Lp H 2 μ))
  (hF : ∀ f u, ((F f u : Lp H 2 μ) : X → H) =ᵐ[μ] fun x => ρ (f x) (u x))
  (hStar : ∀ f, star (F f) = F (star f))

def pointFieldHom : C₀(X,B) →⋆ₙₐ[ℂ] (Lp H 2 μ →L[ℂ] Lp H 2 μ) where
  toFun := F
  map_star' f := (hStar f).symm
  map_zero' := by
    apply ContinuousLinearMap.ext
    intro u
    apply Lp.ext
    filter_upwards [hF 0 u, Lp.coeFn_zero (E := H) (p := 2) (μ := μ)] with x hx hz
    change F 0 u x = (0 : Lp H 2 μ) x
    rw [hx,hz,ZeroAtInftyContinuousMap.zero_apply,map_zero,zero_apply]
    rfl
  map_add' f h := by
    apply ContinuousLinearMap.ext
    intro u
    apply Lp.ext
    filter_upwards [hF (f+h) u, hF f u, hF h u,Lp.coeFn_add (F f u) (F h u)] with x hx hf hh ha
    change F (f+h) u x = (F f u + F h u) x
    rw [hx,ha,Pi.add_apply,hf,hh,ZeroAtInftyContinuousMap.add_apply,map_add,add_apply]
  map_mul' f h := by
    apply ContinuousLinearMap.ext
    intro u
    apply Lp.ext
    filter_upwards [hF (f*h) u,hF h u,hF f (F h u)] with x hx hh hf
    change F (f*h) u x = F f (F h u) x
    rw [hx,hf,hh,ZeroAtInftyContinuousMap.mul_apply,map_mul,mul_apply_eq_comp]
  map_smul' z f := by
    apply ContinuousLinearMap.ext
    intro u
    apply Lp.ext
    filter_upwards [hF (z • f) u,hF f u,Lp.coeFn_smul z (F f u)] with x hx hf hs
    change F (z • f) u x = (z • F f u) x
    rw [hx,hs,Pi.smul_apply,hf,ZeroAtInftyContinuousMap.smul_apply,map_smul,smul_apply]

end Generic

def cliffordRepresentation : CS →⋆ₙₐ[ℂ] (L2 →L[ℂ] L2) :=
  pointFieldHom C.vol (ClAlg V).subtype.toNonUnitalStarAlgHom C.cliffordMultiply
    C.cliffordMultiply_coe C.cliffordMultiply_star

theorem cliffordRepresentation_grade [IsTopologicalGroup Q] (f : CS) (u : L2) :
    C.deRhamHilbertParity (C.cliffordMultiply f u) =
      C.cliffordMultiply (cliffordSectionGrade (V := V) f) (C.deRhamHilbertParity u) := by
  apply Lp.ext
  filter_upwards [C.deRhamHilbertParity_coe (C.cliffordMultiply f u), C.cliffordMultiply_coe f u,
    C.cliffordMultiply_coe (cliffordSectionGrade (V := V) f) (C.deRhamHilbertParity u),C.deRhamHilbertParity_coe u]
    with x hx hf hg hu
  calc
    _ = lamGrading V (C.cliffordMultiply f u x) := hx
    _ = lamGrading V ((f x).val (u x)) := congrArg (lamGrading V) hf
    _ = (cliffordSectionGrade (V := V) f x).val (lamGrading V (u x)) := by
      change lamGrading V ((f x).val (u x)) =
        (lamGrading V).conjStarAlgEquiv (f x).val (lamGrading V (u x))
      rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, LinearIsometryEquiv.symm_apply_apply]
    _ = (cliffordSectionGrade (V := V) f x).val (C.deRhamHilbertParity u x) :=
      congrArg ((cliffordSectionGrade (V := V) f x).val) hu.symm
    _ = _ := hg.symm


end Bost.Lafforgue.Chart
