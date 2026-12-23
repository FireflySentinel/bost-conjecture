module

public import Bost.Criterion.Haar.CompactGreenJulgCompressCycle
public import Bost.Criterion.Haar.CompactGreenJulgComplement
public import Bost.KK.Group.AddCommGroup
public import Bost.KK.Uniqueness.Module
public import Bost.Analytic.GradedMultiplierCycle

@[expose] public noncomputable section

namespace Bost.Criterion.Haar

open Analytic KK.Group Set Statement

variable {B : Type*} [NonUnitalCStarAlgebra B]

local instance greenCompressClassCStar : Fact (IsCStar ℂ B) := ⟨cstar_isCStar_generic B⟩
local notation "τ" => (IsometricAction.trivial : IsometricAction ℂ Unit ℂ)
local notation "β" => (IsometricAction.trivial : IsometricAction ℂ Unit B)

instance greenCompressTrivialSC : (τ).StronglyContinuous := ⟨fun _ => continuous_const⟩
instance greenCompressCoeffSC : (β).StronglyContinuous := ⟨fun _ => continuous_const⟩

def ordinaryContinuous {A C : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra C]
    {α : IsometricAction ℂ PUnit.{1} A} {δ : IsometricAction ℂ PUnit.{1} C}
    (d : KasparovCycle α δ) : ContinuousKasparovCycle α δ where
  toKasparovCycle := d
  continuous_domain := ⟨fun _ => continuous_of_discreteTopology⟩
  continuous_codomain := ⟨fun _ => continuous_of_discreteTopology⟩
  continuous_module := ⟨fun _ => continuous_of_discreteTopology⟩
  continuous_equivariance_defect _ := continuous_of_discreteTopology


variable (c : KasparovCycle τ (IsometricAction.trivial : IsometricAction ℂ PUnit.{1} B))

local notation "M" => c.E.hilbert
local notation "D" => c.E.hilbert.adjointable
local notation "P" => scalarCycleProjection c
local notation "q" => (1-scalarCycleProjection c)
local notation "Vq" => HilbertModule.complementRange M P
local notation "hq" => (scalarCycleProjection_square c)
local notation "hs" => (scalarCycleProjection_star c)
local notation "K" => HilbertModule.complementModule M P hq

theorem complementOperator_commute (hF : Commute c.operator P) : Commute c.operator q :=
  (Commute.one_right _).sub_right hF

theorem complementGrading_commute : Commute c.grading q :=
  (Commute.one_right _).sub_right (scalarCycleProjection_grading c)

abbrev complementCycleOperator (hF : Commute c.operator P) : (K).adjointable :=
  (M).closedModuleRestrict (Vq) ((M).complementRange_closed P hq) ((M).complementRange_right P)
    q ((M).projectionComplement_star P hs) ((M).complementRange_eq P)
    c.operator (complementOperator_commute c hF)

abbrev complementCycleGrading : (K).adjointable :=
  (M).closedModuleRestrict (Vq) ((M).complementRange_closed P hq) ((M).complementRange_right P)
    q ((M).projectionComplement_star P hs) ((M).complementRange_eq P)
    c.grading (complementGrading_commute c)

abbrev complementEquivariant : EquivariantHilbertModule β where
  hilbert := K
  act _ := LinearIsometryEquiv.refl ℂ _
  act_one _ := rfl
  act_mul _ _ _ := rfl
  act_right _ _ _ := rfl
  act_inner _ _ _ := rfl

def scalarComplementCycle (hF : Commute c.operator P) : KasparovCycle τ β where
  E := complementEquivariant c
  countablyGenerated := (M).closedModuleProject_countablyGenerated (Vq) ((M).complementRange_closed P hq)
    ((M).complementRange_right P) q ((M).projectionComplement_square P hq)
    ((M).complementRange_eq P) c.countablyGenerated
  grading := complementCycleGrading c
  grading_star := by
    refine ((M).closedModuleRestrict_star (Vq) ((M).complementRange_closed P hq)
      ((M).complementRange_right P) q ((M).projectionComplement_star P hs) ((M).complementRange_eq P)
      c.grading (complementGrading_commute c)).trans ?_
    exact Subtype.ext (ContinuousLinearMap.ext fun x => Subtype.ext (congrArg (fun T : D => T.val x.val) c.grading_star))
  grading_square := Subtype.ext (ContinuousLinearMap.ext fun x => Subtype.ext
    (congrArg (fun T : D => T.val x.val) c.grading_square))
  grading_equivariant _ := Subtype.ext (ContinuousLinearMap.ext fun _ => rfl)
  representation := 0
  representation_star _ x y := by
    change (K).inner 0 y=(K).inner x 0
    rw [(K).inner_zero_left,(K).inner_zero_right]
  representation_bound _ := by simp
  representation_even _ := by simp
  representation_equivariant g _ := ((complementEquivariant c).translateMap g).map_zero
  operator := complementCycleOperator c hF
  operator_odd := Subtype.ext (ContinuousLinearMap.ext fun x => Subtype.ext
    (congrArg (fun T : D => T.val x.val) c.operator_odd))
  compact_commutator _ := by simp
  compact_square _ := by simp
  compact_adjoint _ := by simp
  compact_equivariance _ _ := by simp

theorem scalarComplement_degenerate (hF : Commute c.operator P) : (scalarComplementCycle c hF).Degenerate := by
  refine ⟨?_,?_,?_,?_⟩
  · intro _
    change _*0=0*_
    rw [mul_zero,zero_mul]
  · intro _
    change _*0=0
    rw [mul_zero]
  · intro _
    change _*0=0
    rw [mul_zero]
  · intro _ _
    change _*0=0
    rw [mul_zero]

variable (V : Submodule ℂ c.E.hilbert.V) (hV : IsClosed (V : Set c.E.hilbert.V))
  (hr : ∀ (b : B) (v : V), c.E.hilbert.right b v.val ∈ V)
  (he : (V : Set c.E.hilbert.V)=range (scalarCycleProjection c).val)
  (hF : Commute c.operator (scalarCycleProjection c))

local notation "N" => HilbertModule.closedModule M V hV hr
local notation "S" => sumModule (N) (K)
local notation "J" => HilbertModule.closedModuleSumIso M V hV hr P hq hs he

def scalarCompressionEquiv : CycleEquiv
    (sumCycle (scalarRestrictedCycle c V hV hr he hF) (scalarComplementCycle c hF)) c where
  map := (J).toContinuousLinearEquiv
  right x b := KK.Uniqueness.right_of_inner (J) ((M).closedModuleSum_inner V hV hr P hq hs he) x b
  inner x y := (M).closedModuleSum_inner V hV hr P hq hs he x y
  action g x := by
    have hg : g=1 := Subsingleton.elim _ _
    subst g
    change (J) x=c.E.act 1 ((J) x)
    rw [c.E.act_one]
  grading x := by
    change c.grading.val x.1.val+c.grading.val x.2.val=c.grading.val (x.1.val+x.2.val)
    rw [map_add]
  representation a x := by
    change a • x.1.val+0=c.representation a (x.1.val+x.2.val)
    rw [add_zero,scalarCycleRepresentation,smul_apply,map_add]
    have hx : (P).val x.1.val=x.1.val := congrArg Subtype.val
      ((M).closedModuleProject_include V hV hr P hq he x.1)
    have hy0 : x.2.val ∈ range (q).val := x.2.property
    obtain ⟨z,hz⟩ := hy0
    have hy : (P).val x.2.val=0 := by
      rw [← hz]
      have hzero : P*q=0 := by rw [mul_sub,mul_one,hq,sub_self]
      exact congrArg (fun T : D => T.val z) hzero
    rw [hx,hy,add_zero]
  operator x := by
    change c.operator.val x.1.val+c.operator.val x.2.val=c.operator.val (x.1.val+x.2.val)
    rw [map_add]

end Bost.Criterion.Haar
