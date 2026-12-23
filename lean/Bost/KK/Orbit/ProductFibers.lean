module

public import Bost.KK.Orbit.ProductFiberData
public import Bost.KK.Orbit.RestrictionBasic

@[expose] public noncomputable section

open scoped Classical ZeroAtInfty
open ContinuousLinearMap CategoryTheory

namespace Bost.KK.Orbit

open Analytic Statement LocallyCompact Uniqueness

universe u v
set_option backward.isDefEq.respectTransparency false
set_option allowUnsafeReducibility true
attribute [local reducible] ProductWith Obj.res Obj.pullback StarObj

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  (U : OpenSubgroup G) {X : Obj.{u} 𝕜 U} {Y : Obj.{u} 𝕜 G}
  (c : X.Cycle (Y.res U.toSubgroup)) (e : (indObj U X).Cycle Y)

local instance orbitFiberOpsCoeff : Fact (IsCStar 𝕜 Y.alg.carrier) := ⟨Y.admissible.2.1⟩

local notation "A" => Y.alg.carrier
local notation "M₀" => c.E.hilbert
local notation "J" => fun _ : Cosets U => Analytic.EquivariantHilbertModule.hilbert (selfEquivariantModule Y.alg.action)
local notation "C" => Coproduct.moduleSum J
local notation "IC" => indCycle U c
local notation "CC" => counitPullback U Y
local notation "N" => e.E.hilbert

variable {T : (indCycle U c).E.hilbert.V →L[𝕜] (counitPullback U Y).E.hilbert.V →L[𝕜] e.E.hilbert.V}
  (hT : ProductWith (indCycle U c).toKasparovCycle (counitPullback U Y).toKasparovCycle e.toKasparovCycle T)

local notation "E" => fiberModules U c
local notation "H" => Coproduct.moduleSum E
local notation "I" => Cosets U × (Analytic.HilbertModule.V M₀ × A)

omit [LocallyCompactSpace G] [T2Space G] in
theorem indCycle_rep_single (a : (indObj U X).alg.carrier) (i : Cosets U) (x : (M₀).V) :
    (IC).representation a (HilbertModule.singletonSection i x) =
      HilbertModule.singletonSection i (c.representation (a i) x) := by
  apply ZeroAtInftyContinuousMap.ext
  intro j
  change c.representation (a j) (if j=i then x else 0) = if j=i then c.representation (a i) x else 0
  by_cases h : j=i
  · subst j; rw [ite_eq_left rfl,ite_eq_left rfl]
  · rw [ite_eq_right h,ite_eq_right h,map_zero]

omit [LocallyCompactSpace G] [T2Space G] in
theorem indCycle_grade_single (i : Cosets U) (x : (M₀).V) :
    (IC).grading.val (HilbertModule.singletonSection i x) =
      HilbertModule.singletonSection i (c.grading.val x) := by
  apply ZeroAtInftyContinuousMap.ext
  intro j
  change c.grading.val (if j=i then x else 0) = if j=i then c.grading.val x else 0
  by_cases h : j=i
  · subst j; rw [ite_eq_left rfl,ite_eq_left rfl]
  · rw [ite_eq_right h,ite_eq_right h,map_zero]

omit [LocallyCompactSpace G] [T2Space G] in
theorem indCycle_op_single (i : Cosets U) (x : (M₀).V) :
    (IC).operator.val (HilbertModule.singletonSection i x) =
      HilbertModule.singletonSection i (c.operator.val x) := by
  apply ZeroAtInftyContinuousMap.ext
  intro j
  change c.operator.val (if j=i then x else 0) = if j=i then c.operator.val x else 0
  by_cases h : j=i
  · subst j; rw [ite_eq_left rfl,ite_eq_left rfl]
  · rw [ite_eq_right h,ite_eq_right h,map_zero]

omit [LocallyCompactSpace G] [T2Space G] in
theorem indCycle_act_single (g : G) (i : Cosets U) (x : (M₀).V) :
    (IC).E.act g (HilbertModule.singletonSection i x) =
      HilbertModule.singletonSection (g • i) (c.E.act (orbitCocycle U g (g • i)) x) := by
  apply ZeroAtInftyContinuousMap.ext
  intro j
  change c.E.act (orbitCocycle U g j) (if g⁻¹ • j=i then x else 0) =
    if j=g • i then c.E.act (orbitCocycle U g (g • i)) x else 0
  by_cases h : j=g • i
  · subst j
    rw [inv_smul_smul]
    rw [ite_eq_left rfl,ite_eq_left rfl]
  · have h' : g⁻¹ • j ≠ i := fun hj => h (by rw [← hj,smul_inv_smul])
    rw [ite_eq_right h,ite_eq_right h',map_zero]

include hT in
omit [T2Space G] in
theorem fiberGen_rep (a : (indObj U X).alg.carrier) (i : Cosets U) (x : (M₀).V) (b : A) :
    e.representation a (fiberGen U c e T (i,x,b)) = fiberGen U c e T (i,c.representation (a i) x,b) := by
  change e.representation a (T (HilbertModule.singletonSection i x) (Coproduct.inj J i b)) = _
  rw [hT.2.2.1,indCycle_rep_single U c]
  rfl

include hT in
omit [T2Space G] in
theorem fiberGen_grade (i : Cosets U) (x : (M₀).V) (b : A) :
    e.grading.val (fiberGen U c e T (i,x,b)) = fiberGen U c e T (i,c.grading.val x,b) := by
  change e.grading.val (T (HilbertModule.singletonSection i x) (Coproduct.inj J i b)) = _
  rw [hT.2.2.2.1,indCycle_grade_single U c]
  rfl

include hT in
omit [T2Space G] in
theorem fiberGen_amp (i : Cosets U) (x : (M₀).V) (b : A) :
    (Associativity.ampHom hT.1 hT.2.1 (IC).operator).val (fiberGen U c e T (i,x,b)) =
      fiberGen U c e T (i,c.operator.val x,b) := by
  change (Associativity.ampHom hT.1 hT.2.1 (IC).operator).val
    (T (HilbertModule.singletonSection i x) (Coproduct.inj J i b)) = _
  rw [Associativity.ampHom_apply,indCycle_op_single U c]
  rfl

include hT in
omit [T2Space G] in
theorem fiberGen_act (g : G) (i : Cosets U) (x : (M₀).V) (b : A) :
    e.E.act g (fiberGen U c e T (i,x,b)) =
      fiberGen U c e T (g • i,c.E.act (orbitCocycle U g (g • i)) x,Y.alg.action g b) := by
  change e.E.act g (T (HilbertModule.singletonSection i x) (Coproduct.inj J i b)) = _
  rw [hT.2.2.2.2.1,indCycle_act_single U c]
  rw [show (CC).E.act g (Coproduct.inj J i b) = Coproduct.inj J (g • i) (Y.alg.action g b) from
    act_inj (Cosets U) (selfEquivariantModule Y.alg.action) g i b]
  rfl

omit [T2Space G] in
theorem fiberProjection_surj (i : Cosets U) : Function.Surjective (fiberProjection U c e hT i) := by
  intro x
  refine ⟨fiberInclusion U c e hT i x,?_⟩
  change Coproduct.proj E i (fiberEquiv U c e hT ((fiberEquiv U c e hT).symm (Coproduct.inj E i x))) = x
  rw [LinearIsometryEquiv.apply_symm_apply,Coproduct.proj_inj]

omit [LocallyCompactSpace G] [T2Space G] in
theorem twisted_rep_right (a : X.alg.carrier) (i : Cosets U) (x : (M₀).V) (b : A) :
    (E i).right b (c.representation a x) = c.representation a ((E i).right b x) :=
  ((c.representation_star a).rightLinear x (Y.alg.action (representatives U i)⁻¹ b)).symm

include hT in
omit [T2Space G] in
theorem fiberProjection_rep (a : (indObj U X).alg.carrier) (i : Cosets U) (x : (N).V) :
    fiberProjection U c e hT i (e.representation a x) =
      c.representation (a i) (fiberProjection U c e hT i x) := by
  suffices h : (fiberProjection U c e hT i).comp (e.representation a) =
      (c.representation (a i)).comp (fiberProjection U c e hT i) from DFunLike.congr_fun h x
  apply ContinuousLinearMap.ext_on (fiberGen_dense U c e hT)
  rintro _ ⟨⟨j,x,b⟩,rfl⟩
  change fiberProjection U c e hT i (e.representation a (fiberGen U c e T (j,x,b))) =
    c.representation (a i) (fiberProjection U c e hT i (fiberGen U c e T (j,x,b)))
  rw [fiberGen_rep U c e hT a j x b,fiberProjection_gen U c e hT,fiberProjection_gen U c e hT]
  by_cases h : i=j
  · subst j; rw [ite_eq_left rfl,ite_eq_left rfl]; exact twisted_rep_right U c _ i x b
  · rw [ite_eq_right h,ite_eq_right h,map_zero]

include hT in
omit [T2Space G] in
theorem fiberProjection_grade (i : Cosets U) (x : (N).V) :
    fiberProjection U c e hT i (e.grading.val x) = c.grading.val (fiberProjection U c e hT i x) := by
  suffices h : (fiberProjection U c e hT i).comp e.grading.val =
      c.grading.val.comp (fiberProjection U c e hT i) from DFunLike.congr_fun h x
  apply ContinuousLinearMap.ext_on (fiberGen_dense U c e hT)
  rintro _ ⟨⟨j,x,b⟩,rfl⟩
  change fiberProjection U c e hT i (e.grading.val (fiberGen U c e T (j,x,b))) =
    c.grading.val (fiberProjection U c e hT i (fiberGen U c e T (j,x,b)))
  rw [fiberGen_grade U c e hT j x b,fiberProjection_gen U c e hT,fiberProjection_gen U c e hT]
  by_cases h : i=j
  · subst j; rw [ite_eq_left rfl,ite_eq_left rfl]
    exact ((M₀).isAdjoint_star c.grading).rightLinear x _ |>.symm
  · rw [ite_eq_right h,ite_eq_right h,map_zero]

include hT in
omit [T2Space G] in
theorem fiberProjection_amp (i : Cosets U) (x : (N).V) :
    fiberProjection U c e hT i ((Associativity.ampHom hT.1 hT.2.1 (IC).operator).val x) =
      c.operator.val (fiberProjection U c e hT i x) := by
  suffices h : (fiberProjection U c e hT i).comp (Associativity.ampHom hT.1 hT.2.1 (IC).operator).val =
      c.operator.val.comp (fiberProjection U c e hT i) from DFunLike.congr_fun h x
  apply ContinuousLinearMap.ext_on (fiberGen_dense U c e hT)
  rintro _ ⟨⟨j,x,b⟩,rfl⟩
  change fiberProjection U c e hT i ((Associativity.ampHom hT.1 hT.2.1 (IC).operator).val (fiberGen U c e T (j,x,b))) =
    c.operator.val (fiberProjection U c e hT i (fiberGen U c e T (j,x,b)))
  rw [fiberGen_amp U c e hT j x b,fiberProjection_gen U c e hT,fiberProjection_gen U c e hT]
  by_cases h : i=j
  · subst j; rw [ite_eq_left rfl,ite_eq_left rfl]
    exact ((M₀).isAdjoint_star c.operator).rightLinear x _ |>.symm
  · rw [ite_eq_right h,ite_eq_right h,map_zero]


include hT in
omit [T2Space G] in
theorem fiberProjection_act (g : G) (i : Cosets U) (x : (N).V) :
    fiberProjection U c e hT i (e.E.act g x) =
      c.E.act (orbitCocycle U g i) (fiberProjection U c e hT (g⁻¹ • i) x) := by
  suffices h : (fiberProjection U c e hT i).comp (e.E.act g).toLinearIsometry.toContinuousLinearMap =
      (c.E.act (orbitCocycle U g i)).toLinearIsometry.toContinuousLinearMap.comp
        (fiberProjection U c e hT (g⁻¹ • i)) from DFunLike.congr_fun h x
  apply ContinuousLinearMap.ext_on (fiberGen_dense U c e hT)
  rintro _ ⟨⟨j,x,b⟩,rfl⟩
  change fiberProjection U c e hT i (e.E.act g (fiberGen U c e T (j,x,b))) =
    c.E.act (orbitCocycle U g i) (fiberProjection U c e hT (g⁻¹ • i) (fiberGen U c e T (j,x,b)))
  rw [fiberGen_act U c e hT g j x b, fiberProjection_gen U c e hT, fiberProjection_gen U c e hT]
  by_cases h : i=g • j
  · subst i
    rw [inv_smul_smul,ite_eq_left rfl,ite_eq_left rfl]
    rw [twistedModule_right,twistedModule_right,c.E.act_right]
    congr 1
    apply congrArg (M₀).right
    change Y.alg.action (representatives U (g • j))⁻¹ (Y.alg.action g b) =
      Y.alg.action (orbitCocycle U g (g • j) : G) (Y.alg.action (representatives U j)⁻¹ b)
    rw [← Y.alg.action.mul_apply,← Y.alg.action.mul_apply]
    congr 2
    have hc := orbitCocycle_mul U g (g • j)
    rw [inv_smul_smul] at hc
    calc
      (representatives U (g • j))⁻¹ * g =
          (representatives U (g • j))⁻¹ * (g * representatives U j) * (representatives U j)⁻¹ := by group
      _ = (orbitCocycle U g (g • j) : G) * (representatives U j)⁻¹ := by rw [← hc]; group
  · have h' : g⁻¹ • i ≠ j := fun hj => h (by rw [← hj,smul_inv_smul])
    rw [ite_eq_right h,ite_eq_right h',map_zero]


omit [LocallyCompactSpace G] [T2Space G] in
theorem indCycle_sa (hc : star c.operator = c.operator) : star (IC).operator = (IC).operator := by
  change star ((M₀).inducedConstantAdjointable (X := Cosets U) c.operator) = (M₀).inducedConstantAdjointable (X := Cosets U) c.operator
  rw [HilbertModule.inducedConstantAdjointable_star,hc]

omit [T2Space G] in
theorem counitPullback_compact (a : (indObj U (Y.res U.toSubgroup)).alg.carrier) :
    (CC).representation a ∈ (CC).E.hilbert.compactOperators := by
  change rep (Cosets U) Y ((twistHom U Y).toHom a) ∈ (C).compactOperators
  exact rep_compact (Cosets U) Y ((twistHom U Y).toHom a)

end Bost.KK.Orbit
