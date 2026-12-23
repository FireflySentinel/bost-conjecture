module

public import Bost.KK.Bott11.GeneratorIntervalIso

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Set Filter Complex ContinuousLinearMap
open scoped ZeroAtInfty Topology

namespace Bost.KK.Bott11

open Analytic Statement Complexify Existence MeyerNest ScalarIndex Criterion.Universal
open Bost.Asymptotic Bost.KK.Group Bost.KK.Suspension Bost.Amenable.HigsonKasparov.OddSuspension

universe u v

set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

attribute [local instance 1800] GAlgebra.normedSpace GAlgebra.starModule GAlgebra.scalarTower
  GAlgebra.smulCommClass

variable (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

abbrev SuspE : Type u := (rhoCycle.{u} G).suspensionCycle.E.hilbert.V

def suspSection (e : SuspE.{u} G) : C₀(openCube 1,
    (sumModule (lineModule.{u} G).module.hilbert (lineModule.{u} G).module.hilbert).V) := e

def compValue (L : (sumModule (lineModule.{u} G).module.hilbert
      (lineModule.{u} G).module.hilbert).V →L[ℂ] LineB.{u} G) (e : SuspE.{u} G) : PlaneB.{u} G :=
  show C₀(openCube 1, LineB.{u} G) from
    { toFun := fun t => L (suspSection G e t)
      continuous_toFun := L.continuous.comp (suspSection G e).continuous
      zero_at_infty' := by
        have h := (L.continuous.tendsto 0).comp
          (show Tendsto (suspSection G e) (cocompact (openCube 1)) (𝓝 0) from
            (suspSection G e).zero_at_infty')
        rwa [map_zero] at h }

def compCLM (L : (sumModule (lineModule.{u} G).module.hilbert
      (lineModule.{u} G).module.hilbert).V →L[ℂ] LineB.{u} G) :
    SuspE.{u} G →L[ℂ] PlaneB.{u} G :=
  LinearMap.mkContinuous
    { toFun := compValue G L
      map_add' := fun a b => ZeroAtInftyContinuousMap.ext fun t =>
        map_add L (suspSection G a t) (suspSection G b t)
      map_smul' := fun r a => ZeroAtInftyContinuousMap.ext fun t =>
        map_smul L r (suspSection G a t) } ‖L‖
    (fun e => (BoundedContinuousFunction.norm_le (mul_nonneg (norm_nonneg L)
      (norm_nonneg (suspSection G e)))).mpr fun t => (L.le_opNorm (suspSection G e t)).trans
        (mul_le_mul_of_nonneg_left ((suspSection G e).toBCF.norm_coe_le_norm t) (norm_nonneg L)))

def coordFst : SuspE.{u} G →L[ℂ] PlaneB.{u} G :=
  compCLM G (sumFst (lineModule G).module.hilbert (lineModule G).module.hilbert)

def coordSnd : SuspE.{u} G →L[ℂ] PlaneB.{u} G :=
  compCLM G (sumSnd (lineModule G).module.hilbert (lineModule G).module.hilbert)

def intervalCycle : (cplxUnit.{u} G).Cycle (plane2.{u} G) :=
  (scalarCycle (unitModule G) (symbolOp G intervalSymbol)
    (symbolFredholm G _ intervalSymbol_unimodular)).pairCycle

def suspT : SuspE.{u} G →L[ℂ]
    ((plane2.{u} G).alg.carrier →L[ℂ] (intervalCycle.{u} G).E.hilbert.V) :=
  ((compL ℂ (PlaneB.{u} G) (unitModule.{u} G).module.hilbert.V
      (sumModule (unitModule.{u} G).module.hilbert (unitModule.{u} G).module.hilbert).V
      (sumInl _ _)).comp ((ContinuousLinearMap.mul ℂ (PlaneB.{u} G)).comp (coordFst G)) :) +
    ((compL ℂ (PlaneB.{u} G) (unitModule.{u} G).module.hilbert.V
      (sumModule (unitModule.{u} G).module.hilbert (unitModule.{u} G).module.hilbert).V
      (sumInr _ _)).comp ((ContinuousLinearMap.mul ℂ (PlaneB.{u} G)).comp (coordSnd G)) :)

theorem suspT_apply (e : SuspE.{u} G) (c : (plane2.{u} G).alg.carrier) :
    suspT G e c = sumMk (unitModule.{u} G).module.hilbert (unitModule.{u} G).module.hilbert
      (coordFst G e * c) (coordSnd G e * c) := by
  refine SumSpace.ext ?_ ?_
  · change coordFst G e * c + 0 = _
    rw [add_zero]
    rfl
  · change 0 + coordSnd G e * c = _
    rw [zero_add]
    rfl

theorem rho_symmetry :
    (rhoCycle.{u} G).toSymmetric.operator = rhoOp G + rhoOp G - 1 := by
  change rhoOp G + star (rhoOp G) - 1 = _
  rw [rhoOp_star]

theorem lineValue_symmetry (b : LineB.{u} G) (x : openCube 1) :
    lineValue G ((rhoCycle.{u} G).toSymmetric.operator.val b) x =
      (2 * rhoScalar x - 1) * lineValue G b x := by
  rw [rho_symmetry]
  change lineValue G (rhoElement G b + rhoElement G b - b) x = _
  rw [lineValue_sub, lineValue_add, lineValue_rhoElement]
  ring

theorem suspension_operator (e : SuspE.{u} G) :
    coordFst G ((rhoCycle.{u} G).suspensionCycle.operator.val e) =
        symbolMul G intervalSymbol.conjugate (coordSnd G e) ∧
      coordSnd G ((rhoCycle.{u} G).suspensionCycle.operator.val e) =
        symbolMul G intervalSymbol (coordFst G e) := by
  have hc (p : Square) : star (intervalSymbol.toFun p) =
      (cubeCosine p.1.val : ℂ) * (2 * rhoScalar p.2 - 1) + (cubeSine p.1.val : ℂ) * I := by
    change star ((cubeCosine p.1.val : ℂ) * (2 * rhoScalar p.2 - 1) -
      (cubeSine p.1.val : ℂ) * I) = _
    simp only [rhoScalar, Complex.star_def, map_sub, map_mul, conj_ofReal, conj_I, map_one,
      map_ofNat]
    ring
  constructor
  · refine squareValue_ext G fun p => ?_
    have h : squareValue G
          (coordFst G ((rhoCycle.{u} G).suspensionCycle.operator.val e)) p =
        cosineWeight p.1 * lineValue G ((rhoCycle.{u} G).toSymmetric.operator.val
            (suspSection G e p.1).2) p.2 +
          sineWeight p.1 * (I * lineValue G (show LineB.{u} G from (suspSection G e p.1).2) p.2) := rfl
    have h' : squareValue G (symbolMul G intervalSymbol.conjugate (coordSnd G e)) p =
        star (intervalSymbol.toFun p) *
          lineValue G (show LineB.{u} G from (suspSection G e p.1).2) p.2 := rfl
    rw [h, h', lineValue_symmetry, hc, cosineWeight_apply, sineWeight_apply]
    ring
  · refine squareValue_ext G fun p => ?_
    have h : squareValue G
          (coordSnd G ((rhoCycle.{u} G).suspensionCycle.operator.val e)) p =
        cosineWeight p.1 * lineValue G ((rhoCycle.{u} G).toSymmetric.operator.val
            (suspSection G e p.1).1) p.2 +
          sineWeight p.1 * (I * -lineValue G (show LineB.{u} G from (suspSection G e p.1).1) p.2) := rfl
    have h' : squareValue G (symbolMul G intervalSymbol (coordFst G e)) p =
        intervalSymbol.toFun p * lineValue G (show LineB.{u} G from (suspSection G e p.1).1) p.2 := rfl
    have hi : intervalSymbol.toFun p =
        (cubeCosine p.1.val : ℂ) * (2 * rhoScalar p.2 - 1) - (cubeSine p.1.val : ℂ) * I := rfl
    rw [h, h', lineValue_symmetry, hi, cosineWeight_apply, sineWeight_apply]
    ring

def suspensionWitness :
    KasparovCycle.PushWitness (rhoCycle.{u} G).suspensionCycle.toKasparovCycle
      (EquivHom.id (plane2.{u} G)).toHom (intervalCycle G).toKasparovCycle where
  T := suspT G
  inner e e' c c' := by
    change (unitModule.{u} G).module.hilbert.inner _ _ +
        (unitModule.{u} G).module.hilbert.inner _ _ = _
    rw [suspT_apply, suspT_apply]
    change star (coordFst G e * c) * (coordFst G e' * c') +
        star (coordSnd G e * c) * (coordSnd G e' * c') =
      star c * ((show PlaneB.{u} G from
        (rhoCycle.{u} G).suspensionCycle.E.hilbert.inner e e') * c')
    have h : (show PlaneB.{u} G from (rhoCycle.{u} G).suspensionCycle.E.hilbert.inner e e') =
        star (coordFst G e) * coordFst G e' + star (coordSnd G e) * coordSnd G e' :=
      ZeroAtInftyContinuousMap.ext fun _ => rfl
    rw [h]
    simp only [star_mul, add_mul, mul_add, mul_assoc]
  right e c c' := by
    have hr (x : PlaneB.{u} G) :
        (unitModule.{u} G).module.hilbert.right c' x = x * (show PlaneB.{u} G from c') := by
      change (ContinuousLinearMap.mul ℂ (PlaneB.{u} G) x) c' = _
      exact ContinuousLinearMap.mul_apply' _ _ _ _
    rw [suspT_apply, suspT_apply]
    refine SumSpace.ext ?_ ?_
    · change _ = (unitModule.{u} G).module.hilbert.right c' (coordFst G e * c)
      rw [hr]
      exact (mul_assoc (coordFst G e) c (show PlaneB.{u} G from c')).symm
    · change _ = (unitModule.{u} G).module.hilbert.right c' (coordSnd G e * c)
      rw [hr]
      exact (mul_assoc (coordSnd G e) c (show PlaneB.{u} G from c')).symm
  dense := by
    have : Fact (IsCStar ℂ (plane2.{u} G).alg.carrier) := plane2Fact G
    let M := (unitModule.{u} G).module.hilbert
    let S : Submodule ℂ (sumModule M M).V := Submodule.span ℂ
      (Set.range fun p : SuspE.{u} G × PlaneB.{u} G => suspT G p.1 p.2)
    have hmem (b₀ b₁ c : PlaneB.{u} G) : sumMk M M (b₀ * c) (b₁ * c) ∈ S := by
      let N := (lineModule.{u} G).module.hilbert
      let f₀ : C₀(openCube 1, LineB.{u} G) := b₀
      let f₁ : C₀(openCube 1, LineB.{u} G) := b₁
      let e : C₀(openCube 1, (sumModule N N).V) :=
        { toFun := fun t => sumInl N N (f₀ t) + sumInr N N (f₁ t)
          continuous_toFun := ((sumInl N N).continuous.comp f₀.continuous).add
            ((sumInr N N).continuous.comp f₁.continuous)
          zero_at_infty' := by
            have h₀ := ((sumInl N N).continuous.tendsto 0).comp
              (show Tendsto f₀ (cocompact (openCube 1)) (𝓝 0) from f₀.zero_at_infty')
            have h₁ := ((sumInr N N).continuous.tendsto 0).comp
              (show Tendsto f₁ (cocompact (openCube 1)) (𝓝 0) from f₁.zero_at_infty')
            have h := h₀.add h₁
            rw [map_zero, map_zero, add_zero] at h
            exact h }
      have he₀ : coordFst G (show SuspE.{u} G from e) = b₀ := ZeroAtInftyContinuousMap.ext fun t => by
        change f₀ t + 0 = f₀ t
        exact add_zero _
      have he₁ : coordSnd G (show SuspE.{u} G from e) = b₁ := ZeroAtInftyContinuousMap.ext fun t => by
        change 0 + f₁ t = f₁ t
        exact zero_add _
      refine Submodule.subset_span ⟨(show SuspE.{u} G from e, c), ?_⟩
      change suspT G (show SuspE.{u} G from e) c = _
      rw [suspT_apply, he₀, he₁]
    have hcl (L : PlaneB.{u} G →L[ℂ] (sumModule M M).V)
        (hL : ∀ b c : PlaneB.{u} G, L (b * c) ∈ S) (b : PlaneB.{u} G) :
        L b ∈ S.topologicalClosure := by
      have hb : b ∈ closure (Submodule.span ℂ
          (Set.range fun p : PlaneB.{u} G × PlaneB.{u} G => p.1 * star p.2) :
            Set (PlaneB.{u} G)) :=
        RealCStar.mem_closure_span_mul_star_rclike (plane2.{u} G).admissible.2.1 b
      have hle : Submodule.span ℂ (Set.range fun p : PlaneB.{u} G × PlaneB.{u} G =>
          p.1 * star p.2) ≤ S.comap L.toLinearMap := by
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨⟨x, y⟩, rfl⟩
        exact hL x (star y)
      exact closure_minimal (show _ ⊆ L ⁻¹' (S.topologicalClosure : Set (sumModule M M).V) from
        fun x hx => S.le_topologicalClosure (hle hx))
        (S.isClosed_topologicalClosure.preimage L.continuous) hb
    have h₀ (b : PlaneB.{u} G) : sumMk M M b 0 ∈ S.topologicalClosure := by
      refine hcl (sumInl M M) (fun x y => ?_) b
      have h := hmem x 0 y
      rw [zero_mul] at h
      exact h
    have h₁ (b : PlaneB.{u} G) : sumMk M M 0 b ∈ S.topologicalClosure := by
      refine hcl (sumInr M M) (fun x y => ?_) b
      have h := hmem 0 x y
      rw [zero_mul] at h
      exact h
    change Dense (S : Set (sumModule M M).V)
    rw [Submodule.dense_iff_topologicalClosure_eq_top, eq_top_iff]
    intro z _
    have hz : z = sumMk M M z.1 0 + sumMk M M 0 z.2 :=
      SumSpace.ext (add_zero _).symm (zero_add _).symm
    rw [hz]
    exact add_mem (h₀ _) (h₁ _)
  rep a e c := by
    have h₀ : coordFst G ((rhoCycle.{u} G).suspensionCycle.representation a e) =
        (downValue G a : ℂ) • coordFst G e := ZeroAtInftyContinuousMap.ext fun _ => rfl
    have h₁ : coordSnd G ((rhoCycle.{u} G).suspensionCycle.representation a e) =
        (downValue G a : ℂ) • coordSnd G e := ZeroAtInftyContinuousMap.ext fun _ => rfl
    change _ = suspT G ((rhoCycle.{u} G).suspensionCycle.representation a e) c
    rw [suspT_apply, suspT_apply, h₀, h₁, smul_mul_assoc, smul_mul_assoc]
    refine SumSpace.ext ?_ ?_
    · rfl
    · rfl
  grading e c := by
    have h₀ : coordFst G ((rhoCycle.{u} G).suspensionCycle.grading.val e) = coordFst G e :=
      ZeroAtInftyContinuousMap.ext fun _ => rfl
    have h₁ : coordSnd G ((rhoCycle.{u} G).suspensionCycle.grading.val e) = -coordSnd G e :=
      ZeroAtInftyContinuousMap.ext fun _ => rfl
    change _ = suspT G ((rhoCycle.{u} G).suspensionCycle.grading.val e) c
    rw [suspT_apply, suspT_apply, h₀, h₁]
    have h (x y : PlaneB.{u} G) : (intervalCycle.{u} G).grading.val
        (sumMk (unitModule.{u} G).module.hilbert (unitModule.{u} G).module.hilbert x y) =
          sumMk (unitModule.{u} G).module.hilbert (unitModule.{u} G).module.hilbert x (-y) := by
      refine SumSpace.ext ?_ ?_
      · rfl
      · rfl
    refine (h _ _).trans ?_
    rw [neg_mul]
  act g e c := by
    have h₀ : coordFst G ((rhoCycle.{u} G).suspensionCycle.E.act g e) = coordFst G e :=
      ZeroAtInftyContinuousMap.ext fun _ => line1_action G g _
    have h₁ : coordSnd G ((rhoCycle.{u} G).suspensionCycle.E.act g e) = coordSnd G e :=
      ZeroAtInftyContinuousMap.ext fun _ => line1_action G g _
    change _ = suspT G ((rhoCycle.{u} G).suspensionCycle.E.act g e)
      ((plane2.{u} G).alg.action g c)
    rw [suspT_apply, suspT_apply, h₀, h₁, plane2_action]
    refine SumSpace.ext ?_ ?_
    · exact plane2_action G g _
    · exact plane2_action G g _
  operator e c := by
    change _ = suspT G ((rhoCycle.{u} G).suspensionCycle.operator.val e) c
    rw [suspT_apply, suspT_apply, (suspension_operator G e).1, (suspension_operator G e).2]
    change (scalarCycle (unitModule G) (symbolOp G intervalSymbol)
      (symbolFredholm G _ intervalSymbol_unimodular)).pairOperator.val _ = _
    rw [EvenCycle.pairOperator_apply]
    refine SumSpace.ext ?_ ?_
    · change (star (symbolOp G intervalSymbol)).val (coordSnd G e * c) = _
      rw [symbolOp_star]
      refine squareValue_ext G fun p => ?_
      change star (intervalSymbol.toFun p) *
          (squareValue G (coordSnd G e) p * squareValue G c p) =
        star (intervalSymbol.toFun p) * squareValue G (coordSnd G e) p * squareValue G c p
      rw [mul_assoc]
    · change symbolMul G intervalSymbol (coordFst G e * c) =
        symbolMul G intervalSymbol (coordFst G e) * c
      refine squareValue_ext G fun p => ?_
      change intervalSymbol.toFun p *
          (squareValue G (coordFst G e) p * squareValue G c p) =
        intervalSymbol.toFun p * squareValue G (coordFst G e) p * squareValue G c p
      rw [mul_assoc]

variable [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

theorem suspension_class :
    cls (rhoCycle.{u} G).suspensionCycle = cls (intervalCycle G) := by
  have : Fact (IsCStar ℂ (plane2.{u} G).alg.carrier) := plane2Fact G
  have : SeparableSpace (PlaneB.{u} G) := (plane2.{u} G).admissible.2.2
  have h := Factorization.pushWitnessProduct (rhoCycle.{u} G).suspensionCycle.toKasparovCycle
    (EquivHom.id (plane2.{u} G)).toHom (EquivHom.id (plane2.{u} G)).norm_le
    (EquivHom.id (plane2.{u} G)).equivariant
    (RealCStar.mem_closure_span_mul_star_rclike (plane2.{u} G).admissible.2.1)
    (intervalCycle G).toKasparovCycle
    (suspendedOperator_selfAdjoint (rhoCycle.{u} G).toSymmetric)
    (EvenCycle.pairOperator_star _) (suspensionWitness G)
  have e := comp_eq_of_isKasparovProduct (rhoCycle.{u} G).suspensionCycle
    (selfHomCycle (EquivHom.id (plane2.{u} G))) (intervalCycle G) h
  rwa [← ofHom_eq_cls_selfHomCycle, ofHom_id, Category.comp_id] at e

theorem isIso_rhoCycle :
    IsIso (oddClass (Quotient.mk (oddHomotopySetoid (cplxUnit.{u} G) (line1 G))
      (rhoCycle G))) := by
  change IsIso (cls (rhoCycle.{u} G).suspensionCycle)
  rw [suspension_class]
  change IsIso (evenClass (symbolClass.{u} G intervalSymbol intervalSymbol_unimodular))
  rw [symbolClass_interval]
  exact isIso_bottProjection G

end Bost.KK.Bott11
