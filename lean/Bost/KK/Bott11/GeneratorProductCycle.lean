module

public import Bost.KK.Bott11.GeneratorProductPositive

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Set Filter Complex ContinuousLinearMap
open scoped ZeroAtInfty BoundedContinuousFunction Topology

namespace Bost.KK.Bott11

open Analytic Statement Complexify Existence MeyerNest ScalarIndex Criterion.Universal
open Bost.Asymptotic Bost.KK.Group Bost.KK.Suspension Bost.Amenable.HigsonKasparov.OddSuspension

universe u v

set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

attribute [local instance 1800] GAlgebra.normedSpace GAlgebra.starModule GAlgebra.scalarTower
  GAlgebra.smulCommClass

variable (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

local instance generatorKasparovFact : Fact (IsCStar ℂ (plane2.{u} G).alg.carrier) :=
  ⟨(plane2.{u} G).admissible.2.1⟩

local instance generatorKasparovFact' : Fact (IsCStar ℂ (plane2.{u} G).susp.susp.alg.carrier) :=
  ⟨(plane2.{u} G).susp.susp.admissible.2.1⟩

local instance generatorKasparovAlgebra :
    CStarAlgebra (unitModule.{u} G).module.hilbert.adjointable :=
  HilbertModule.complexAdjointable (unitModule.{u} G).module.hilbert

def backZero : SymbolSpace.{u} G →L[ℂ] TripleSpace.{u} G :=
  constField (Y := openCube 1) (𝕜 := ℂ)
    ((constField (Y := openCube 1) (𝕜 := ℂ)
        ((sumInl (unitModule.{u} G).module.hilbert (unitModule.{u} G).module.hilbert).comp
          (sumFst _ _))).comp
        (sumFst (innerModule.{u} G).module.hilbert (innerModule.{u} G).module.hilbert) +
      (constField (Y := openCube 1) (𝕜 := ℂ)
        ((sumInr (unitModule.{u} G).module.hilbert (unitModule.{u} G).module.hilbert).comp
          (sumSnd _ _))).comp
        (sumSnd (innerModule.{u} G).module.hilbert (innerModule.{u} G).module.hilbert))

def backOne : SymbolSpace.{u} G →L[ℂ] TripleSpace.{u} G :=
  constField (Y := openCube 1) (𝕜 := ℂ)
    ((constField (Y := openCube 1) (𝕜 := ℂ)
        ((sumInl (unitModule.{u} G).module.hilbert (unitModule.{u} G).module.hilbert).comp
          (sumFst _ _))).comp
        (sumSnd (innerModule.{u} G).module.hilbert (innerModule.{u} G).module.hilbert) +
      (constField (Y := openCube 1) (𝕜 := ℂ)
        (-(sumInr (unitModule.{u} G).module.hilbert (unitModule.{u} G).module.hilbert).comp
          (sumSnd _ _))).comp
        (sumFst (innerModule.{u} G).module.hilbert (innerModule.{u} G).module.hilbert))

theorem symbol_split (W : SymbolSpace.{u} G) :
    W = mapZero G (backZero G W) + mapOne G (backOne G W) := by
  refine symbolValue_ext G fun t x i k p => ?_
  have h₀ : tripleValue G (backZero G W) t x 0 p = symbolValue G W t x 0 0 p := by
    change squareValue G (symbolCell G W t x 0 0 + 0) p = _
    rw [add_zero]
    rfl
  have h₁ : tripleValue G (backZero G W) t x 1 p = symbolValue G W t x 1 1 p := by
    change squareValue G (0 + symbolCell G W t x 1 1) p = _
    rw [zero_add]
    rfl
  have h₂ : tripleValue G (backOne G W) t x 0 p = symbolValue G W t x 1 0 p := by
    change squareValue G (symbolCell G W t x 1 0 + -0) p = _
    rw [neg_zero, add_zero]
    rfl
  have h₃ : tripleValue G (backOne G W) t x 1 p = -symbolValue G W t x 0 1 p := by
    change squareValue G (0 + -symbolCell G W t x 0 1) p = _
    rw [zero_add]
    rfl
  rw [symbolValue_add, symbolValue_mapZero, symbolValue_mapOne, h₀, h₁, h₂, h₃]
  fin_cases i <;> fin_cases k <;> simp

theorem productT_dense :
    Dense (Submodule.span ℂ (range fun p : (intervalCycle.{u} G).E.hilbert.V ×
      TripleSpace.{u} G => productT G p.1 p.2) : Set (SymbolSpace.{u} G)) := by
  let M := (unitModule.{u} G).module.hilbert
  let S : Submodule ℂ (SymbolSpace.{u} G) := Submodule.span ℂ
    (range fun p : (intervalCycle.{u} G).E.hilbert.V × TripleSpace.{u} G => productT G p.1 p.2)
  have hcl (L : TripleSpace.{u} G →L[ℂ] SymbolSpace.{u} G)
      (hL : ∀ (b : PlaneB.{u} G) (η : TripleSpace.{u} G), L (tripleRep G b η) ∈ S)
      (η : TripleSpace.{u} G) : L η ∈ S.topologicalClosure := by
    refine closure_minimal (show _ ⊆ L ⁻¹' (S.topologicalClosure : Set (SymbolSpace.{u} G)) from ?_)
      (S.isClosed_topologicalClosure.preimage L.continuous) (tripleRep_essential G η)
    rintro _ ⟨⟨b, η'⟩, rfl⟩
    exact S.le_topologicalClosure (hL b η')
  have h₀ (b : PlaneB.{u} G) (η : TripleSpace.{u} G) : mapZero G (tripleRep G b η) ∈ S := by
    refine Submodule.subset_span ⟨(sumMk M M b 0, η), ?_⟩
    change productT G (sumMk M M b 0) η = _
    have e₁ : coordLeft G (sumMk M M b 0) = b := rfl
    have e₂ : coordRight G (sumMk M M b 0) = 0 := rfl
    rw [productT_apply, e₁, e₂, map_zero, _root_.zero_apply, map_zero, add_zero]
  have h₁ (b : PlaneB.{u} G) (η : TripleSpace.{u} G) : mapOne G (tripleRep G b η) ∈ S := by
    refine Submodule.subset_span ⟨(sumMk M M 0 b, η), ?_⟩
    change productT G (sumMk M M 0 b) η = _
    have e₁ : coordLeft G (sumMk M M 0 b) = 0 := rfl
    have e₂ : coordRight G (sumMk M M 0 b) = b := rfl
    rw [productT_apply, e₁, e₂, map_zero, _root_.zero_apply, map_zero, zero_add]
  change Dense (S : Set (SymbolSpace.{u} G))
  rw [Submodule.dense_iff_topologicalClosure_eq_top, eq_top_iff]
  intro W _
  rw [symbol_split G W]
  exact add_mem (hcl _ h₀ _) (hcl _ h₁ _)

theorem mapZero_right (b : BigB.{u} G) (η : TripleSpace.{u} G) :
    mapZero G ((tripleCycle.{u} G).E.hilbert.right b η) =
      (outerModule.{u} G).module.hilbert.right b (mapZero G η) := by
  refine symbolValue_ext G fun t x i k p => ?_
  have h : symbolValue G ((outerModule.{u} G).module.hilbert.right b (mapZero G η)) t x i k p =
      symbolValue G (mapZero G η) t x i k p * bigValue G b t x p := by
    fin_cases i <;> fin_cases k <;> rfl
  rw [h, symbolValue_mapZero, symbolValue_mapZero, triple_right_value, triple_right_value]
  fin_cases i <;> fin_cases k <;> simp

theorem mapOne_right (b : BigB.{u} G) (η : TripleSpace.{u} G) :
    mapOne G ((tripleCycle.{u} G).E.hilbert.right b η) =
      (outerModule.{u} G).module.hilbert.right b (mapOne G η) := by
  refine symbolValue_ext G fun t x i k p => ?_
  have h : symbolValue G ((outerModule.{u} G).module.hilbert.right b (mapOne G η)) t x i k p =
      symbolValue G (mapOne G η) t x i k p * bigValue G b t x p := by
    fin_cases i <;> fin_cases k <;> rfl
  rw [h, symbolValue_mapOne, symbolValue_mapOne, triple_right_value, triple_right_value]
  fin_cases i <;> fin_cases k <;> simp

theorem productT_connection (e : (intervalCycle.{u} G).E.hilbert.V) :
    (productT G e).comp (tripleCycle.{u} G).operator.val -
        (symbolFullOp.{u} G productFirst productSecond).val.comp
          (productT G ((intervalCycle.{u} G).grading.val e)) ∈
      (tripleCycle.{u} G).E.hilbert.mixedCompactOperators (outerModule.{u} G).module.hilbert := by
  let g₀ : BigB.{u} G := rootLift G (symbolMul G intervalSymbol.conjugate (coordRight G e))
  let g₁ : BigB.{u} G := -rootLift G (symbolMul G intervalSymbol (coordLeft G e))
  have h : (productT G e).comp (tripleCycle.{u} G).operator.val -
      (symbolFullOp.{u} G productFirst productSecond).val.comp
        (productT G ((intervalCycle.{u} G).grading.val e)) =
      (mapZero G).comp ((tripleCycle.{u} G).E.hilbert.right g₀) +
        (mapOne G).comp ((tripleCycle.{u} G).E.hilbert.right g₁) := by
    refine ContinuousLinearMap.ext fun η => symbolValue_ext G fun t x i k p => ?_
    change symbolValue G (productT G e ((tripleCycle.{u} G).operator.val η) -
        (symbolFullOp G productFirst productSecond).val
          (productT G ((intervalCycle.{u} G).grading.val e) η)) t x i k p =
      symbolValue G (mapZero G ((tripleCycle.{u} G).E.hilbert.right g₀ η) +
        mapOne G ((tripleCycle.{u} G).E.hilbert.right g₁ η)) t x i k p
    have γ₀ : coordLeft G ((intervalCycle.{u} G).grading.val e) = coordLeft G e := rfl
    have γ₁ : coordRight G ((intervalCycle.{u} G).grading.val e) = -coordRight G e := rfl
    have hn (f : PlaneB.{u} G) (w : Square) : squareValue G (-f) w = -squareValue G f w := rfl
    have hg₀ : bigValue G g₀ t x p =
        star (intervalSymbol.toFun (t, x)) * squareValue G (coordRight G e) (t, x) *
          (Real.sqrt (pointWeight p) : ℂ) := rfl
    have hg₁ : bigValue G g₁ t x p =
        -(intervalSymbol.toFun (t, x) * squareValue G (coordLeft G e) (t, x) *
          (Real.sqrt (pointWeight p) : ℂ)) := rfl
    have hb : productSecond t x p = pointPhaseSymbol p := rfl
    rw [symbolValue_sub, symbolValue_add, symbolValue_productT, symbolValue_full,
      symbolValue_mapZero, symbolValue_mapOne]
    simp only [symbolValue_productT, triple_right_value, hg₀, hg₁, γ₀, γ₁, hn, hb,
      productFirst_interval, tripleValue_operator_zero, tripleValue_operator_one]
    fin_cases i <;> fin_cases k <;>
      simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.empty_val', Complex.star_def, map_neg,
        map_mul, Complex.conj_conj, Complex.conj_ofReal] <;> ring
  rw [h]
  exact add_mem (comp_right_mem G (mapZero G) (mapZero_right G) g₀)
    (comp_right_mem G (mapOne G) (mapOne_right G) g₁)

theorem productT_lift (e : (intervalCycle.{u} G).E.hilbert.V) (η : TripleSpace.{u} G) :
    (symbolOperator G liftMatrix).val (productT G e η) =
      productT G ((intervalCycle.{u} G).operator.val e) η := by
  refine symbolValue_ext G fun t x i k p => ?_
  have hu : intervalFirst t x p = -star (intervalSymbol.toFun (t, x)) := by
    rw [intervalFirst_apply]
    change _ = -star ((cubeCosine t.val : ℂ) * (2 * (rhoWeight x : ℂ) - 1) -
      (cubeSine t.val : ℂ) * I)
    simp only [Complex.star_def, map_sub, map_mul, conj_ofReal, conj_I, map_one, map_ofNat]
    ring
  rw [symbolValue_liftMatrix]
  simp only [symbolValue_productT, intervalCycle_operator_left, intervalCycle_operator_right, hu]
  fin_cases i <;> fin_cases k <;>
    simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.empty_val', star_neg, star_star] <;> ring

theorem productT_inner (e e' : (intervalCycle.{u} G).E.hilbert.V) (η η' : TripleSpace.{u} G) :
    (outerModule.{u} G).module.hilbert.inner (productT G e η) (productT G e' η') =
      (tripleCycle.{u} G).E.hilbert.inner η
        (tripleRep G ((intervalCycle.{u} G).E.hilbert.inner e e') η') := by
  refine bigValue_ext G fun t x p => ?_
  have hx : squareValue G (show PlaneB.{u} G from (intervalCycle.{u} G).E.hilbert.inner e e')
      (t, x) = star (squareValue G (coordLeft G e) (t, x)) * squareValue G (coordLeft G e') (t, x) +
        star (squareValue G (coordRight G e) (t, x)) *
          squareValue G (coordRight G e') (t, x) := rfl
  rw [symbol_inner_value, triple_inner_value]
  simp only [Fin.sum_univ_two, symbolValue_productT, tripleValue_rep, hx]
  simp only [Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Matrix.empty_val', star_neg, star_mul']
  ring

theorem isKasparovProduct_interval :
    KasparovCycle.IsKasparovProduct (intervalCycle.{u} G).toKasparovCycle
      (tripleCycle.{u} G).toKasparovCycle
      (symbolCycle.{u} G productFirst productSecond pair_unimodular).toKasparovCycle := by
  refine ⟨EvenCycle.pairOperator_star _, ?_, symbolFullOp_star G _ _, productT G,
    productT_inner G, productT_dense G, ?_, ?_, ?_, productT_connection G,
    symbolOperator G liftMatrix, productT_lift G, ?_⟩
  · have h : star (fredholmCycle.{u} G squareDouble).operator =
        (fredholmCycle.{u} G squareDouble).operator := EvenCycle.pairOperator_star _
    exact (map_star _ _).symm.trans (congrArg _ ((map_star _ _).symm.trans (congrArg _ h)))
  · intro a e η
    have hx : (intervalCycle.{u} G).representation a e = (Obj.unitDown (G := G) a : ℂ) • e :=
      SumSpace.ext rfl rfl
    change (Obj.unitDown (G := G) a : ℂ) • productT G e η =
      productT G ((intervalCycle.{u} G).representation a e) η
    rw [hx, map_smul, _root_.smul_apply]
  · intro e η
    refine symbolValue_ext G fun t x i k p => ?_
    have γ₀ : coordLeft G ((intervalCycle.{u} G).grading.val e) = coordLeft G e := rfl
    have γ₁ : coordRight G ((intervalCycle.{u} G).grading.val e) = -coordRight G e := rfl
    have hn (f : PlaneB.{u} G) (w : Square) : squareValue G (-f) w = -squareValue G f w := rfl
    have η₀ : tripleValue G ((tripleCycle.{u} G).grading.val η) t x 0 p =
        tripleValue G η t x 0 p := rfl
    have η₁ : tripleValue G ((tripleCycle.{u} G).grading.val η) t x 1 p =
        -tripleValue G η t x 1 p := rfl
    change symbolValue G ((symbolGradeOp G).val (productT G e η)) t x i k p =
      symbolValue G (productT G ((intervalCycle.{u} G).grading.val e)
        ((tripleCycle.{u} G).grading.val η)) t x i k p
    rw [symbolValue_grade]
    simp only [symbolValue_productT, γ₀, γ₁, hn, η₀, η₁]
    fin_cases i <;> fin_cases k <;>
      simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.empty_val'] <;> ring
  · intro g e η
    have hz (W : SymbolSpace.{u} G) :
        (outerModule.{u} G).module.act g W = W := by
      refine symbolValue_ext G fun t x i k p => ?_
      have h (b : PlaneB.{u} G) : squareValue G ((plane2.{u} G).alg.action g b) p =
          squareValue G b p := congrArg (fun c => squareValue G c p) (plane2_action G g b)
      fin_cases i <;> fin_cases k <;> exact h _
    have hx : (intervalCycle.{u} G).E.act g e = e :=
      SumSpace.ext (plane2_action G g _) (plane2_action G g _)
    have hy : (tripleCycle.{u} G).E.act g η = η := by
      refine ZeroAtInftyContinuousMap.ext fun t => ZeroAtInftyContinuousMap.ext fun x => ?_
      exact SumSpace.ext (plane2_action G g _) (plane2_action G g _)
    change (outerModule.{u} G).module.act g (productT G e η) = _
    rw [hz, hx, hy]
    rfl
  · intro a
    refine ⟨0, (outerModule.{u} G).module.hilbert.compactOperators.zero_mem, ?_⟩
    rw [add_zero]
    exact lift_positive G a

variable [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

theorem interval_comp_triple :
    cls (intervalCycle.{u} G) ≫ cls (tripleCycle.{u} G) =
      cls (symbolCycle.{u} G productFirst productSecond pair_unimodular) :=
  comp_eq_of_isKasparovProduct _ _ _ (isKasparovProduct_interval G)

theorem rho_comp_susp_susp :
    cls (rhoCycle.{u} G).suspensionCycle ≫
        suspClasses (suspClasses (cls (fredholmCycle.{u} G squareDouble))) =
      cls (symbolCycle.{u} G productFirst productSecond pair_unimodular) := by
  rw [suspension_class]
  exact interval_comp_triple G

theorem isIso_symbolPair :
    IsIso (cls (symbolCycle.{u} G productFirst productSecond pair_unimodular)) := by
  rw [← rho_comp_susp_susp]
  have h₁ : IsIso (cls (rhoCycle.{u} G).suspensionCycle) := isIso_rhoCycle G
  have h₂ : IsIso (suspClasses (suspClasses (cls (fredholmCycle.{u} G squareDouble)))) :=
    isIso_susp_susp_symbolBott G squareDouble
  infer_instance

end Bost.KK.Bott11
