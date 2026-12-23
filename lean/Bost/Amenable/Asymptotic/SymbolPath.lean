module

public import Bost.Amenable.Asymptotic.SymbolCycle

@[expose] public section

noncomputable section
open Set Filter Topology TopologicalSpace ContinuousLinearMap
open scoped ZeroAtInfty BoundedContinuousFunction unitInterval

namespace Bost.Asymptotic

open Analytic Statement KK KK.Group KK.Bott11

universe u v

variable (G : Type v) [Group G] [TopologicalSpace G]

local instance symbolPath1 : Fact (IsCStar ℂ (plane2.{u} G).susp.susp.alg.carrier) :=
  ⟨(plane2.{u} G).susp.susp.admissible.2.1⟩

theorem continuous_symbolNeg {X : Type*} [TopologicalSpace X] (a : X → SymbolRing)
    (ha : Continuous a) : Continuous fun x => -(a x) := by
  have h : LipschitzWith 1 fun f : SymbolRing => -f :=
    LipschitzWith.of_dist_le_mul fun f g => by
      rw [NNReal.coe_one, one_mul]
      refine (BoundedContinuousFunction.dist_le dist_nonneg).mpr fun y => ?_
      exact (dist_neg_neg (f y) (g y)).le.trans (BoundedContinuousFunction.dist_coe_le_dist y)
  exact h.continuous.comp ha

theorem continuous_symbolStar {X : Type*} [TopologicalSpace X] (a : X → SymbolRing)
    (ha : Continuous a) : Continuous fun x => star (a x) := by
  have h : LipschitzWith 1 fun f : SymbolRing => star f :=
    LipschitzWith.of_dist_le_mul fun f g => by
      rw [NNReal.coe_one, one_mul]
      refine (BoundedContinuousFunction.dist_le dist_nonneg).mpr fun y => ?_
      exact (dist_star_star (f y) (g y)).le.trans (BoundedContinuousFunction.dist_coe_le_dist y)
  exact h.continuous.comp ha

theorem middleFamily_sub (P Q : Matrix (Fin 2) (Fin 2) SymbolRing) :
    middleFamily.{u} G (P - Q) = middleFamily G P - middleFamily G Q := by
  have h := middleFamily_add.{u} G (P - Q) Q
  have e : middleFamily.{u} G (P - Q + Q) = middleFamily G P :=
    congrArg (middleFamily G) (sub_add_cancel P Q)
  exact eq_sub_of_add_eq (h.symm.trans e)

theorem continuous_middleFamily {X : Type*} [TopologicalSpace X]
    (P : X → Matrix (Fin 2) (Fin 2) SymbolRing) (h : ∀ i j, Continuous fun x => P x i j) :
    Continuous fun x => middleFamily.{u} G (P x) := by
  refine continuous_iff_continuousAt.mpr fun x₀ => tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  have hn (i j : Fin 2) : Tendsto (fun x => ‖(P x - P x₀) i j‖) (𝓝 x₀) (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    have h1 := Metric.tendsto_nhds.mp ((h i j).tendsto x₀) (ε / 2) (half_pos hε)
    refine h1.mono fun x hx => ?_
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
    refine lt_of_le_of_lt ?_ (half_lt_self hε)
    refine (BoundedContinuousFunction.norm_le (half_pos hε).le).mpr fun y => ?_
    change ‖P x i j y - P x₀ i j y‖ ≤ ε / 2
    rw [← dist_eq_norm]
    exact (BoundedContinuousFunction.dist_coe_le_dist y).trans hx.le
  have hs : Tendsto (fun x => middleSize (P x - P x₀)) (𝓝 x₀) (𝓝 0) := by
    have h := tendsto_finsetSum (Finset.univ : Finset (Fin 2)) fun i _ =>
      tendsto_finsetSum (Finset.univ : Finset (Fin 2)) fun j _ => hn i j
    simp only [Finset.sum_const_zero] at h
    exact h
  refine squeeze_zero (g := fun x => innerBound.{u} G (middleSize (P x - P x₀)))
    (fun _ => norm_nonneg _) (fun x => ?_) ?_
  · rw [← middleFamily_sub]
    refine (BoundedContinuousFunction.norm_le ?_).mpr fun y =>
      norm_innerOp_le G _ (norm_symbolSlice_le _ y)
    have h0 : 0 ≤ middleSize (P x - P x₀) :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
    unfold innerBound
    positivity
  · have h := (hs.const_mul ‖planeL.{u} G‖).const_mul
      (‖cornerOne (unitModule.{u} G)‖ + ‖cornerTwo (unitModule.{u} G)‖ +
        ‖cornerThree (unitModule.{u} G)‖ + ‖cornerFour (unitModule.{u} G)‖)
    rw [mul_zero, mul_zero] at h
    exact h

theorem continuous_symbolOperator {X : Type*} [TopologicalSpace X]
    (M : X → Matrix (Fin 2) (Fin 2) (Matrix (Fin 2) (Fin 2) SymbolRing))
    (h : ∀ i j k l, Continuous fun x => M x i j k l) :
    Continuous fun x => symbolOperator.{u} G (M x) := by
  have hm (i j : Fin 2) : Continuous fun x => middleFamily.{u} G (M x i j) :=
    continuous_middleFamily G _ (h i j)
  exact (continuous_fieldHom (innerModule.{u} G).double).comp
    (continuous_matrixFamily (innerModule.{u} G) (hm 0 0) (hm 0 1) (hm 1 0) (hm 1 1))

theorem continuous_symbolFullOp {X : Type*} [TopologicalSpace X] (a b : X → SymbolRing)
    (ha : Continuous a) (hb : Continuous b) :
    Continuous fun x => symbolFullOp.{u} G (a x) (b x) := by
  have has : Continuous fun x => star (a x) := continuous_symbolStar a ha
  have hbs : Continuous fun x => star (b x) := continuous_symbolStar b hb
  refine continuous_symbolOperator G (fun x => quaternionFull (a x) (b x)) fun i j k l => ?_
  have e0 (x : X) : quaternionFull (a x) (b x) 0 0 = 0 := rfl
  have e1 (x : X) : quaternionFull (a x) (b x) 1 1 = 0 := rfl
  have e2 (x : X) : quaternionFull (a x) (b x) 1 0 = quaternionBlock (a x) (b x) := rfl
  have e3 (x : X) : quaternionFull (a x) (b x) 0 1 =
      !![-(a x), b x; star (b x), star (a x)] := star_quaternionBlock (R := SymbolRing) (a x) (b x)
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, e0, e1, e2, e3]
  · exact continuous_const
  · fin_cases k <;> fin_cases l
    · exact continuous_symbolNeg a ha
    · exact hb
    · exact hbs
    · exact has
  · fin_cases k <;> fin_cases l
    · exact continuous_symbolNeg _ has
    · exact hb
    · exact hbs
    · exact ha
  · exact continuous_const

variable [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

theorem symbolCycle_cls_eq (a b : I → SymbolRing) (ha : Continuous a) (hb : Continuous b)
    (h : ∀ t, SymbolVanishes (star (a t) * a t + star (b t) * b t - 1)) :
    cls (symbolCycle.{u} G (a 0) (b 0) (h 0)) = cls (symbolCycle G (a 1) (b 1) (h 1)) := by
  let c := symbolCycle.{u} G (a 0) (b 0) (h 0)
  have hinv (t : I) (g : G) : (outerModule.{u} G).module.translate g
      (symbolFullOp G (a t) (b t)) = symbolFullOp G (a t) (b t) :=
    translate_symbolOperator G g _
  have hadm (t : I) : c.toKasparovCycle.admissibleOperator (symbolFullOp G (a t) (b t)) := by
    refine admissibleOperator_of_scalar c.toKasparovCycle
      (fun x => (Obj.unitDown (G := G) x : ℂ)) (fun x => ContinuousLinearMap.ext fun _ => rfl)
      (symbolFullOp G (a t) (b t)) (symbolFullOp_odd G (a t) (b t))
      (symbolFullOp_square_mem G (a t) (b t) (h t)) (symbolFullOp_star G (a t) (b t)) fun g => ?_
    change ((outerModule.{u} G).module.translate g (symbolFullOp G (a t) (b t)) -
      symbolFullOp G (a t) (b t)).val ∈ (outerModule.{u} G).module.hilbert.compactOperators
    rw [hinv, sub_self]
    exact (outerModule.{u} G).module.hilbert.compactOperators.zero_mem
  let T : c.toKasparovCycle.Operator := ⟨symbolFullOp G (a 1) (b 1), hadm 1⟩
  let P : Path c.toKasparovCycle.operatorPoint T :=
    { toFun := fun t => ⟨symbolFullOp G (a t) (b t), hadm t⟩
      continuous_toFun := (continuous_symbolFullOp G a b ha hb).subtype_mk _
      source' := Subtype.ext rfl
      target' := rfl }
  have hP (t : I) (g : G) : c.E.translateMap g (P t).val.val = (P t).val.val :=
    congrArg Subtype.val (hinv t g)
  have hT (g : G) : c.E.translateMap g T.val.val = T.val.val :=
    congrArg Subtype.val (hinv 1 g)
  exact Excision.cls_eq_of_operatorPath c T P hP hT

end Bost.Asymptotic
