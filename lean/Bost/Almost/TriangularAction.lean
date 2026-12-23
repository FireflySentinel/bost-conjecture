module

public import Bost.Almost.TriangularContraction
public import Bost.Lafforgue.Homotopy.Path
public import Bost.Almost.OrbitNorm

@[expose] public section

noncomputable section
open scoped unitInterval
open Bost.Analytic ContinuousLinearMap

namespace Bost.Lafforgue

variable {G X : Type*} [Group G] [TopologicalSpace G] [NormedAddCommGroup X] [NormedSpace ℂ X]
    {L : ContinuousLength G} (A : WeightedAction (𝕜 := ℂ) L X)
    (P : X →L[ℂ] X) (hP : P * P = P)
    (hA : ∀ g, (1-P) * (A.action g).toContinuousLinearMap * P = 0)

abbrev triangularOp (t : ℂ) (g : G) : X →L[ℂ] X :=
  contractionDeform P t (A.action g).toContinuousLinearMap

include hP in
theorem triangularOp_one (t : ℂ) : triangularOp A P t 1 = 1 := by
  rw [triangularOp,map_one]
  exact contractionDeform_id hP t

include hP hA in
theorem triangularOp_mul (t : ℂ) (g k : G) :
    triangularOp A P t (g*k) = triangularOp A P t g * triangularOp A P t k := by
  rw [triangularOp,map_mul]
  change contractionDeform P t ((A.action g).toContinuousLinearMap * (A.action k).toContinuousLinearMap) = _
  exact contractionDeform_mul hP (hA g) (hA k) t

include hP hA in
theorem triangularOp_inv (t : ℂ) (g : G) : triangularOp A P t g * triangularOp A P t g⁻¹ = 1 := by
  rw [← triangularOp_mul A P hP hA, mul_inv_cancel, triangularOp_one A P hP]

def triangularActionEquiv (t : ℂ) (g : G) : X ≃L[ℂ] X :=
  ContinuousLinearEquiv.equivOfInverse (triangularOp A P t g) (triangularOp A P t g⁻¹)
    (fun x => by change (triangularOp A P t g⁻¹ * triangularOp A P t g) x = x
                 rw [← triangularOp_mul A P hP hA,inv_mul_cancel,triangularOp_one A P hP]; rfl)
    (fun x => by change (triangularOp A P t g * triangularOp A P t g⁻¹) x = x
                 rw [triangularOp_inv A P hP hA]; rfl)

def triangularActionHom (t : ℂ) : G →* (X ≃L[ℂ] X) where
  toFun := triangularActionEquiv A P hP hA t
  map_one' := ContinuousLinearEquiv.ext (funext fun x => by change triangularOp A P t 1 x = x; rw [triangularOp_one A P hP]; rfl)
  map_mul' g h := ContinuousLinearEquiv.ext (funext fun x => by
    change triangularOp A P t (g*h) x = (triangularOp A P t g * triangularOp A P t h) x
    rw [triangularOp_mul A P hP hA])

theorem triangularOp_apply (t : ℂ) (g : G) (x : X) :
    triangularOp A P t g x = A.action g x + (t-1) • P (A.action g ((1-P) x)) := rfl

theorem triangularAction_continuous (t : ℂ) (x : X) :
    Continuous fun g => triangularActionHom A P hP hA t g x := by
  change Continuous fun g => triangularOp A P t g x
  simp only [triangularOp_apply]
  exact (A.continuous_orbit x).add ((P.continuous.comp (A.continuous_orbit ((1-P) x))).const_smul _)

theorem triangularOp_bound (t : ℂ) (ht : ‖t-1‖ ≤ 1) (g : G) (x : X) :
    ‖triangularOp A P t g x‖ ≤ (1+‖P‖*‖1-P‖)*L.weight g*‖x‖ := by
  rw [triangularOp_apply]
  refine (norm_add_le _ _).trans ?_
  have h1 := A.growth g x
  have h2 := (P.le_opNorm (A.action g ((1-P) x))).trans
    (mul_le_mul_of_nonneg_left ((A.growth g ((1-P) x)).trans
      (mul_le_mul_of_nonneg_left ((1-P : X →L[ℂ] X).le_opNorm x) (Real.exp_pos _).le)) (norm_nonneg _))
  rw [norm_smul]
  calc _ ≤ L.weight g*‖x‖ + ‖P‖*(L.weight g*(‖1-P‖*‖x‖)) :=
      add_le_add h1 ((mul_le_of_le_one_left (norm_nonneg _) ht).trans h2)
    _ = _ := by ring

def triangularPathOperator (g : G) : C(I, X →L[ℂ] X) :=
  ⟨fun t => triangularOp A P ((t : ℝ) : ℂ) g, by
    change Continuous fun t : I => (A.action g).toContinuousLinearMap +
      (((t : ℝ) : ℂ)-1) • (P*(A.action g).toContinuousLinearMap*(1-P))
    exact continuous_const.add (((Complex.continuous_ofReal.comp continuous_subtype_val).sub continuous_const).smul continuous_const)⟩

theorem triangularPathOperator_bound (g : G) (x : C(I,X)) :
    ‖pwPath (triangularPathOperator A P g) x‖ ≤ (1+‖P‖*‖1-P‖)*L.weight g*‖x‖ := by
  have hw : 0 ≤ L.weight g := (Real.exp_pos _).le
  have hm : 0 ≤ (1+‖P‖*‖1-P‖)*L.weight g := by positivity
  refine (ContinuousMap.norm_le _ (mul_nonneg hm (norm_nonneg _))).2 fun t => ?_
  change ‖triangularOp A P ((t : ℝ) : ℂ) g (x t)‖ ≤ _
  have ht : ‖((t : ℝ) : ℂ)-1‖ ≤ 1 := by
    rw [← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr t.property.2)]
    linarith [t.property.1]
  exact (triangularOp_bound A P ((t : ℝ) : ℂ) ht g (x t)).trans
    (mul_le_mul_of_nonneg_left (x.norm_coe_le_norm t) hm)

def triangularPathEquiv (g : G) : C(I,X) ≃L[ℂ] C(I,X) :=
  ContinuousLinearEquiv.equivOfInverse (pwPath (triangularPathOperator A P g)) (pwPath (triangularPathOperator A P g⁻¹))
    (fun x => ContinuousMap.ext fun t => by
      change (triangularOp A P ((t : ℝ) : ℂ) g⁻¹ * triangularOp A P ((t : ℝ) : ℂ) g) (x t) = x t
      rw [← triangularOp_mul A P hP hA,inv_mul_cancel,triangularOp_one A P hP]; rfl)
    (fun x => ContinuousMap.ext fun t => by
      change (triangularOp A P ((t : ℝ) : ℂ) g * triangularOp A P ((t : ℝ) : ℂ) g⁻¹) (x t) = x t
      rw [triangularOp_inv A P hP hA]; rfl)

def triangularPathHom : G →* (C(I,X) ≃L[ℂ] C(I,X)) where
  toFun := triangularPathEquiv A P hP hA
  map_one' := ContinuousLinearEquiv.ext (funext fun x => ContinuousMap.ext fun t => by
    change triangularOp A P ((t : ℝ) : ℂ) 1 (x t) = x t
    rw [triangularOp_one A P hP]; rfl)
  map_mul' g h := ContinuousLinearEquiv.ext (funext fun x => ContinuousMap.ext fun t => by
    change triangularOp A P ((t : ℝ) : ℂ) (g*h) (x t) =
      (triangularOp A P ((t : ℝ) : ℂ) g * triangularOp A P ((t : ℝ) : ℂ) h) (x t)
    rw [triangularOp_mul A P hP hA])

theorem triangularPath_continuous (x : C(I,X)) : Continuous fun g => triangularPathHom A P hP hA g x := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous fun p : G × I => triangularOp A P ((p.2 : ℝ) : ℂ) p.1 (x p.2)
  simp only [triangularOp_apply]
  refine (A.continuous_apply.comp (continuous_fst.prodMk (x.continuous.comp continuous_snd))).add ?_
  apply Continuous.smul
  · exact ((Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_snd)).sub continuous_const)
  · exact P.continuous.comp (A.continuous_apply.comp (continuous_fst.prodMk
      ((1-P : X →L[ℂ] X).continuous.comp (x.continuous.comp continuous_snd))))

theorem triangularPath_growth (g : G) (x : C(I,X)) :
    ‖triangularPathHom A P hP hA g x‖ ≤ (1+‖P‖*‖1-P‖)*L.weight g*‖x‖ := triangularPathOperator_bound A P g x

end Bost.Lafforgue
