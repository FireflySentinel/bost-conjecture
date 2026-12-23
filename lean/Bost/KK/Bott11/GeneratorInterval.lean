module

public import Bost.KK.Bott11.GeneratorIso
public import Bost.Amenable.Asymptotic.OddKK
public import Bost.Amenable.Asymptotic.RhoCycle
public import Bost.Amenable.Asymptotic.Rho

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

variable (G : Type v) [Group G] [TopologicalSpace G]

abbrev line1 : Obj.{u} ℂ G := (cplxUnit.{u} G).susp

abbrev LineB : Type u := (line1.{u} G).alg.carrier

local instance line1Fact : Fact (IsCStar ℂ (line1.{u} G).alg.carrier) :=
  ⟨(line1.{u} G).admissible.2.1⟩

def lineValue (b : LineB.{u} G) (x : openCube 1) : ℂ :=
  downValue G ((show C₀(openCube 1, (cplxUnit.{u} G).alg.carrier) from b) x)

def ofLine (f : C₀(openCube 1, ℂ)) : LineB.{u} G :=
  show C₀(openCube 1, (cplxUnit.{u} G).alg.carrier) from
    { toFun := fun x => upValue G (f x)
      continuous_toFun := (isometry_upValue G).continuous.comp f.continuous
      zero_at_infty' :=
        ((isometry_upValue G).continuous.tendsto (0 : ℂ)).comp
          (show Tendsto f (cocompact (openCube 1)) (𝓝 0) from f.zero_at_infty') }

theorem lineValue_ofLine (f : C₀(openCube 1, ℂ)) (x : openCube 1) :
    lineValue G (ofLine G f) x = f x := rfl

theorem lineValue_ext {b c : LineB.{u} G} (h : ∀ x, lineValue G b x = lineValue G c x) : b = c :=
  ZeroAtInftyContinuousMap.ext fun x => ULift.down_injective (h x)

theorem lineValue_continuous (b : LineB.{u} G) : Continuous (lineValue G b) :=
  (isometry_downValue G).continuous.comp
    (show C₀(openCube 1, (cplxUnit.{u} G).alg.carrier) from b).continuous

theorem lineValue_tendsto (b : LineB.{u} G) :
    Tendsto (lineValue G b) (cocompact (openCube 1)) (𝓝 0) :=
  ((isometry_downValue.{u} G).continuous.tendsto 0).comp
    (show Tendsto (show C₀(openCube 1, (cplxUnit.{u} G).alg.carrier) from b)
      (cocompact (openCube 1)) (𝓝 0) from
      (show C₀(openCube 1, (cplxUnit.{u} G).alg.carrier) from b).zero_at_infty')

theorem lineValue_mul (b c : LineB.{u} G) (x : openCube 1) :
    lineValue G (b * c) x = lineValue G b x * lineValue G c x := rfl

theorem lineValue_star (b : LineB.{u} G) (x : openCube 1) :
    lineValue G (star b) x = star (lineValue G b x) := rfl

theorem lineValue_add (b c : LineB.{u} G) (x : openCube 1) :
    lineValue G (b + c) x = lineValue G b x + lineValue G c x := rfl

theorem lineValue_sub (b c : LineB.{u} G) (x : openCube 1) :
    lineValue G (b - c) x = lineValue G b x - lineValue G c x := rfl

theorem lineValue_smul (r : ℂ) (b : LineB.{u} G) (x : openCube 1) :
    lineValue G (r • b) x = r * lineValue G b x := rfl

theorem norm_lineValue_le (b : LineB.{u} G) (x : openCube 1) : ‖lineValue G b x‖ ≤ ‖b‖ :=
  (show C₀(openCube 1, (cplxUnit.{u} G).alg.carrier) from b).toBCF.norm_coe_le_norm x

def rhoScalar (x : openCube 1) : ℂ := (rhoWeight x : ℂ)

theorem continuous_rhoScalar : Continuous rhoScalar :=
  Complex.continuous_ofReal.comp continuous_rhoWeight

theorem norm_rhoScalar_le (x : openCube 1) : ‖rhoScalar x‖ ≤ 1 := by
  rw [rhoScalar, Complex.norm_real, Real.norm_of_nonneg (rhoWeight_nonneg x)]
  exact rhoWeight_le_one x

def rhoElement (b : LineB.{u} G) : LineB.{u} G :=
  ofLine G
    ⟨⟨fun x => rhoScalar x * lineValue G b x,
      continuous_rhoScalar.mul (lineValue_continuous G b)⟩, by
      refine squeeze_zero_norm (fun x => ?_) (tendsto_zero_iff_norm_tendsto_zero.mp
        (lineValue_tendsto G b))
      change ‖rhoScalar x * lineValue G b x‖ ≤ ‖lineValue G b x‖
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (norm_rhoScalar_le x)⟩

theorem lineValue_rhoElement (b : LineB.{u} G) (x : openCube 1) :
    lineValue G (rhoElement G b) x = rhoScalar x * lineValue G b x := rfl

def rhoCLM : LineB.{u} G →L[ℂ] LineB.{u} G :=
  LinearMap.mkContinuous
    { toFun := rhoElement G
      map_add' := fun b c => lineValue_ext G fun x => by
        rw [lineValue_add, lineValue_rhoElement, lineValue_rhoElement, lineValue_rhoElement,
          lineValue_add, mul_add]
      map_smul' := fun r b => lineValue_ext G fun x => by
        rw [RingHom.id_apply, lineValue_smul, lineValue_rhoElement, lineValue_rhoElement,
          lineValue_smul, mul_left_comm] } 1
    (fun b => by
      rw [one_mul]
      refine (BoundedContinuousFunction.norm_le (norm_nonneg b)).mpr fun x => ?_
      change ‖rhoScalar x * lineValue G b x‖ ≤ ‖b‖
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (norm_rhoScalar_le x)).trans
        (norm_lineValue_le G b x))

def lineModule : HilbertObj (line1.{u} G) where
  module := selfEquivariantModule (line1.{u} G).alg.action
  continuous := ⟨fun x => IsometricAction.StronglyContinuous.continuous_orbit
    (self := (line1.{u} G).continuous) x⟩
  separable := (line1.{u} G).admissible.2.2

theorem rhoCLM_isAdjoint :
    (lineModule.{u} G).module.hilbert.IsAdjoint (rhoCLM G) (rhoCLM G) := by
  intro b c
  change star (rhoElement G b) * (show LineB.{u} G from c) =
    star (show LineB.{u} G from b) * rhoElement G c
  refine lineValue_ext G fun x => ?_
  rw [lineValue_mul, lineValue_mul, lineValue_star, lineValue_star, lineValue_rhoElement,
    lineValue_rhoElement, star_mul, rhoScalar, Complex.star_def, conj_ofReal]
  exact mul_assoc _ _ _

def rhoOp : (lineModule.{u} G).module.hilbert.adjointable :=
  ⟨rhoCLM G, rhoCLM G, rhoCLM_isAdjoint G⟩

theorem rhoOp_star : star (rhoOp.{u} G) = rhoOp G := by
  have : Fact (IsCStar ℂ (line1.{u} G).alg.carrier) := line1Fact G
  exact Subtype.ext (((lineModule.{u} G).module.hilbert.isAdjoint_star (rhoOp G)).unique
    (rhoCLM_isAdjoint G))

theorem line1_action (g : G) (b : LineB.{u} G) : (line1.{u} G).alg.action g b = b :=
  lineValue_ext G fun _ => rfl

theorem rhoOp_translate (k : G) :
    (lineModule.{u} G).module.translate k (rhoOp G) = rhoOp G := by
  refine Subtype.ext (ContinuousLinearMap.ext fun b => ?_)
  change (line1.{u} G).alg.action k (rhoElement G ((line1.{u} G).alg.action k⁻¹ b)) =
    rhoElement G b
  rw [line1_action, line1_action]

theorem tendsto_cubeCosine_sq :
    Tendsto (fun x : openCube 1 => cubeCosine x.val ^ 2) (cocompact (openCube 1)) (𝓝 0) := by
  have h : Tendsto (fun x => ‖cosineWeight x‖) (cocompact (openCube 1)) (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mp cosineWeight.zero_at_infty'
  have h' := h.pow 2
  rw [zero_pow two_ne_zero] at h'
  refine h'.congr fun x => ?_
  rw [cosineWeight_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs]

theorem cubeCosine_sq (x : openCube 1) :
    cubeCosine x.val ^ 2 = 4 * (x.val 0 : ℝ) * (1 - (x.val 0 : ℝ)) := by
  have h := openCube_one_coord x
  exact Real.sq_sqrt (mul_nonneg (by linarith) (sub_nonneg.mpr h.2.le))

theorem rhoWeight_defect_le (x : openCube 1) :
    rhoWeight x * (1 - rhoWeight x) ≤ cubeCosine x.val ^ 2 := by
  have h := openCube_one_coord x
  have hd : 0 < 1 - (x.val 0 : ℝ) := sub_pos.mpr h.2
  rw [cubeCosine_sq]
  unfold rhoWeight rhoParameter
  rcases le_total ((x.val 0 : ℝ) / (1 - x.val 0)) 1 with hr | hr
  · rw [min_eq_right hr]
    have hx : (x.val 0 : ℝ) ≤ 1 / 2 := by
      rw [div_le_one hd] at hr
      linarith
    have h₁ : (x.val 0 : ℝ) / (1 - x.val 0) ≤ 2 * x.val 0 := by
      rw [div_le_iff₀ hd]
      nlinarith [h.1]
    have h₂ : 0 ≤ (x.val 0 : ℝ) / (1 - x.val 0) := div_nonneg h.1.le hd.le
    have h₃ : 1 - (x.val 0 : ℝ) / (1 - x.val 0) ≤ 2 * (1 - x.val 0) := by linarith
    have h₄ := mul_le_mul h₁ h₃ (sub_nonneg.mpr hr) (by linarith [h.1])
    linarith
  · rw [min_eq_left hr]
    nlinarith [h.1]

theorem tendsto_rhoWeight_defect :
    Tendsto (fun x => rhoWeight x * (1 - rhoWeight x)) (cocompact (openCube 1)) (𝓝 0) :=
  squeeze_zero (fun x => mul_nonneg (rhoWeight_nonneg x)
    (sub_nonneg.mpr (rhoWeight_le_one x))) rhoWeight_defect_le tendsto_cubeCosine_sq

theorem rhoOp_square_compact :
    (rhoOp.{u} G * rhoOp G - rhoOp G).val ∈ (lineModule.{u} G).module.hilbert.compactOperators := by
  have hd : Tendsto (fun x => ((rhoWeight x * rhoWeight x - rhoWeight x : ℝ) : ℂ))
      (cocompact (openCube 1)) (𝓝 0) := by
    have h := (Complex.continuous_ofReal.tendsto _).comp tendsto_rhoWeight_defect.neg
    rw [neg_zero, ofReal_zero] at h
    refine h.congr fun x => ?_
    change ((-(rhoWeight x * (1 - rhoWeight x)) : ℝ) : ℂ) = _
    congr 1
    ring
  let d : C₀(openCube 1, ℂ) := ⟨⟨fun x => ((rhoWeight x * rhoWeight x - rhoWeight x : ℝ) : ℂ),
    Complex.continuous_ofReal.comp
      ((continuous_rhoWeight.mul continuous_rhoWeight).sub continuous_rhoWeight)⟩, hd⟩
  have e : (rhoOp.{u} G * rhoOp G - rhoOp G).val = selfLeft (𝕜 := ℂ) (ofLine.{u} G d) := by
    refine ContinuousLinearMap.ext fun b => ?_
    change rhoElement G (rhoElement G b) - rhoElement G b = ofLine G d * (show LineB.{u} G from b)
    refine lineValue_ext G fun x => ?_
    rw [lineValue_sub, lineValue_rhoElement, lineValue_rhoElement, lineValue_mul,
      lineValue_ofLine]
    change rhoScalar x * (rhoScalar x * lineValue G b x) - rhoScalar x * lineValue G b x =
      ((rhoWeight x * rhoWeight x - rhoWeight x : ℝ) : ℂ) * lineValue G b x
    rw [rhoScalar, ofReal_sub, ofReal_mul]
    ring
  rw [e]
  exact selfLeft_mem_compact (RealCStar.mem_closure_span_mul_star_rclike
    (line1.{u} G).admissible.2.1 (ofLine G d))

def rhoCycle : Bost.Asymptotic.OddCycle (cplxUnit.{u} G) (line1 G) where
  target := lineModule G
  representation := scalarRepresentation (lineModule G)
  representation_equivariant g a := scalarRepresentation_equivariant (lineModule G) g a
  operator := rhoOp G
  compact_adjoint a := by
    rw [rhoOp_star, sub_self, mul_zero]
    exact Submodule.zero_mem _
  compact_square a := by
    rw [scalarRepresentation_apply]
    exact (lineModule.{u} G).module.hilbert.compactOperators.smul_mem _ (rhoOp_square_compact G)
  compact_translate k a := by
    rw [rhoOp_translate, sub_self, mul_zero]
    exact Submodule.zero_mem _
  compact_commutator a := by
    rw [scalarRepresentation_commute]
    exact Submodule.zero_mem _
  continuous_translate a := by
    simp only [rhoOp_translate, sub_self, mul_zero]
    exact continuous_const

def intervalSymbol : Symbol where
  toFun p := (cubeCosine p.1.val : ℂ) * (2 * rhoScalar p.2 - 1) - (cubeSine p.1.val : ℂ) * I
  continuous := by
    have h₁ : Continuous fun p : Square => (cubeCosine p.1.val : ℂ) :=
      Complex.continuous_ofReal.comp
        (continuous_cubeCosine.comp (continuous_subtype_val.comp continuous_fst))
    have h₂ : Continuous fun p : Square => (cubeSine p.1.val : ℂ) :=
      Complex.continuous_ofReal.comp
        (continuous_cubeSine.comp (continuous_subtype_val.comp continuous_fst))
    exact (h₁.mul ((continuous_const.mul (continuous_rhoScalar.comp continuous_snd)).sub
      continuous_const)).sub (h₂.mul continuous_const)
  norm_le p := by
    have h : ‖(cubeCosine p.1.val : ℂ) * (2 * rhoScalar p.2 - 1) -
        (cubeSine p.1.val : ℂ) * I‖ ^ 2 =
        (cubeCosine p.1.val * (2 * rhoWeight p.2 - 1)) ^ 2 + cubeSine p.1.val ^ 2 := by
      rw [Complex.sq_norm]
      simp [rhoScalar, Complex.normSq_apply, sq]
    have hs : cubeCosine p.1.val ^ 2 + cubeSine p.1.val ^ 2 = 1 := by
      rw [cubeCosine_sq]
      unfold cubeSine
      ring
    have hr : (2 * rhoWeight p.2 - 1) ^ 2 ≤ 1 := by
      nlinarith [rhoWeight_nonneg p.2, rhoWeight_le_one p.2]
    have h' : ‖(cubeCosine p.1.val : ℂ) * (2 * rhoScalar p.2 - 1) -
        (cubeSine p.1.val : ℂ) * I‖ ^ 2 ≤ 1 := by
      rw [h, mul_pow]
      nlinarith [sq_nonneg (cubeCosine p.1.val)]
    exact (sq_le_one_iff₀ (norm_nonneg _)).mp h'

theorem intervalSymbol_defect (p : Square) :
    1 - ‖intervalSymbol.toFun p‖ ^ 2 =
      cubeCosine p.1.val ^ 2 * (4 * (rhoWeight p.2 * (1 - rhoWeight p.2))) := by
  have h : ‖intervalSymbol.toFun p‖ ^ 2 =
      (cubeCosine p.1.val * (2 * rhoWeight p.2 - 1)) ^ 2 + cubeSine p.1.val ^ 2 := by
    rw [Complex.sq_norm]
    simp [intervalSymbol, rhoScalar, Complex.normSq_apply, sq]
  have hs : cubeSine p.1.val ^ 2 = 1 - cubeCosine p.1.val ^ 2 := by
    rw [cubeCosine_sq]
    unfold cubeSine
    ring
  rw [h, hs]
  ring

theorem intervalSymbol_unimodular : Unimodular intervalSymbol := by
  have hb (x : openCube 1) : 0 ≤ 4 * (rhoWeight x * (1 - rhoWeight x)) ∧
      4 * (rhoWeight x * (1 - rhoWeight x)) ≤ 1 := by
    have h₀ := rhoWeight_nonneg x
    have h₁ := rhoWeight_le_one x
    constructor
    · exact mul_nonneg (by norm_num) (mul_nonneg h₀ (sub_nonneg.mpr h₁))
    · nlinarith [sq_nonneg (2 * rhoWeight x - 1)]
  have ha (x : openCube 1) : cubeCosine x.val ^ 2 ≤ 1 := by
    rw [cubeCosine_sq]
    nlinarith [sq_nonneg (2 * (x.val 0 : ℝ) - 1)]
  unfold Unimodular
  simp only [intervalSymbol_defect]
  rw [← Filter.coprod_cocompact]
  refine Tendsto.sup ?_ ?_
  · refine squeeze_zero (fun p => mul_nonneg (sq_nonneg _) (hb p.2).1) (fun p => ?_)
      (tendsto_cubeCosine_sq.comp tendsto_comap)
    exact mul_le_of_le_one_right (sq_nonneg _) (hb p.2).2
  · have h := tendsto_rhoWeight_defect.const_mul 4
    rw [mul_zero] at h
    refine squeeze_zero (fun p => mul_nonneg (sq_nonneg _) (hb p.2).1) (fun p => ?_)
      (h.comp tendsto_comap)
    exact mul_le_of_le_one_left (hb p.2).1 (ha p.1)

end Bost.KK.Bott11
