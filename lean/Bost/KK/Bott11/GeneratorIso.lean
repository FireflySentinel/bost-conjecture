module

public import Bost.KK.Bott11.GeneratorClasses
public import Bost.KK.Complexify.ClassFunctor
public import Bost.Amenable.Asymptotic.BottElement

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Set Filter Complex
open scoped ZeroAtInfty Topology

namespace Bost.KK.Bott11

open Analytic Statement Complexify Existence MeyerNest ScalarIndex Criterion.Universal
open Bost.Asymptotic

universe u v

set_option backward.isDefEq.respectTransparency false

attribute [local instance 1800] GAlgebra.normedSpace GAlgebra.starModule GAlgebra.scalarTower
  GAlgebra.smulCommClass

def cubeInverse (v : ℝ) : ℝ := 1 / 2 + v / (2 * (Real.sqrt (v ^ 2 + 4) + 2))

theorem cubeInverse_mem (v : ℝ) : 0 < cubeInverse v ∧ cubeInverse v < 1 := by
  have h : |v| < Real.sqrt (v ^ 2 + 4) := by
    refine Real.lt_sqrt_of_sq_lt ?_
    rw [sq_abs]
    linarith
  have hd : 0 < 2 * (Real.sqrt (v ^ 2 + 4) + 2) := by positivity
  have h' : |v / (2 * (Real.sqrt (v ^ 2 + 4) + 2))| < 1 / 2 := by
    rw [abs_div, abs_of_pos hd, div_lt_iff₀ hd]
    linarith [Real.sqrt_nonneg (v ^ 2 + 4)]
  obtain ⟨h₁, h₂⟩ := abs_lt.mp h'
  unfold cubeInverse
  constructor <;> linarith

def cubeOfReal (v : ℝ) : openCube 1 :=
  ⟨fun _ => ⟨cubeInverse v, (cubeInverse_mem v).1.le, (cubeInverse_mem v).2.le⟩, by
    rintro ⟨_, h | h⟩
    · exact (cubeInverse_mem v).1.ne' (congrArg Subtype.val h)
    · exact (cubeInverse_mem v).2.ne (congrArg Subtype.val h)⟩

theorem continuous_cubeOfReal : Continuous cubeOfReal := by
  have h : Continuous cubeInverse := by
    unfold cubeInverse
    refine continuous_const.add (continuous_id.div ?_ fun v => ?_)
    · fun_prop
    · exact (by positivity : (0 : ℝ) < 2 * (Real.sqrt (v ^ 2 + 4) + 2)).ne'
  exact Continuous.subtype_mk (continuous_pi fun _ => Continuous.subtype_mk h _) _

theorem bottCoordinate_cubeOfReal (v : ℝ) : bottCoordinate (cubeOfReal v) = v := by
  change (2 * cubeInverse v - 1) / (cubeInverse v * (1 - cubeInverse v)) = v
  have hs : Real.sqrt (v ^ 2 + 4) ^ 2 = v ^ 2 + 4 := Real.sq_sqrt (by positivity)
  have hd : Real.sqrt (v ^ 2 + 4) + 2 ≠ 0 := (by positivity : (0 : ℝ) < _).ne'
  have h₁ : cubeInverse v * (1 - cubeInverse v) = (Real.sqrt (v ^ 2 + 4) + 2)⁻¹ := by
    unfold cubeInverse
    field_simp
    linear_combination hs
  have h₂ : 2 * cubeInverse v - 1 = v / (Real.sqrt (v ^ 2 + 4) + 2) := by
    unfold cubeInverse
    field_simp
    ring
  rw [h₁, h₂, div_inv_eq_mul, div_mul_cancel₀ v hd]

theorem cubeOfReal_bottCoordinate (x : openCube 1) : cubeOfReal (bottCoordinate x) = x := by
  have hx := openCube_one_coord x
  refine Subtype.ext (funext fun i => Subtype.ext ?_)
  rw [Subsingleton.elim i 0]
  change cubeInverse (bottCoordinate x) = (x.val 0 : ℝ)
  have ha : 0 < (x.val 0 : ℝ) * (1 - x.val 0) := mul_pos hx.1 (sub_pos.mpr hx.2)
  have hle : (x.val 0 : ℝ) * (1 - x.val 0) ≤ 1 / 4 := by
    nlinarith [sq_nonneg ((x.val 0 : ℝ) - 1 / 2)]
  have hs : Real.sqrt (bottCoordinate x ^ 2 + 4) =
      (1 - 2 * ((x.val 0 : ℝ) * (1 - x.val 0))) / ((x.val 0 : ℝ) * (1 - x.val 0)) := by
    have h : bottCoordinate x ^ 2 + 4 =
        ((1 - 2 * ((x.val 0 : ℝ) * (1 - x.val 0))) / ((x.val 0 : ℝ) * (1 - x.val 0))) ^ 2 := by
      unfold bottCoordinate
      have h₁ := hx.1.ne'
      have h₂ := (sub_pos.mpr hx.2).ne'
      field_simp
      ring
    rw [h, Real.sqrt_sq (div_nonneg (by linarith) ha.le)]
  have hd : Real.sqrt (bottCoordinate x ^ 2 + 4) + 2 =
      ((x.val 0 : ℝ) * (1 - x.val 0))⁻¹ := by
    have h₁ := hx.1.ne'
    have h₂ := (sub_pos.mpr hx.2).ne'
    rw [hs]
    field_simp
    ring
  unfold cubeInverse
  rw [hd]
  unfold bottCoordinate
  have h₁ := hx.1.ne'
  have h₂ := (sub_pos.mpr hx.2).ne'
  field_simp
  ring

def cubeHomeo : openCube 1 ≃ₜ ℝ where
  toFun := bottCoordinate
  invFun := cubeOfReal
  left_inv := cubeOfReal_bottCoordinate
  right_inv := bottCoordinate_cubeOfReal
  continuous_toFun := continuous_bottCoordinate
  continuous_invFun := continuous_cubeOfReal

def squarePlane : Square ≃ₜ ℝ × ℝ :=
  cubeHomeo.prodCongr (cubeHomeo.trans (Homeomorph.neg ℝ))

variable (G : Type v) [Group G] [TopologicalSpace G]

def bottProjectionOp : (unitModule.{u} G).module.hilbert.adjointable :=
  symbolOp G (wSymbol squarePlane)

def squareCoordinate (p : Square) : ℂ :=
  (bottCoordinate p.1 : ℂ) + (bottCoordinate p.2 : ℂ) * I

theorem squareValue_bottProjectionOp (b : PlaneB.{u} G) (p : Square) :
    squareValue G ((bottProjectionOp G).val b) p =
      (Real.sqrt (1 + ‖squareCoordinate p‖ ^ 2) : ℂ)⁻¹ * squareCoordinate p *
        squareValue G b p := by
  change star (bottFunction.toFun (bottCoordinate p.1, -bottCoordinate p.2)) *
    squareValue G b p = _
  refine congrArg (· * squareValue G b p) ?_
  change star ((Real.sqrt (radial (bottCoordinate p.1, -bottCoordinate p.2)) : ℂ) *
    coordinate (bottCoordinate p.1, -bottCoordinate p.2)) = _
  have h₁ : radial (bottCoordinate p.1, -bottCoordinate p.2) =
      (1 + ‖squareCoordinate p‖ ^ 2)⁻¹ := by
    have h : ‖squareCoordinate p‖ ^ 2 = bottCoordinate p.1 ^ 2 + bottCoordinate p.2 ^ 2 := by
      rw [Complex.sq_norm]
      simp [squareCoordinate, Complex.normSq_apply, sq]
    rw [radial, h, neg_sq, add_assoc]
  have h₂ : star (coordinate (bottCoordinate p.1, -bottCoordinate p.2)) = squareCoordinate p := by
    simp [coordinate, squareCoordinate]
  rw [star_mul', h₂, h₁, Real.sqrt_inv, Complex.star_def, conj_ofReal, ofReal_inv]

theorem bottProjectionFredholm : ScalarFredholm (unitModule.{u} G) (bottProjectionOp G) :=
  symbolFredholm G _ (wSymbol_unimodular squarePlane)

variable [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

theorem isIso_complexBott : IsIso (cls (complexBott.{u} G)) := by
  have h : classMap (bottClass (realUnit.{u} G)) = cls (complexBott G) :=
    classMap_cls (bottCycle (realUnit G))
  refine ⟨⟨classMap (diracClass (realUnit.{u} G)), ?_, ?_⟩⟩
  · rw [← h, ← classMap_comp, bottClass_diracClass, classMap_id]
  · rw [← h, ← classMap_comp, diracClass_bottClass, classMap_id]

theorem isIso_bottProjection :
    IsIso (evenClass (Quotient.mk (evenHomotopySetoid (cplxUnit.{u} G) (plane2 G))
      (scalarCycle (unitModule G) (bottProjectionOp G) (bottProjectionFredholm G)))) := by
  change IsIso (cls (fredholmCycle.{u} G squarePlane))
  rw [← fredholm_class]
  have h₁ : IsIso (ofHom (unitComplexHom.{u} G)) := (unitComplexIso G).isIso_hom
  have h₂ := isIso_complexBott.{u} G
  have h₃ : IsIso (ofHom (kappaMap.{u} G squarePlane)) :=
    (KKCone.isoOfBijective (kappaMap G squarePlane)
      (kappaMap_bijective G squarePlane)).isIso_hom
  infer_instance

end Bost.KK.Bott11
