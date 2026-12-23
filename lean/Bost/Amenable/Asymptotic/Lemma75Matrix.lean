module

public import Bost.Amenable.Asymptotic.CircleFamily
public import Bost.Amenable.Asymptotic.CircleRotation

@[expose] public section

noncomputable section
open Set Filter Topology TopologicalSpace
open scoped ZeroAtInfty BoundedContinuousFunction unitInterval

namespace Bost.Asymptotic

open Analytic Statement KK KK.Group Criterion.Universal Amenable.HigsonKasparov.OddSuspension

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] {B : Obj.{u} ℂ G} (E : HilbertObj B)

local instance matrixStage1 : Fact (IsCStar ℂ B.alg.carrier) := ⟨B.admissible.2.1⟩

local instance matrixStage2 : CStarAlgebra E.module.hilbert.adjointable :=
  HilbertModule.complexAdjointable E.module.hilbert

local instance matrixStage3 : PartialOrder (openCube 1 →ᵇ E.module.hilbert.adjointable) :=
  CStarAlgebra.spectralOrder _

local instance matrixStage4 : StarOrderedRing (openCube 1 →ᵇ E.module.hilbert.adjointable) :=
  CStarAlgebra.spectralOrderedRing _

local instance matrixStage5 : ContinuousFunctionalCalculus ℝ (openCube 1 →ᵇ E.module.hilbert.adjointable)
    IsSelfAdjoint :=
  IsSelfAdjoint.instContinuousFunctionalCalculus

section Ring

variable {A : Type*} [Ring A]

theorem rotation_unitary_off {c s : A} (h : c * s = s * c) :
    c * -s + s * c = 0 ∧ -s * c + c * s = 0 ∧ -s * -s + c * c = c * c + s * s := by
  refine ⟨?_, ?_, ?_⟩
  · rw [mul_neg, h, neg_add_cancel]
  · rw [neg_mul, ← h, neg_add_cancel]
  · rw [neg_mul_neg, add_comm]

theorem rotation_entry_first (c s r x y : A) :
    c * r * c + -s * x * c + (c * y * -s + -s * (1 - r) * -s) =
      (c * r - s * x) * c - (c * y - s * (1 - r)) * s := by
  noncomm_ring

theorem rotation_entry_upper (c s r x y : A) :
    c * r * s + -s * x * s + (c * y * c + -s * (1 - r) * c) =
      (c * r - s * x) * s + (c * y - s * (1 - r)) * c := by
  noncomm_ring

theorem rotation_entry_lower (c s r x y : A) :
    s * r * c + c * x * c + (s * y * -s + c * (1 - r) * -s) =
      (s * r + c * x) * c - (s * y + c * (1 - r)) * s := by
  noncomm_ring

end Ring

theorem matrixFamily_one : matrixFamily E 1 0 0 1 = 1 := by
  refine BoundedContinuousFunction.ext fun x => ?_
  change matrixOp E 1 0 0 1 = 1
  refine Subtype.ext (ContinuousLinearMap.ext fun z => ?_)
  rw [matrixOp_apply]
  apply SumSpace.ext
  · change z.1 + 0 = z.1
    rw [add_zero]
  · change 0 + z.2 = z.2
    rw [zero_add]

def rotationFamily (r : openCube 1 →ᵇ E.module.hilbert.adjointable) (s : ℝ) :
    openCube 1 →ᵇ (sumModule E.module.hilbert E.module.hilbert).adjointable :=
  matrixFamily E (rotationCos s r) (-rotationSin s r) (rotationSin s r) (rotationCos s r)

theorem rotationFamily_zero {r : openCube 1 →ᵇ E.module.hilbert.adjointable}
    (hr : IsSelfAdjoint r) : rotationFamily E r 0 = 1 := by
  rw [rotationFamily, rotationCos_zero hr, rotationSin_zero, neg_zero, matrixFamily_one]

theorem star_rotationFamily (r : openCube 1 →ᵇ E.module.hilbert.adjointable) (s : ℝ) :
    star (rotationFamily E r s) =
      matrixFamily E (rotationCos s r) (rotationSin s r) (-rotationSin s r) (rotationCos s r) := by
  rw [rotationFamily, matrixFamily_star, star_neg, star_rotationCos, star_rotationSin]

theorem star_rotationFamily_mul {r : openCube 1 →ᵇ E.module.hilbert.adjointable}
    (hr : IsSelfAdjoint r) (s : ℝ) : star (rotationFamily E r s) * rotationFamily E r s = 1 := by
  rw [star_rotationFamily, rotationFamily, matrixFamily_mul]
  have h1 := rotation_sq_add_sq s hr
  have h2 := (commute_rotation s r).eq
  have h := rotation_unitary_off (A := openCube 1 →ᵇ E.module.hilbert.adjointable) h2
  rw [h1, h.1, h.2.1, h.2.2.trans h1, matrixFamily_one]

theorem rotationFamily_translate {r : openCube 1 →ᵇ E.module.hilbert.adjointable}
    (hr : IsSelfAdjoint r) (g : G) (s : ℝ) :
    translateFamily E.double g (rotationFamily E r s) =
      rotationFamily E (translateFamily E g r) s := by
  have h := rotation_map (translateStar E g) (continuous_translateStar E g) hr s
  have hc : translateFamily E g (rotationCos s r) = rotationCos s (translateFamily E g r) := h.1
  have hs : translateFamily E g (rotationSin s r) = rotationSin s (translateFamily E g r) := h.2
  have hn : translateFamily E g (-rotationSin s r) = -translateFamily E g (rotationSin s r) :=
    map_neg (translateStar E g) (rotationSin s r)
  rw [rotationFamily, matrixFamily_translate, hn, hc, hs]
  rfl

theorem rotationFamily_translate_negligible {F : E.module.hilbert.adjointable}
    {r : openCube 1 →ᵇ E.module.hilbert.adjointable} (h : Radius F r) (g : G) (s : ℝ) :
    Negligible E.double
      (translateFamily E.double g (rotationFamily E r s) - rotationFamily E r s) := by
  have hr : translateStar E g r - r ∈ (negligibleClosedIdeal E).ideal :=
    (mem_negligibleIdeal E _).mpr (h.translate g)
  have hm := CircleData.rotation_translate (J := negligibleClosedIdeal E) (translateStar E g)
    (continuous_translateStar E g) hr h.selfAdjoint s
  have hc : Negligible E (translateFamily E g (rotationCos s r) - rotationCos s r) :=
    negligible_of_mem hm.1
  have hs : Negligible E (translateFamily E g (rotationSin s r) - rotationSin s r) :=
    negligible_of_mem hm.2
  have hn : translateFamily E g (-rotationSin s r) - -rotationSin s r =
      -(translateFamily E g (rotationSin s r) - rotationSin s r) := by
    have e : translateFamily E g (-rotationSin s r) = -translateFamily E g (rotationSin s r) :=
      map_neg (translateStar E g) (rotationSin s r)
    rw [e]
    abel
  have hns : Negligible E (translateFamily E g (-rotationSin s r) - -rotationSin s r) := by
    rw [hn]
    refine negligible_of_mem ?_
    exact (negligibleClosedIdeal E).ideal.neg_mem ((mem_negligibleIdeal E _).mpr hs)
  rw [rotationFamily, matrixFamily_translate, matrixFamily_sub]
  exact negligible_matrixFamily E hc hns hs hc

theorem rotationFamily_continuous_translate {F : E.module.hilbert.adjointable}
    {r : openCube 1 →ᵇ E.module.hilbert.adjointable} (h : Radius F r) (s : ℝ) :
    Continuous fun g : G => translateFamily E.double g (rotationFamily E r s) := by
  simp only [rotationFamily_translate E h.selfAdjoint]
  have hc := continuous_rotation_radius h.continuous_translate
    (fun g => (h.toRadiusBounds.translate g).selfAdjoint)
    (fun g => (h.toRadiusBounds.translate g).spectrum) s
  exact continuous_matrixFamily E hc.1 hc.2.neg hc.2 hc.1

theorem rotationFamily_continuous {r : openCube 1 →ᵇ E.module.hilbert.adjointable}
    (hs : spectrum ℝ r ⊆ Icc 0 1) : Continuous fun s : I => rotationFamily E r s := by
  have hc := continuous_rotation_angle (r := r) hs
  exact continuous_matrixFamily E hc.1 hc.2.neg hc.2 hc.1

theorem matrixFamily_conjugate (c s r y x : openCube 1 →ᵇ E.module.hilbert.adjointable)
    (hc : star c = c) (hs : star s = s) :
    matrixFamily E c (-s) s c * matrixFamily E r y x (1 - r) * star (matrixFamily E c (-s) s c) =
      matrixFamily E ((c * r - s * x) * c - (c * y - s * (1 - r)) * s)
        ((c * r - s * x) * s + (c * y - s * (1 - r)) * c)
        ((s * r + c * x) * c - (s * y + c * (1 - r)) * s)
        ((s * r + c * x) * s + (s * y + c * (1 - r)) * c) := by
  rw [matrixFamily_star, star_neg, hc, hs, matrixFamily_mul, matrixFamily_mul]
  congr 1
  · simp only [add_mul]
    exact rotation_entry_first (A := openCube 1 →ᵇ E.module.hilbert.adjointable) c s r x y
  · simp only [add_mul]
    exact rotation_entry_upper (A := openCube 1 →ᵇ E.module.hilbert.adjointable) c s r x y
  · simp only [add_mul]
    exact rotation_entry_lower (A := openCube 1 →ᵇ E.module.hilbert.adjointable) c s r x y

theorem rotationFamily_conjugate (F : E.module.hilbert.adjointable)
    (r : openCube 1 →ᵇ E.module.hilbert.adjointable) :
    rotationFamily E r 1 * circleFamily F r * star (rotationFamily E r 1) =
      matrixFamily E
        ((rotationCos 1 r * r - rotationSin 1 r *
              (circleRoot r * BoundedContinuousFunction.const (openCube 1) F)) *
            rotationCos 1 r -
          (rotationCos 1 r *
              (circleRoot r * star (BoundedContinuousFunction.const (openCube 1) F)) -
            rotationSin 1 r * (1 - r)) * rotationSin 1 r)
        ((rotationCos 1 r * r - rotationSin 1 r *
              (circleRoot r * BoundedContinuousFunction.const (openCube 1) F)) *
            rotationSin 1 r +
          (rotationCos 1 r *
              (circleRoot r * star (BoundedContinuousFunction.const (openCube 1) F)) -
            rotationSin 1 r * (1 - r)) * rotationCos 1 r)
        ((rotationSin 1 r * r + rotationCos 1 r *
              (circleRoot r * BoundedContinuousFunction.const (openCube 1) F)) *
            rotationCos 1 r -
          (rotationSin 1 r *
              (circleRoot r * star (BoundedContinuousFunction.const (openCube 1) F)) +
            rotationCos 1 r * (1 - r)) * rotationSin 1 r)
        ((rotationSin 1 r * r + rotationCos 1 r *
              (circleRoot r * BoundedContinuousFunction.const (openCube 1) F)) *
            rotationSin 1 r +
          (rotationSin 1 r *
              (circleRoot r * star (BoundedContinuousFunction.const (openCube 1) F)) +
            rotationCos 1 r * (1 - r)) * rotationCos 1 r) := by
  exact matrixFamily_conjugate E _ _ r _ _ (star_rotationCos 1 r) (star_rotationSin 1 r)

end Bost.Asymptotic
