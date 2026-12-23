module

public import Bost.Amenable.Asymptotic.RadiusRelations

@[expose] public section

noncomputable section
open Set Filter Topology TopologicalSpace ContinuousLinearMap
open scoped ZeroAtInfty BoundedContinuousFunction

namespace Bost.Asymptotic

open Analytic Statement KK KK.Group Criterion.Universal

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] {B : Obj.{u} ℂ G} {E : HilbertObj B}

local instance : Fact (IsCStar ℂ B.alg.carrier) := ⟨B.admissible.2.1⟩

local instance : CStarAlgebra E.module.hilbert.adjointable :=
  HilbertModule.complexAdjointable E.module.hilbert

local instance : PartialOrder (openCube 1 →ᵇ E.module.hilbert.adjointable) :=
  CStarAlgebra.spectralOrder _

local instance : StarOrderedRing (openCube 1 →ᵇ E.module.hilbert.adjointable) :=
  CStarAlgebra.spectralOrderedRing _

def circleFamily (F : E.module.hilbert.adjointable)
    (r : openCube 1 →ᵇ E.module.hilbert.adjointable) :
    openCube 1 →ᵇ (sumModule E.module.hilbert E.module.hilbert).adjointable :=
  matrixFamily E r (circleRoot r * star (BoundedContinuousFunction.const (openCube 1) F))
    (circleRoot r * BoundedContinuousFunction.const (openCube 1) F) (1 - r)

theorem negligible_of_mem {x : openCube 1 →ᵇ E.module.hilbert.adjointable}
    (hx : x ∈ (negligibleClosedIdeal E).ideal) : Negligible E x :=
  (mem_negligibleIdeal E x).mp hx

theorem translate_const (g : G) (F : E.module.hilbert.adjointable) :
    translateFamily E g (BoundedContinuousFunction.const (openCube 1) F) =
      BoundedContinuousFunction.const (openCube 1) (E.module.translate g F) :=
  BoundedContinuousFunction.ext fun _ => rfl

theorem circleFamily_translate {F : E.module.hilbert.adjointable}
    {r : openCube 1 →ᵇ E.module.hilbert.adjointable} (hr : IsSelfAdjoint r) (g : G) :
    translateFamily E.double g (circleFamily F r) =
      circleFamily (E.module.translate g F) (translateFamily E g r) := by
  rw [circleFamily, matrixFamily_translate]
  have hb : translateFamily E g (circleRoot r) = circleRoot (translateFamily E g r) :=
    circleRoot_map (translateStar E g) (continuous_translateStar E g) hr
  have h1 (x y : openCube 1 →ᵇ E.module.hilbert.adjointable) :
      translateFamily E g (x * y) = translateFamily E g x * translateFamily E g y :=
    map_mul (translateHomFamily E g) x y
  have h2 : translateFamily E g (1 - r) = 1 - translateFamily E g r :=
    (map_sub (translateHomFamily E g) 1 r).trans
      (congrArg (· - translateFamily E g r) (map_one (translateHomFamily E g)))
  rw [h1, h1, h2, translateFamily_star, translate_const, hb]
  rfl

theorem translateStar_apply (g : G) (x : openCube 1 →ᵇ E.module.hilbert.adjointable) :
    translateStar E g x = translateFamily E g x := rfl

theorem circleFamily_translate_negligible {F : E.module.hilbert.adjointable}
    {r : openCube 1 →ᵇ E.module.hilbert.adjointable} (hF : ScalarFredholm E F) (h : Radius F r)
    (g : G) :
    Negligible E.double (translateFamily E.double g (circleFamily F r) - circleFamily F r) := by
  have hd := h.circleData hF
  have hr : translateStar E g r - r ∈ (negligibleClosedIdeal E).ideal := by
    rw [translateStar_apply]
    exact (mem_negligibleIdeal E _).mpr (h.translate g)
  have hV : r * (1 - r) *
      (BoundedContinuousFunction.const (openCube 1) (E.module.translate g F) -
        BoundedContinuousFunction.const (openCube 1) F) ∈ (negligibleClosedIdeal E).ideal :=
    (mem_negligibleIdeal E _).mpr (h.absorb _ (hF.translate g))
  have es : star (BoundedContinuousFunction.const (openCube 1) (E.module.translate g F)) -
        star (BoundedContinuousFunction.const (openCube 1) F) =
      BoundedContinuousFunction.const (openCube 1) (star (E.module.translate g F - F)) := by
    refine BoundedContinuousFunction.ext fun _ => ?_
    change star (E.module.translate g F) - star F = star (E.module.translate g F - F)
    rw [star_sub]
  have hVs : r * (1 - r) *
      (star (BoundedContinuousFunction.const (openCube 1) (E.module.translate g F)) -
        star (BoundedContinuousFunction.const (openCube 1) F)) ∈
        (negligibleClosedIdeal E).ideal := by
    rw [es]
    exact (mem_negligibleIdeal E _).mpr
      (h.absorb _ (KK.Uniqueness.star_val_mem_compact E.module.hilbert (hF.translate g)))
  have hu := negligible_of_mem
    (hd.translate_upper (translateStar E g) (continuous_translateStar E g) hr hVs)
  have hl := negligible_of_mem
    (hd.translate_upper (translateStar E g) (continuous_translateStar E g) hr hV)
  have hc := negligible_of_mem (CircleData.translate_complement (translateStar E g) hr)
  simp only [translateStar_apply] at hu hl hc
  have hb : translateFamily E g (circleRoot r) = circleRoot (translateFamily E g r) :=
    circleRoot_map (translateStar E g) (continuous_translateStar E g) h.selfAdjoint
  rw [hb] at hu hl
  rw [circleFamily_translate h.selfAdjoint, circleFamily, circleFamily, matrixFamily_sub]
  exact negligible_matrixFamily E (h.translate g) hu hl hc

theorem circleFamily_family {F : E.module.hilbert.adjointable}
    {r : openCube 1 →ᵇ E.module.hilbert.adjointable} (hF : ScalarFredholm E F)
    (h : Radius F r) : ProjectionFamily E.double (circleFamily F r) := by
  have hd := h.circleData hF
  refine ProjectionFamily.of_negligible ?_ ?_ (fun g => ?_) ?_
  · have e : star (circleFamily F r) - circleFamily F r =
        matrixFamily E (star r - r)
          (star (circleRoot r * BoundedContinuousFunction.const (openCube 1) F) -
            circleRoot r * star (BoundedContinuousFunction.const (openCube 1) F))
          (star (circleRoot r * star (BoundedContinuousFunction.const (openCube 1) F)) -
            circleRoot r * BoundedContinuousFunction.const (openCube 1) F)
          (star (1 - r) - (1 - r)) := by
      rw [circleFamily, matrixFamily_star, matrixFamily_sub]
    rw [e]
    exact negligible_matrixFamily E (negligible_of_mem hd.adjoint_diagonal)
      (negligible_of_mem hd.adjoint_upper) (negligible_of_mem hd.adjoint_lower)
      (negligible_of_mem hd.adjoint_complement)
  · have e : circleFamily F r * circleFamily F r - circleFamily F r =
        matrixFamily E
          (r * r + circleRoot r * star (BoundedContinuousFunction.const (openCube 1) F) *
            (circleRoot r * BoundedContinuousFunction.const (openCube 1) F) - r)
          (r * (circleRoot r * star (BoundedContinuousFunction.const (openCube 1) F)) +
            circleRoot r * star (BoundedContinuousFunction.const (openCube 1) F) * (1 - r) -
            circleRoot r * star (BoundedContinuousFunction.const (openCube 1) F))
          (circleRoot r * BoundedContinuousFunction.const (openCube 1) F * r +
            (1 - r) * (circleRoot r * BoundedContinuousFunction.const (openCube 1) F) -
            circleRoot r * BoundedContinuousFunction.const (openCube 1) F)
          (circleRoot r * BoundedContinuousFunction.const (openCube 1) F *
            (circleRoot r * star (BoundedContinuousFunction.const (openCube 1) F)) +
            (1 - r) * (1 - r) - (1 - r)) := by
      rw [circleFamily, matrixFamily_mul, matrixFamily_sub]
    rw [e]
    exact negligible_matrixFamily E (negligible_of_mem hd.square_first)
      (negligible_of_mem hd.square_upper) (negligible_of_mem hd.square_lower)
      (negligible_of_mem hd.square_second)
  · exact circleFamily_translate_negligible hF h g
  · have e : (fun g : G => translateFamily E.double g (circleFamily F r)) = fun g =>
        circleFamily (E.module.translate g F) (translateFamily E g r) :=
      funext fun g => circleFamily_translate h.selfAdjoint g
    rw [e]
    have hb : Continuous fun g : G => circleRoot (translateFamily E g r) :=
      continuous_circleRoot h.continuous_translate
        (fun g => (h.toRadiusBounds.translate g).selfAdjoint)
        (fun g => (h.toRadiusBounds.translate g).spectrum)
    have hV : Continuous fun g : G => BoundedContinuousFunction.const (openCube 1)
        (E.module.translate g F) := by
      have hc : Continuous fun T : E.module.hilbert.adjointable =>
          BoundedContinuousFunction.const (openCube 1) T :=
        (LipschitzWith.of_dist_le_mul (K := 1) fun S T => by
          rw [NNReal.coe_one, one_mul]
          exact (BoundedContinuousFunction.dist_le dist_nonneg).mpr fun _ => le_rfl).continuous
      exact hc.comp hF.continuous
    exact continuous_matrixFamily E h.continuous_translate (hb.mul hV.star) (hb.mul hV)
      (continuous_const.sub h.continuous_translate)

theorem continuous_circleFamily {X : Type*} [TopologicalSpace X]
    (F : E.module.hilbert.adjointable) (r : X → openCube 1 →ᵇ E.module.hilbert.adjointable)
    (hc : Continuous r) (hr : ∀ x, RadiusBounds E (r x)) :
    Continuous fun x => circleFamily F (r x) := by
  have hb : Continuous fun x => circleRoot (r x) :=
    continuous_circleRoot hc (fun x => (hr x).selfAdjoint) (fun x => (hr x).spectrum)
  exact continuous_matrixFamily E hc (hb.mul continuous_const) (hb.mul continuous_const)
    (continuous_const.sub hc)

end Bost.Asymptotic
