module

public import Bost.Criterion.GammaLift.PointSection
public import Bost.Criterion.Gamma.DescentCycle
public import Bost.Criterion.Gamma.DescentEssential
public import Bost.Criterion.Gamma.TensorMorHom
public import Bost.KK.Excision.Essential

@[expose] public noncomputable section

open Set Filter Topology MeasureTheory MeasureTheory.Measure ContinuousLinearMap CategoryTheory
open scoped ENNReal NNReal InnerProductSpace ZeroAtInfty MultiplierAlgebra

namespace Bost.Criterion.GammaLift

open KK KK.External Analytic Statement LocallyCompact Haar TopSide Criterion.Haar
  Criterion.Haar.Top Criterion.Gamma Criterion.Gamma.Regular

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ]
  {S : Type (max u v)} [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
  [SecondCountableTopology S] [MulAction G S] [ContinuousSMul G S] [ProperSMul G S]
  {L : CocompactSubspace G S} (c : Cutoff μ L)

local notation "D" => spaceObj (G := G) ℂ L

attribute [local irreducible] OAI.WeakPureInfiniteness.spatialAmbientCStar

def pointCycle : (spaceObj.{max u v,v} (G := G) ℂ L).Cycle (spaceObj.{max u v,v} (G := G) ℂ L) :=
  (descentCycle.{u,v} μ D L (pointCentral.{u,v} (G := G))).homPullback (pointSection.{u,v} μ c).toHom
    (pointSection.{u,v} μ c).norm_le (pointSection.{u,v} μ c).equivariant

theorem pointCycle_representation (h : C₀(L, ℂ)) (y : Regular.Space μ D) :
    (show Regular.Space μ D from (pointCycle.{u,v} μ c).representation h y) =
      multiplyOp μ D ((pointCentral.{u,v} (G := G) (L := L)).hom h)
        (leftOp μ D (pointProjection.{u,v} μ c) y) := by
  refine Eq.trans ?_ (descentCycle_elementary.{u,v} μ D L (pointCentral.{u,v} (G := G)) h
    (pointElement.{u,v} μ c) y)
  exact congrArg (fun z => (show Regular.Space μ D from
    (descentCycle.{u,v} μ D L (pointCentral.{u,v} (G := G))).representation z y))
    (pointSection_apply.{u,v} μ c h)

theorem multiplyOp_pointCentral (h d : C₀(L, ℂ)) :
    multiplyOp μ D ((pointCentral.{u,v} (G := G) (L := L)).hom h) (pointVector.{u,v} c d) =
      pointVector.{u,v} c (h * d) :=
  multiplyOp_pointVector c _ h (fun a => pointCentral_apply h a) d

def pointMap : (spaceObj (G := G) ℂ L).alg.carrier →L[ℂ]
    (spaceObj (G := G) ℂ L).alg.carrier →L[ℂ] Regular.Space μ D :=
  (ContinuousLinearMap.compL ℂ C₀(L, ℂ) C₀(L, ℂ) (Regular.Space μ D)
    (pointVectorCLM.{u,v} c (μ := μ))).comp (ContinuousLinearMap.mul ℂ C₀(L, ℂ))

def pointComparison : PushComparison (selfCycle (EquivHom.id (spaceObj.{max u v,v} (G := G) ℂ L)))
    (pointCycle.{u,v} μ c) (EquivHom.id (spaceObj.{max u v,v} (G := G) ℂ L)) where
  T := pointMap.{u,v} μ c
  inner x y b b' := by
    change pair μ D (pointVector.{u,v} c ((show C₀(L, ℂ) from x) * (show C₀(L, ℂ) from b)))
        (pointVector.{u,v} c ((show C₀(L, ℂ) from y) * (show C₀(L, ℂ) from b'))) =
      (show C₀(L, ℂ) from star (show C₀(L, ℂ) from b) *
        (star (show C₀(L, ℂ) from x) * (show C₀(L, ℂ) from y) * (show C₀(L, ℂ) from b')))
    rw [pair_pointVector]
    have key : ∀ x y b b' : C₀(L, ℂ), star (x * b) * (y * b') = star b * (star x * y * b') :=
      fun x y b b' => by
        ext t
        simp only [ZeroAtInftyContinuousMap.mul_apply, ZeroAtInftyContinuousMap.star_apply,
          star_mul']
        ring
    exact key x y b b'
  rep a x b := by
    change (show Regular.Space μ D from (pointCycle.{u,v} μ c).representation a
        (pointVector.{u,v} c ((show C₀(L, ℂ) from x) * (show C₀(L, ℂ) from b)))) =
      pointVector.{u,v} c ((show C₀(L, ℂ) from a) * (show C₀(L, ℂ) from x) *
        (show C₀(L, ℂ) from b))
    refine (pointCycle_representation.{u,v} μ c a _).trans ?_
    rw [leftOp_pointVector.{u,v}]
    exact (multiplyOp_pointCentral.{u,v} μ c a _).trans
      (congrArg (pointVector.{u,v} c) (mul_assoc (G := C₀(L, ℂ)) _ _ _).symm)
  grading x b := rfl
  act k x b := by
    change actCLM μ D k (pointVector.{u,v} c ((show C₀(L, ℂ) from x) * (show C₀(L, ℂ) from b))) =
      pointVector.{u,v} c
        ((show C₀(L, ℂ) from zeroAtInftyAction (𝕜 := ℂ) (G := G) (X := L) (A := ℂ) k x) *
          (show C₀(L, ℂ) from zeroAtInftyAction (𝕜 := ℂ) (G := G) (X := L) (A := ℂ) k b))
    rw [act_pointVector]
    exact congrArg (pointVector.{u,v} c) (map_mul
      ((zeroAtInftyAction (𝕜 := ℂ) (G := G) (X := L) (A := ℂ)).toMonoidHom k) _ _)
  operator x b := by
    change (0 : Regular.Space μ D) =
      pointVector.{u,v} c ((0 : C₀(L, ℂ)) * (show C₀(L, ℂ) from b))
    rw [zero_mul]
    exact (map_zero (pointVectorCLM.{u,v} c (μ := μ))).symm
  rep_mem a y := by
    obtain ⟨d, hd⟩ := leftOp_mem_range.{u,v} μ c y
    change (show Regular.Space μ D from (pointCycle.{u,v} μ c).representation a y) ∈
      closure (Submodule.span ℂ (Set.range fun p : C₀(L, ℂ) × C₀(L, ℂ) =>
        pointVector.{u,v} c (p.1 * p.2)) : Set (Regular.Space μ D))
    have h : (show Regular.Space μ D from (pointCycle.{u,v} μ c).representation a y) =
        pointVector.{u,v} c ((show C₀(L, ℂ) from a) * d) := by
      refine (pointCycle_representation.{u,v} μ c a y).trans ?_
      rw [← hd]
      exact multiplyOp_pointCentral.{u,v} μ c a d
    refine subset_closure (Submodule.subset_span ?_)
    exact ⟨((show C₀(L, ℂ) from a), d), h.symm⟩

omit [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G] [ProperSMul G S] in
theorem essential_self_id :
    Essential (selfCycle (EquivHom.id (spaceObj.{max u v,v} (G := G) ℂ L))) := by
  intro x
  have h := RealCStar.mem_closure_span_mul_star_rclike (D).admissible.2.1
    (show (D).alg.carrier from x)
  refine closure_mono (Submodule.span_mono ?_) h
  rintro _ ⟨⟨a, b⟩, rfl⟩
  exact ⟨(a, (show (D).alg.carrier from star (show C₀(L, ℂ) from b))), rfl⟩

theorem tensorMor_pointUnit_descent :
    (rightUnit (spaceObj.{max u v,v} (G := G) ℂ L)).inv ≫ tensorMor (ofHom (pointUnit.{u,v} μ c)) D ≫
      cls (descentCycle.{u,v} μ D L (pointCentral.{u,v} (G := G))) = 𝟙 D := by
  have h' : ofHom (pointSection.{u,v} μ c) ≫
      cls (descentCycle.{u,v} μ D L (pointCentral.{u,v} (G := G))) =
      cls (pointCycle.{u,v} μ c) :=
    ofHom_comp_cls_pullback (pointSection.{u,v} μ c)
      (descentCycle.{u,v} μ D L (pointCentral.{u,v} (G := G)))
      (star_zero _) (essential_descentCycle.{u,v} μ D L (pointCentral.{u,v} (G := G)))
  rw [← Category.assoc, rightUnit_inv_tensorMor, show ofHom (elementSection D (pointUnit.{u,v} μ c)) =
      ofHom (pointSection.{u,v} μ c) from rfl, h',
    Excision.cls_eq_of_comparison (selfCycle (EquivHom.id D)) (pointCycle.{u,v} μ c)
      (pointComparison.{u,v} μ c) essential_self_id.{u,v} (star_zero _) (star_zero _)
      (fun a => (zero_mul _).trans (mul_zero _).symm), ← ofHom_eq_cls_selfCycle, ofHom_id]

end Bost.Criterion.GammaLift
