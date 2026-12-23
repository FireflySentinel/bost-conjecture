module

public import Bost.Amenable.HigsonKasparovExcitedPath
public import Bost.Amenable.HigsonKasparovExcitedPathObject
public import Bost.Amenable.HigsonKasparovExcitedPathRange
public import Bost.Amenable.HigsonKasparovExcitedPathMul
public import Bost.Amenable.HigsonKasparovExcitedPathEquivariant
public import Bost.Amenable.HigsonKasparovExcitedPathEvaluation
public import Bost.Amenable.HigsonKasparovExcitedSymbolRotation
public import Bost.Amenable.HigsonKasparovTransposition
public import Bost.Amenable.HigsonKasparovCompositeCentral
public import Bost.Amenable.Asymptotic.FiberCentral
public import Bost.Amenable.Asymptotic.OrbitBaire
public import Bost.Amenable.Asymptotic.EtaUnit
public import Bost.Amenable.Asymptotic.EtaCentral

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace ContinuousLinearMap InnerProductSpace
open scoped unitInterval ZeroAtInfty BoundedContinuousFunction InnerProductSpace

namespace Bost.Amenable.HigsonKasparov

open Bost.Analytic Bost.Statement Bost.KK Bost.Asymptotic ContinuousField FockSpace
open Bost.Criterion.Universal
open Deformation (Time zeroFilter)

universe u v

local notation "T" => Set.Ici (1 : ℝ)

local instance excitedCentralOpenTime : LocallyCompactSpace OpenTime :=
  isOpen_Ioo.locallyCompactSpace

local instance excitedCentralDiracBase : LocallyCompactSpace DiracBase.{u} :=
  Homeomorph.ulift.isClosedEmbedding.locallyCompactSpace

local instance excitedCentralCube : LocallyCompactSpace (openCube 1) :=
  isOpen_openCube_one.locallyCompactSpace

local instance excitedCentralBaseCStar : Fact (IsCStar ℂ C₀(DiracBase.{u}, ℂ)) :=
  ⟨Bost.KK.Suspension.isCStar_c0 (Bost.Criterion.Haar.scalar_isCStar ℂ)⟩

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [SeparableSpace H] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

variable {I₀ : Type*} [Preorder I₀] [IsDirectedOrder I₀] [Nonempty I₀] {F : I₀ → Type*}
  [∀ i, NonUnitalCStarAlgebra (F i)]
  (τ : ∀ i, F i →⋆ₙₐ[ℂ] Sections (HilbertAlgebra H) (OperatorFiber H))
  (hc : ∀ i x t s, IsCompactOperator ((τ i x).2 t s)) (hτ : IsBasicFamily τ)
  (A : AffineData H G) (hlinear : ∀ x, Continuous fun g => A.linear g x)
  (hcocycle : Continuous A.cocycle) (h₀ : ∀ g, A.cocycle g = 0)
  (h : CompactWeight H)
  (equivariant : ∀ g i x, ∃ j y,
    hilbertAlgebraAction A g (diracSections τ hc i x).1 = (diracSections τ hc j y).1 ∧
    Tendsto (fun t => ‖fiberAction A t g ((diracSections τ hc i x).2 t) -
      (diracSections τ hc j y).2 t‖) zeroFilter (𝓝 0))

local instance excitedCentralCompacts {G : Type v} [Group G] [TopologicalSpace G]
    {C : Obj.{u} ℂ G} (E : HilbertObj C) : NonUnitalCStarAlgebra E.compacts.alg.carrier :=
  GAlgebra.toNonUnitalCStarAlgebra E.compacts.alg

private theorem exists_centralMorphism_of_section {A₀ : Type*} [NonUnitalCStarAlgebra A₀]
    [SecondCountableTopology A₀] {B : Obj.{u} ℂ G} (P : HilbertObj B)
    (F : A₀ → P.module.hilbert.adjointable) (hcont : Continuous F)
    (hsc : ∀ a, Continuous fun g : G => multiplierAction P.module g (F a))
    (hmul : ∀ a b, F (a * b) - F a * F b ∈ range P.compactsInclusion)
    (hadd : ∀ a b, F (a + b) = F a + F b) (hsmul : ∀ (c : ℂ) a, F (c • a) = c • F a)
    (hstar : ∀ a, F (star a) = star (F a)) (αA : IsometricAction ℂ G A₀)
    (hsg : ∀ g a, multiplierAction P.module g (F a) - F (αA g a) ∈ range P.compactsInclusion) :
    ∃ (φ : AsymptoticMorphism (suspensionAction αA 1) P.compacts.alg.action)
      (w : QuasicentralUnit P.compacts.alg.action P.compactsInclusion (range F)),
      IsCentralMorphism P.compactsInclusion w.unit F φ := by
  obtain ⟨w⟩ := P.exists_quasicentralUnit (range F) (isSeparable_range hcont) (by
    rintro _ ⟨a, rfl⟩
    exact hsc a)
  obtain ⟨φ, hφ⟩ := P.exists_centralAsymptoticMorphism F hsc hmul
    (fun a b => ⟨0, (map_zero P.compactsInclusion).trans (sub_eq_zero.mpr (hadd a b)).symm⟩)
    (fun c a => ⟨0, (map_zero P.compactsInclusion).trans (sub_eq_zero.mpr (hsmul c a)).symm⟩)
    (fun a => ⟨0, (map_zero P.compactsInclusion).trans (sub_eq_zero.mpr (hstar a)).symm⟩)
    αA hsg w
  exact ⟨φ, w, hφ⟩

include hτ equivariant h₀ in
theorem exists_linearPathMorphism (hA : h.Adapted A) :
    ∃ (φ : AsymptoticMorphism
        (suspensionAction (suspensionAction (dualUnit.{u,v} G).alg.action 1) 1)
        (linearPathObj.{u,v} A hlinear hcocycle).compacts.alg.action)
      (w : QuasicentralUnit (linearPathObj.{u,v} A hlinear hcocycle).compacts.alg.action
        (linearPathObj.{u,v} A hlinear hcocycle).compactsInclusion
        (range (linearPathSection A hlinear hcocycle h))),
      IsCentralMorphism (linearPathObj.{u,v} A hlinear hcocycle).compactsInclusion w.unit
        (linearPathSection A hlinear hcocycle h) φ := by
  let P := linearPathObj.{u,v} A hlinear hcocycle
  have : Fact (IsCStar ℂ (diracCoefficient.{u,v} G).path.alg.carrier) :=
    ⟨(diracCoefficient.{u,v} G).path.admissible.2.1⟩
  let : CStarAlgebra P.module.hilbert.adjointable :=
    Bost.Analytic.HilbertModule.complexAdjointable _
  have : P.compacts.alg.action.StronglyContinuous := P.compacts.continuous
  have : SeparableSpace P.compacts.alg.carrier := P.compacts.admissible.2.2
  have hsub (g : G) (a : C₀(openCube 1, ULift.{u} ℂ)) :
      multiplierAction P.module g (linearPathSection A hlinear hcocycle h a) -
        linearPathSection A hlinear hcocycle h a ∈ range P.compactsInclusion :=
    linearPathSection_equivariant τ hc hτ A hlinear hcocycle h₀ h equivariant hA g a
  have hsc (a : C₀(openCube 1, ULift.{u} ℂ)) :
      Continuous fun g : G =>
        multiplierAction P.module g (linearPathSection A hlinear hcocycle h a) :=
    continuous_multiplierAction_of_sub_mem P _ fun g => hsub g a
  have hadd (a b : C₀(openCube 1, ULift.{u} ℂ)) :
      linearPathSection A hlinear hcocycle h (a + b) =
        linearPathSection A hlinear hcocycle h a + linearPathSection A hlinear hcocycle h b :=
    (congrArg (excitedPathOperator h) (map_add innerSymbol a b)).trans
      (excitedPathOperator_add h _ _)
  have hsmul (c : ℂ) (a : C₀(openCube 1, ULift.{u} ℂ)) :
      linearPathSection A hlinear hcocycle h (c • a) =
        c • linearPathSection A hlinear hcocycle h a :=
    (congrArg (excitedPathOperator h) (map_smul innerSymbol c a)).trans
      (excitedPathOperator_smul h c _)
  have hstar (a : C₀(openCube 1, ULift.{u} ℂ)) :
      linearPathSection A hlinear hcocycle h (star a) =
        star (linearPathSection A hlinear hcocycle h a) :=
    (congrArg (excitedPathOperator h) (map_star innerSymbol a)).trans
      (excitedPathOperator_star h _)
  have hcont : Continuous (linearPathSection.{u,v} A hlinear hcocycle h) := by
    refine (LipschitzWith.of_dist_le_mul (K := 2) fun a b => ?_).continuous
    have e : linearPathSection A hlinear hcocycle h a - linearPathSection A hlinear hcocycle h b =
        linearPathSection A hlinear hcocycle h (a - b) := by
      rw [sub_eq_iff_eq_add, ← hadd, sub_add_cancel]
    rw [dist_eq_norm, dist_eq_norm, e]
    exact (norm_excitedPathOperator_le h _).trans
      (mul_le_mul_of_nonneg_left (NonUnitalStarAlgHom.norm_apply_le innerSymbol (a - b))
        zero_le_two)
  have : SecondCountableTopology C₀(openCube 1, ULift.{u} ℂ) :=
    Bost.KK.Suspension.secondCountableTopology_c0
  refine exists_centralMorphism_of_section P (linearPathSection A hlinear hcocycle h) hcont hsc
    (linearPathSection_mul τ hc hτ A hlinear hcocycle h equivariant) hadd hsmul hstar
    (suspensionAction (dualUnit.{u,v} G).alg.action 1) fun g a => ?_
  have e : suspensionAction (dualUnit.{u,v} G).alg.action 1 g a = a :=
    ZeroAtInftyContinuousMap.ext fun _ => rfl
  exact Set.mem_of_eq_of_mem (congrArg
    (fun b => multiplierAction P.module g (linearPathSection A hlinear hcocycle h a) -
      linearPathSection A hlinear hcocycle h b) e) (hsub g a)

end Bost.Amenable.HigsonKasparov
