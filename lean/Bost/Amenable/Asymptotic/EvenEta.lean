module

public import Bost.Amenable.Asymptotic.EvenLift
public import Bost.Amenable.Asymptotic.QuasicentralExistence
public import Bost.Amenable.Asymptotic.Extension
public import Bost.Amenable.Asymptotic.SuspensionMorphism
public import Bost.KK.SuspensionAlgebra

@[expose] public section

noncomputable section
open Set Filter Topology TopologicalSpace
open scoped ZeroAtInfty

namespace Bost.Asymptotic

open Analytic Statement

variable {G J M A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [NonUnitalCStarAlgebra J]
  [SeparableSpace J] [CStarAlgebra M] [NonUnitalCStarAlgebra A] [SeparableSpace A]

theorem exists_evenAsymptoticMorphism (αJ : IsometricAction ℂ G J) [αJ.StronglyContinuous]
    (αM : IsometricAction ℂ G M) [αM.PreservesStar] (ι : J →⋆ₙₐ[ℂ] M)
    (hι : Function.Injective ι) (hideal : ∀ (m : M) (k : J), ∃ k' : J, ι k' = m * ι k)
    (hιg : ∀ g k, ι (αJ g k) = αM g (ι k)) (αA : IsometricAction ℂ G A) [αA.StronglyContinuous]
    [αA.PreservesStar] (π : A →⋆ₙₐ[ℂ] M) (hπg : ∀ g a, αM g (π a) = π (αA g a)) (F : M)
    (hiso : ∀ a, π a * (star F * F - 1) ∈ range ι)
    (hcoiso : ∀ a, π a * (F * star F - 1) ∈ range ι)
    (htr : ∀ g a, π a * (αM g F - F) ∈ range ι) (hcomm : ∀ a, π a * F - F * π a ∈ range ι)
    (hcont : ∀ a, Continuous fun g : G => π a * (αM g F - F)) :
    ∃ (s : Susp 1 A → M) (w : QuasicentralUnit αJ ι (range π ∪ range s))
      (φ : AsymptoticMorphism (suspensionAction (suspensionAction αA 1) 1) αJ),
      (∀ x y, s (x * y) - s x * s y ∈ range ι) ∧
      (∀ x y, s (x + y) - (s x + s y) ∈ range ι) ∧
      (∀ (c : ℂ) x, s (c • x) - c • s x ∈ range ι) ∧
      (∀ x, s (star x) - star (s x) ∈ range ι) ∧
      (∀ a, s (scalarCoefficientSection circleGenerator a) - (F - 1) * π a ∈ range ι) ∧
      ∀ (f : C₀(openCube 1, ℂ)) (x : Susp 1 A), Tendsto (fun t =>
        ι (φ.map t (scalarCoefficientSection f x)) -
          cfc (extendZero cubeCoordinate f) (ι (w.unit t)) * s x) atTop (𝓝 0) := by
  obtain ⟨s, hsc, hmul, hadd, hsmul, hstar, hequiv, hgen⟩ := exists_evenLift αM ι hι hideal
    (fun g k => ⟨αJ g k, hιg g k⟩) αA π hπg F hiso hcoiso htr hcomm hcont
  have : SecondCountableTopology A := UniformSpace.secondCountable_of_separable A
  have : SecondCountableTopology (Susp 1 A) := Bost.KK.Suspension.secondCountableTopology_c0
  have hπc : Continuous π := AddMonoidHomClass.continuous_of_bound π 1 fun x =>
    (NonUnitalStarAlgHom.norm_apply_le π x).trans_eq (one_mul _).symm
  have hS : IsSeparable (range π ∪ range s) :=
    (isSeparable_range hπc).union (isSeparable_range_of_mod_ideal ι hι hideal s hmul hadd hsmul
      hstar)
  have hSc (m : M) (hm : m ∈ range π ∪ range s) : Continuous fun g : G => αM g m := by
    rcases hm with ⟨a, rfl⟩ | ⟨x, rfl⟩
    · simp only [hπg]
      exact hπc.comp (IsometricAction.StronglyContinuous.continuous_orbit (α := αA) a)
    · exact hsc x
  obtain ⟨w⟩ := exists_quasicentralUnit αJ αM ι hι hideal hιg _ hS hSc
  obtain ⟨φ, hφ⟩ := exists_centralAsymptoticMorphism αJ αM ι hι hideal hιg s hsc hmul hadd hsmul
    hstar (suspensionAction αA 1) hequiv (w.restrict subset_union_right)
  exact ⟨s, w, φ, hmul, hadd, hsmul, hstar, hgen, hφ⟩

end Bost.Asymptotic
