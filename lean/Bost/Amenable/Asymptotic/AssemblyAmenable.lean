module

public import Bost.Amenable.Asymptotic.AssemblyTransposition

@[expose] public section

noncomputable section
open Set Filter Topology TopologicalSpace CategoryTheory
open scoped ZeroAtInfty unitInterval

namespace Bost.Amenable.HigsonKasparov

open Bost.Analytic Bost.KK Bost.Asymptotic Bost.Statement Bost.Criterion.Universal
  ContinuousField

universe u v

theorem exists_isIso_dual_product_amenable
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [SeparableSpace H] (A : AffineData H G)
    (hlinear : ∀ x, Continuous fun g => A.linear g x) (hcocycle : Continuous A.cocycle)
    (hproper : IsProperMap (fun z : G × Center H => (centerAction H A z.1 z.2, z.2))) :
    ∃ y : OddCycle (hilbertAlgebraObject A hlinear hcocycle) (diracCoefficient.{u,v} G),
      IsIso (oddClass (Quotient.mk (oddHomotopySetoid (dualUnit.{u,v} G)
          (hilbertAlgebraObject A hlinear hcocycle))
          (dualDiracOddCycle A hlinear hcocycle)) ≫
        KK.suspClasses (oddClass (Quotient.mk
          (oddHomotopySetoid (hilbertAlgebraObject A hlinear hcocycle)
            (diracCoefficient.{u,v} G)) y))) := by
  let K := CompactExhaustion.choice G
  have hA₀ := adapted_scaleCocycle_zero A (adaptedCompactWeight A hlinear hcocycle K)
    (adapted_adaptedCompactWeight A hlinear hcocycle K)
  exact exists_isIso_dual_product_of_linear A hlinear hcocycle hproper K
    fun α₀ hα₀ sβ₀ hsβ₀ d hd =>
      eqvGen_transposition_basicFamily.{u,v} A hlinear hcocycle
        (adaptedCompactWeight A hlinear hcocycle K) hA₀ α₀ hα₀ sβ₀ hsβ₀ d hd

end Bost.Amenable.HigsonKasparov
