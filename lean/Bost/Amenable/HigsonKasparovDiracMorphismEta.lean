module

public import Bost.Amenable.HigsonKasparovDiracComposite
public import Bost.Amenable.HigsonKasparovDiracData
public import Bost.Amenable.HigsonKasparovMollifiedOperator
public import Bost.Amenable.HigsonKasparovChangeSection

@[expose] public section

noncomputable section
open Set Filter Topology TopologicalSpace MeasureTheory
open scoped CStarAlgebra ZeroAtInfty

namespace Bost.Amenable.HigsonKasparov

open ContinuousField FockSpace Bost.Analytic Bost.Asymptotic Bost.KK ProperExtension
  Bost.Statement OAI.Pureness
open Deformation (Time zeroFilter)

universe u v w

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [SeparableSpace H] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
  (A : AffineData H G) (hlinear : ∀ x, Continuous fun g => A.linear g x)
  (hcocycle : Continuous A.cocycle)
  (hproper : IsProperMap (fun z : G × Center H => (centerAction H A z.1 z.2, z.2)))
  {I : Type*} [Preorder I] [IsDirectedOrder I] [Nonempty I] {F : I → Type w}
  [∀ i, NonUnitalCStarAlgebra (F i)]
  (σ : ∀ i, F i →⋆ₙₐ[ℂ] Sections (HilbertAlgebra H) (OperatorFiber H))
  (hc : ∀ i x t s, IsCompactOperator ((σ i x).2 t s)) (hσ : IsBasicFamily σ)
  (hmotion : ∀ (g : G) i x, ∃ j y,
    hilbertAlgebraAction A g (diracSections σ hc i x).1 = (diracSections σ hc j y).1 ∧
    Tendsto (fun t => ‖fiberAction A t g ((diracSections σ hc i x).2 t) -
      (diracSections σ hc j y).2 t‖) zeroFilter (𝓝 0))

include hproper hmotion in
theorem exists_continuous_dirac_eta :
    ∃ y : OddCycle (hilbertAlgebraObject A hlinear hcocycle) (diracCoefficient.{u,v} G),
      y.operator ∈ contElems (multiplierAction y.target.module) ∧ star y.operator = y.operator ∧
      Dense (Submodule.span ℂ (range fun p : HilbertAlgebra H × y.target.module.hilbert.V =>
        (y.representation p.1).val p.2) : Set y.target.module.hilbert.V) ∧
      ∀ α, IsDiracMorphism A hlinear hcocycle σ hc hσ α →
        oddEta (hilbertAlgebraObject A hlinear hcocycle) (diracCoefficient.{u,v} G)
            (Quotient.mk (oddHomotopySetoid (hilbertAlgebraObject A hlinear hcocycle)
              (diracCoefficient.{u,v} G)) y) =
          Quotient.mk (moduleHomotopySetoid (hilbertAlgebraObject A hlinear hcocycle).susp
              (diracCoefficient.{u,v} G))
            ⟨diracBottTarget A hlinear hcocycle, α⟩ := by
  have : BaireSpace G := inferInstance
  let E : HilbertObj (diracCoefficient.{u,v} G) := diracBottTarget A hlinear hcocycle
  let ρ := extensionRepresentation A hlinear hcocycle σ hc hσ hmotion
  obtain ⟨c, s, hs, hqs, hdense, hη⟩ := ProperExtension.exists_hilbertDirac_eta A hlinear hcocycle hproper
    (diracCoefficient.{u,v} G) diracCoefficient_trivial E
    (diracExtensionAction A hlinear hcocycle σ hc hσ hmotion) (diracQuotient σ hc hσ)
    (diracQuotient_surjective σ hc hσ)
    (diracQuotient_equivariant A hlinear hcocycle σ hc hσ hmotion)
    ρ (extensionRepresentation_equivariant A hlinear hcocycle σ hc hσ hmotion)
    (extensionRepresentation_compact A hlinear hcocycle σ hc hσ hmotion)
  let : MeasurableSpace G := borel G
  have : BorelSpace G := ⟨rfl⟩
  let μ : Measure G := Measure.haar
  obtain ⟨h, hhc, hhs, h0, -, h1⟩ := exists_mollifier μ
    (U := univ) univ_mem
  let P := mollified μ c hs h hhc hhs h0 h1
  have hK := mollified_compact μ c hs h hhc hhs h0 h1
  have hP : Continuous fun g : G => multiplierAction c.target.module g P :=
    continuous_translate_mollified μ c hs h hhc hhs h0 h1
  have hP' : star P = P := mollified_selfAdjoint μ c hs h hhc hhs h0 h1
  refine ⟨perturbCycle c P hs hP' hK hP, hP, hP', hdense, fun α hα => ?_⟩
  refine (oddEta_perturbCycle c P hs hP' hK hP).trans ?_
  obtain ⟨q, hq, w, hw⟩ := hα
  have hk (a : HilbertAlgebra H) :
      (diracBottOperator A hlinear hcocycle σ hc hσ (q a) -
        E.module.normContinuousEndomorphism (ρ (s a))).val ∈
          E.module.hilbert.compactOperators := by
    have h2 : diracQuotient σ hc hσ (q a - s a) = 0 := by
      rw [map_sub, hq, hqs, sub_self]
    have h3 := (ProperExtension.mem_compactPart _ _).mp
      (extensionRepresentation_compact A hlinear hcocycle σ hc hσ hmotion _ h2)
    rw [map_sub ρ] at h3
    exact h3
  exact hη α (changeCentralUnit E _ _ w hk) fun f a =>
    tendsto_change_section E _ _ hk w f a _ (hw f a)

end Bost.Amenable.HigsonKasparov
