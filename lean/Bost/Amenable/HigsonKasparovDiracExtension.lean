module

public import Bost.Amenable.HigsonKasparovDiracEtaTheorem
public import Bost.Amenable.HigsonKasparovDiracNondegenerate
public import Bost.Amenable.HigsonKasparovExtensionLift
public import Bost.Amenable.HigsonKasparovNuclear

@[expose] public section

open Filter Topology TopologicalSpace OAI.WeakPureInfiniteness OAI.Pureness
open scoped CStarAlgebra ZeroAtInfty

namespace Bost.Amenable.HigsonKasparov.ProperExtension

open Bost.Analytic Bost.Asymptotic Bost.Statement

universe u v w

variable {H : Type u} {G : Type v} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [SeparableSpace H] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [LocallyCompactSpace G] (A : AffineData H G)
  (hlinear : ∀ x, Continuous fun g => A.linear g x) (hcocycle : Continuous A.cocycle)
  (hproper : IsProperMap (fun z : G × Center H => (centerAction H A z.1 z.2, z.2)))

include hproper in
theorem exists_hilbertDiracCycle (D : Bost.KK.Obj.{u} ℂ G)
    (hD : ∀ (g : G) (b : D.alg.carrier), D.alg.action g b = b) (E : HilbertObj D)
    {F : Type w} [NonUnitalCStarAlgebra F] (β : IsometricAction ℂ G F)
    (q : F →⋆ₙₐ[ℂ] HilbertAlgebra H) (hqs : Function.Surjective q)
    (hq : ∀ g f, q (β g f) = hilbertAlgebraAction A g (q f))
    (ρ : F →⋆ₙₐ[ℂ] E.module.NormContinuousEndomorphismAlgebra)
    (hρ : ∀ g f, ρ (β g f) = E.module.normContinuousEndomorphismAction g (ρ f))
    (hk : ∀ f, q f = 0 → ρ f ∈ compactPart E.module) :
    Nonempty (OddCycle (hilbertAlgebraObject A hlinear hcocycle) D) := by
  let := CStarAlgebra.spectralOrder (HilbertAlgebra H)
  let := CStarAlgebra.spectralOrderedRing (HilbertAlgebra H)
  let := CStarAlgebra.spectralOrder F
  let := CStarAlgebra.spectralOrderedRing F
  obtain ⟨σ, hσ, hn, hs⟩ := Lifting.hilbertAlgebra_completelyPositive_section H q hqs
  obtain ⟨hstar, hgram⟩ := completelyPositive_gram σ hσ
  let P := hilbertAlgebraProperSupported A hlinear hcocycle hproper
  exact exists_diracCycle P D hD E
    (liftOfSection (P := P) β q hq ρ hρ hk σ hstar hgram hn hs)

include hproper in
theorem exists_hilbertDirac_eta [T2Space G] (D : Bost.KK.Obj.{u} ℂ G)
    (hD : ∀ (g : G) (b : D.alg.carrier), D.alg.action g b = b) (E : HilbertObj D)
    {F : Type w} [NonUnitalCStarAlgebra F] (β : IsometricAction ℂ G F)
    (q : F →⋆ₙₐ[ℂ] HilbertAlgebra H) (hqs : Function.Surjective q)
    (hq : ∀ g f, q (β g f) = hilbertAlgebraAction A g (q f))
    (ρ : F →⋆ₙₐ[ℂ] E.module.NormContinuousEndomorphismAlgebra)
    (hρ : ∀ g f, ρ (β g f) = E.module.normContinuousEndomorphismAction g (ρ f))
    (hk : ∀ f, q f = 0 → ρ f ∈ compactPart E.module) :
    ∃ (c : OddCycle (hilbertAlgebraObject A hlinear hcocycle) D)
      (σ : HilbertAlgebra H →L[ℂ] F), star c.operator = c.operator ∧ (∀ a, q (σ a) = a) ∧
      Dense (Submodule.span ℂ (Set.range fun p : HilbertAlgebra H × c.target.module.hilbert.V =>
        (c.representation p.1).val p.2) : Set c.target.module.hilbert.V) ∧
      ∀ (α : AsymptoticMorphism (suspensionAction (hilbertAlgebraAction A) 1)
          E.compacts.alg.action)
        (z : QuasicentralUnit E.compacts.alg.action E.compactsInclusion
          (Set.range fun a => E.module.normContinuousEndomorphism (ρ (σ a)))),
        (∀ (f : C₀(openCube 1, ℂ)) (a : HilbertAlgebra H), Tendsto (fun t =>
          E.compactsInclusion (α.map t (scalarCoefficientSection f a)) -
            cfc (extendZero cubeCoordinate f) (E.compactsInclusion (z.unit t)) *
              E.module.normContinuousEndomorphism (ρ (σ a))) atTop (𝓝 0)) →
        oddEta (hilbertAlgebraObject A hlinear hcocycle) D
            (Quotient.mk (oddHomotopySetoid (hilbertAlgebraObject A hlinear hcocycle) D) c) =
          Quotient.mk
            (moduleHomotopySetoid (hilbertAlgebraObject A hlinear hcocycle).susp D) ⟨E, α⟩ := by
  let := CStarAlgebra.spectralOrder (HilbertAlgebra H)
  let := CStarAlgebra.spectralOrderedRing (HilbertAlgebra H)
  let := CStarAlgebra.spectralOrder F
  let := CStarAlgebra.spectralOrderedRing F
  obtain ⟨σ, hσ, hn, hs⟩ := Lifting.hilbertAlgebra_completelyPositive_section H q hqs
  obtain ⟨hstar, hgram⟩ := completelyPositive_gram σ hσ
  let P := hilbertAlgebraProperSupported A hlinear hcocycle hproper
  let τ : ExtensionLift P E.module :=
    liftOfSection (P := P) β q hq ρ hρ hk σ hstar hgram hn hs
  have : SeparableSpace P.obj.alg.carrier := P.obj.admissible.2.2
  obtain ⟨L, hF, hL⟩ := exists_crossedLift τ hD
  obtain ⟨v, hsa, hvn, ht⟩ := exists_frame P.obj.alg.carrier
  exact ⟨diracCycle L hD ⟨v, hsa, hvn, ht⟩ hF τ hL, σ,
    diracOperator_selfAdjoint L hD ⟨v, hsa, hvn, ht⟩ hF, hs,
    dense_diracRepresentation L hD ⟨v, hsa, hvn, ht⟩ hF, fun α z hα =>
    oddEta_diracCycle L hD ⟨v, hsa, hvn, ht⟩ hF τ hL α z hα⟩

end Bost.Amenable.HigsonKasparov.ProperExtension
