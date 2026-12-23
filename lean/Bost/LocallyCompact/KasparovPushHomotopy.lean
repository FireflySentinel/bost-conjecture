module

public import Bost.LocallyCompact.KasparovPushCycle
public import Bost.LocallyCompact.KasparovPushEvaluation
public import Bost.KK.Group.Section

@[expose] public noncomputable section
open Set Topology TopologicalSpace Filter
open scoped Classical

namespace Bost.Analytic.CoefficientIdeal

open KK Statement

universe u v w


variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G]
  {B C : Type u}
  [NonUnitalNormedRing B] [NormedSpace 𝕜 B] [StarRing B] [CStarRing B]
  [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B]
  [NonUnitalNormedRing C] [NormedSpace 𝕜 C] [StarRing C] [CStarRing C]
  [StarModule 𝕜 C] [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C] [CompleteSpace C]
  {β : IsometricAction 𝕜 G B} {γ : IsometricAction 𝕜 G C}
  (f : B →⋆ₙₐ[𝕜] C)


open scoped unitInterval

variable [SeparableSpace B] [Fact (IsCStar 𝕜 B)] [Fact (IsCStar 𝕜 C)] [γ.PreservesStar]
  [TopologicalSpace G] [γ.StronglyContinuous]
  (he : ∀ g b, f (β g b) = γ g (f b))
  {A : Type u} [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [StarRing A] [CStarRing A]
  {α : IsometricAction 𝕜 G A}
  {x x' : ContinuousKasparovCycle.{v,0,u,u,u} α β}
  {y y' : ContinuousKasparovCycle.{v,0,u,u,u} α γ}
  (w : KasparovCycle.PushWitness x.toKasparovCycle f y.toKasparovCycle)
  (w' : KasparovCycle.PushWitness x'.toKasparovCycle f y'.toKasparovCycle)

include he w w' in
omit [γ.StronglyContinuous] [CStarRing A] in
theorem homotopy (P : ContinuousKasparovHomotopy x x') :
    Nonempty (ContinuousKasparovHomotopy y y') := by
  have : SecondCountableTopology B := UniformSpace.secondCountable_of_separable B
  have : Fact (IsCStar 𝕜 C(I,B)) := ⟨RealCStar.isCStar_continuousMap I Fact.out⟩
  have : Fact (IsCStar 𝕜 C(I,C)) := ⟨RealCStar.isCStar_continuousMap I Fact.out⟩
  have := KK.Group.stronglyContinuous_sectionAction y
  have he' : ∀ g b, alongPath f (sectionAction (J := I) β g b) =
      sectionAction (J := I) γ g (alongPath f b) := fun g b => ContinuousMap.ext fun t => he g (b t)
  let z := continuousPush (alongPath f) he' P.pathCycle
  let W : KasparovCycle.PushWitness P.pathCycle.toKasparovCycle (alongPath f) z.toKasparovCycle :=
    witness (alongPath f) he' P.pathCycle.toKasparovCycle
  exact ⟨z, Evaluation.evaluation f P.start w W, Evaluation.evaluation f P.finish w' W⟩

omit [CStarRing A] in
include he w w' in
theorem congr (h : Quotient.mk (continuousKasparovHomotopySetoid α β) x = Quotient.mk _ x') :
    Quotient.mk (continuousKasparovHomotopySetoid α γ) y = Quotient.mk _ y' := by
  have hh : Relation.EqvGen (fun a b : ContinuousKasparovCycle α β =>
      Nonempty (ContinuousKasparovHomotopy a b)) x x' := Quotient.exact h
  clear h
  induction hh generalizing y y' with
  | refl x => exact Quotient.sound (Relation.EqvGen.rel _ _
      (homotopy f he w w' (KK.Group.constantHomotopy x)))
  | rel x x' p => exact Quotient.sound (Relation.EqvGen.rel _ _ (homotopy f he w w' p.some))
  | symm _ _ _ ih => exact (ih w' w).symm
  | trans x x₀ x' _ _ ih₁ ih₂ =>
    let y₀ := continuousPush f he x₀
    let w₀ : KasparovCycle.PushWitness x₀.toKasparovCycle f y₀.toKasparovCycle :=
      witness f he x₀.toKasparovCycle
    exact (ih₁ w w₀).trans (ih₂ w₀ w')

end Bost.Analytic.CoefficientIdeal
