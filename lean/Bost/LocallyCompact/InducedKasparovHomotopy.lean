module

public import Bost.Analytic.KasparovCoefficientEquiv
public import Bost.LocallyCompact.InducedKasparovCycle
public import Bost.LocallyCompact.InducedPathSections

@[expose] public section

noncomputable section
open scoped ZeroAtInfty unitInterval

namespace Bost.Analytic


variable {𝕜 G X A B : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulAction G X] [TopologicalSpace X] [DiscreteTopology X] [ContinuousSMul G X] [Countable X]
    [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [StarRing A] [CStarRing A]
    [NonUnitalNormedRing B] [NormedSpace 𝕜 B] [StarRing B] [CStarRing B] [StarModule 𝕜 B] [CompleteSpace B]
    (o : X) (s : X → G) (hs : ∀ x, s x • o = x)
    {α : IsometricAction 𝕜 (MulAction.stabilizer G o) A} {β : IsometricAction 𝕜 (MulAction.stabilizer G o) B}

def inducedPathCoefficientEquiv : IsometricStarAlgebraEquiv 𝕜 C₀(X, C(I, B)) C(I, C₀(X, B)) where
  toLinearIsometryEquiv := (sectionPathEquiv (𝕜 := 𝕜)).symm
  map_mul _ _ := ContinuousMap.ext fun _ => ZeroAtInftyContinuousMap.ext fun _ => rfl
  map_star _ := ContinuousMap.ext fun _ => ZeroAtInftyContinuousMap.ext fun _ => rfl

omit [TopologicalSpace G] [IsTopologicalGroup G] [Countable X] [ContinuousSMul G X]
    [StarModule 𝕜 B] [CompleteSpace B] in
theorem inducedPathCoefficientEquiv_equivariant (g : G) (b : C₀(X, C(I, B))) :
    (inducedPathCoefficientEquiv (𝕜 := 𝕜) (X := X) (B := B)).toLinearIsometryEquiv
      (inducedAction o s hs (sectionAction (J := I) β) g b) =
    sectionAction (J := I) (inducedAction o s hs β) g (fiberPathsToSectionPath b) :=
  ContinuousMap.ext fun _ => ZeroAtInftyContinuousMap.ext fun _ => rfl

namespace ContinuousKasparovCycle

def inducePathOnDiscreteCosets (P : ContinuousKasparovCycle α (sectionAction (J := I) β)) :
    ContinuousKasparovCycle (inducedAction o s hs α) (sectionAction (J := I) (inducedAction o s hs β)) :=
  ContinuousKasparovCycle.changeCoefficients (inducedPathCoefficientEquiv (𝕜 := 𝕜) (X := X) (B := B))
    (inducedPathCoefficientEquiv_equivariant o s hs (β := β)) (P.induceOnDiscreteCosets o s hs)

def inducedPathVector {P : ContinuousKasparovCycle α (sectionAction (J := I) β)}
    (v : (P.inducePathOnDiscreteCosets o s hs).E.hilbert.V) : C₀(X, P.E.hilbert.V) := v

def induceFiberEvaluation {P : ContinuousKasparovCycle α (sectionAction (J := I) β)}
    {t : I} {c : ContinuousKasparovCycle α β} (e : KasparovFiberEvaluation P.toKasparovCycle t c.toKasparovCycle) :
    KasparovFiberEvaluation (P.inducePathOnDiscreteCosets o s hs).toKasparovCycle t
      (c.induceOnDiscreteCosets o s hs).toKasparovCycle where
  map := sectionMapCLM e.map
  dense := denseRange_sectionMapCLM e.map e.dense
  right v b := ZeroAtInftyContinuousMap.ext fun x =>
    e.right (inducedPathVector o s hs v x) (sectionPathToFiberPaths (𝕜 := 𝕜) b x)
  inner v w := ZeroAtInftyContinuousMap.ext fun x =>
    e.inner (inducedPathVector o s hs v x) (inducedPathVector o s hs w x)
  action g v := ZeroAtInftyContinuousMap.ext fun x =>
    e.action (inducedCocycle o s hs g x) (inducedPathVector o s hs v (g⁻¹ • x))
  grading v := ZeroAtInftyContinuousMap.ext fun x => e.grading (inducedPathVector o s hs v x)
  representation a v := ZeroAtInftyContinuousMap.ext fun x => e.representation (a x) (inducedPathVector o s hs v x)
  operator v := ZeroAtInftyContinuousMap.ext fun x => e.operator (inducedPathVector o s hs v x)

end ContinuousKasparovCycle

namespace ContinuousKasparovHomotopy

def induceOnDiscreteCosets {c d : ContinuousKasparovCycle α β} (P : ContinuousKasparovHomotopy c d) :
    ContinuousKasparovHomotopy (c.induceOnDiscreteCosets o s hs) (d.induceOnDiscreteCosets o s hs) where
  pathCycle := P.pathCycle.inducePathOnDiscreteCosets o s hs
  start := ContinuousKasparovCycle.induceFiberEvaluation o s hs P.start
  finish := ContinuousKasparovCycle.induceFiberEvaluation o s hs P.finish

end ContinuousKasparovHomotopy
end Bost.Analytic

namespace Bost.Analytic.ContinuousKasparovHomotopy

variable {𝕜 G A B : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G]
    [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [StarRing A] [CStarRing A] [NonUnitalNormedRing B] [NormedSpace 𝕜 B] [StarRing B] [CStarRing B] [StarModule 𝕜 B] [CompleteSpace B]
    (U : OpenSubgroup G) {α : IsometricAction 𝕜 U A} {β : IsometricAction 𝕜 U B}

def induceOpenSubgroup {c d : ContinuousKasparovCycle α β} (P : ContinuousKasparovHomotopy c d) :
    ContinuousKasparovHomotopy (c.induceOpenSubgroup U) (d.induceOpenSubgroup U) := by
  letI : DiscreteTopology (G ⧸ U.toSubgroup) := QuotientGroup.discreteTopology U.isOpen
  letI : Countable (G ⧸ U.toSubgroup) := countable_of_Lindelof_of_discrete
  let P' := P.pullbackGroup (openCosetStabilizerEquiv U).toMonoidHom (continuous_openCosetStabilizerEquiv U)
  exact P'.induceOnDiscreteCosets (openCosetBase U) (openCosetRepresentative U) (openCosetRepresentative_smul U)

end Bost.Analytic.ContinuousKasparovHomotopy
