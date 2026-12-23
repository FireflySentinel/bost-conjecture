module

public import Bost.LocallyCompact.KasparovHomotopyCoefficientChoice
public import Bost.LocallyCompact.KasparovSeparableCycle
public import Bost.LocallyCompact.HaarSeparableCoefficients

@[expose] public noncomputable section
open Set Topology TopologicalSpace
open scoped unitInterval

namespace Bost.Analytic

open Statement LocallyCompact


variable {𝕜 : Type} [RCLike 𝕜] {G A B : Type*}
  [Group G] [TopologicalSpace G] [SecondCountableTopology G]
  [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [StarRing A] [CStarRing A]
  [NonUnitalNormedRing B] [NormedSpace 𝕜 B] [StarRing B] [CStarRing B]
  [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B]
  {α : IsometricAction 𝕜 G A} {β : IsometricAction 𝕜 G B}

local instance subCStar {R : Type*} [NonUnitalNormedRing R] [NormedSpace 𝕜 R] [StarRing R]
    [CStarRing R] (D : NonUnitalStarSubalgebra 𝕜 R) : CStarRing D where
  norm_mul_self_le x := CStarRing.norm_mul_self_le x.val

namespace SeparableHomotopy

variable (D : NonUnitalStarSubalgebra 𝕜 B)

def pathEquiv : IsometricStarAlgebraEquiv 𝕜 (coefficientPaths (J := I) D) C(I,D) where
  toLinearIsometryEquiv := (coefficientPathEquiv D).symm
  map_mul _ _ := ContinuousMap.ext fun _ => Subtype.ext rfl
  map_star _ := ContinuousMap.ext fun _ => Subtype.ext rfl

variable {D} {δ : IsometricAction 𝕜 G D} [δ.StronglyContinuous]
  (hδ : ∀ g b, (δ g b).val = β g b.val)

def pathAction (hδ : ∀ g b, (δ g b).val = β g b.val) :
    IsometricAction 𝕜 G (coefficientPaths (J := I) D) :=
  restrictCoefficients (sectionAction (J := I) β)
    (fun g f hf t => by
      have h := (δ g ⟨f t,hf t⟩).property
      rw [hδ] at h
      exact h)

omit [SecondCountableTopology G] [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B]
    [CompleteSpace B] [δ.StronglyContinuous] in
theorem pathAction_cont [h : (sectionAction (J := I) β).StronglyContinuous] :
    (pathAction hδ).StronglyContinuous :=
  ⟨fun f => (h.continuous_orbit f.val).subtype_mk _⟩

omit [TopologicalSpace G] [SecondCountableTopology G] [StarModule 𝕜 B] [IsScalarTower 𝕜 B B]
    [SMulCommClass 𝕜 B B] [CompleteSpace B] [δ.StronglyContinuous] in
theorem pathEquiv_act (g : G) (f : coefficientPaths (J := I) D) :
    (pathEquiv D).toLinearIsometryEquiv (pathAction hδ g f) =
      sectionAction δ g ((pathEquiv D).toLinearIsometryEquiv f) :=
  ContinuousMap.ext fun t => Subtype.ext (hδ g ⟨_,f.property t⟩).symm

variable {c d : ContinuousKasparovCycle α β}
    {P : ContinuousKasparovCycle α (sectionAction (J := I) β)}
    (p : P.toKasparovCycle.RestrictionData (coefficientPaths (J := I) D))
    (hp : p.hilbert.CountablyGenerated)

def path : ContinuousKasparovCycle α (sectionAction (J := I) δ) := by
  letI := P.continuous_codomain
  letI := pathAction_cont hδ
  exact (P.restrictCycle (δ := pathAction hδ) p (fun _ _ => rfl) hp).changeCoefficients
    (pathEquiv D) (pathEquiv_act hδ)

def eval {t : I} (e : KasparovFiberEvaluation P.toKasparovCycle t c.toKasparovCycle)
    (r : c.toKasparovCycle.RestrictionData D) (hr : r.hilbert.CountablyGenerated)
    (h : closure (e.map '' (p.V : Set P.E.hilbert.V)) = (r.V : Set c.E.hilbert.V)) :
    KasparovFiberEvaluation (path hδ p hp).toKasparovCycle t (c.restrictCycle r hδ hr).toKasparovCycle where
  map := e.restrictToFiberSubmodule p.V r.V h
  dense := e.denseRange_restrictToFiberSubmodule p.V r.V h
  right x b := Subtype.ext (e.right x.val (coefficientPathEquiv D b).val)
  inner x y := Subtype.ext (e.inner x.val y.val)
  action g x := Subtype.ext (e.action g x.val)
  grading x := Subtype.ext (e.grading x.val)
  representation a x := Subtype.ext (e.representation a x.val)
  operator x := Subtype.ext (e.operator x.val)

end SeparableHomotopy

end Bost.Analytic
