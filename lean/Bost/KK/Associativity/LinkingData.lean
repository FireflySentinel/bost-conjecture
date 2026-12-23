module

public import Bost.KK.Associativity.LinkingTriple
public import Bost.KK.Associativity.ConnectionAmplification
public import Bost.KK.Uniqueness

@[expose] public noncomputable section

namespace Bost.KK.Associativity

open Bost.Analytic Bost.KK.Group Bost.KK.Uniqueness Bost.KK.Existence Bost.KK.RealCStar Bost.Statement
  ContinuousLinearMap TopologicalSpace

variable {𝕜 : Type} [RCLike 𝕜] {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] {A B C D : Type*}
  [NonUnitalNormedRing A] [StarRing A] [CStarRing A] [NormedSpace 𝕜 A] [StarModule 𝕜 A]
  [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [CompleteSpace A] [SeparableSpace A]
  [NonUnitalNormedRing B] [StarRing B] [CStarRing B] [NormedSpace 𝕜 B] [StarModule 𝕜 B]
  [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [SeparableSpace B]
  [NonUnitalNormedRing C] [StarRing C] [CStarRing C] [NormedSpace 𝕜 C] [StarModule 𝕜 C]
  [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C] [CompleteSpace C] [SeparableSpace C]
  [NonUnitalNormedRing D] [StarRing D] [CStarRing D] [NormedSpace 𝕜 D] [StarModule 𝕜 D]
  [IsScalarTower 𝕜 D D] [SMulCommClass 𝕜 D D] [CompleteSpace D] [SeparableSpace D]
  [Fact (IsCStar 𝕜 A)] [Fact (IsCStar 𝕜 B)] [Fact (IsCStar 𝕜 C)] [Fact (IsCStar 𝕜 D)]
  {α : IsometricAction 𝕜 G A} {β : IsometricAction 𝕜 G B} {γ : IsometricAction 𝕜 G C}
  {δ : IsometricAction 𝕜 G D}
  [α.PreservesStar] [β.PreservesStar] [γ.PreservesStar] [δ.PreservesStar]
  [α.StronglyContinuous] [β.StronglyContinuous] [γ.StronglyContinuous] [δ.StronglyContinuous]

universe w

structure SkandalisLinkingInput (c : Uniqueness.Cyc.{w} α β) (d : Uniqueness.Cyc.{w} β γ) (b : Uniqueness.Cyc.{w} γ δ)
    (v : Uniqueness.Cyc.{w} α γ) (w : Uniqueness.Cyc.{w} β δ) (f : Uniqueness.Cyc.{w} α δ) where
  Tv : c.E.hilbert.V →L[𝕜] d.E.hilbert.V →L[𝕜] v.E.hilbert.V
  Tw : d.E.hilbert.V →L[𝕜] b.E.hilbert.V →L[𝕜] w.E.hilbert.V
  Tf : c.E.hilbert.V →L[𝕜] w.E.hilbert.V →L[𝕜] f.E.hilbert.V
  T : v.E.hilbert.V →L[𝕜] b.E.hilbert.V →L[𝕜] f.E.hilbert.V
  hv : ProductWith c.toKasparovCycle d.toKasparovCycle v.toKasparovCycle Tv
  hw : ProductWith d.toKasparovCycle b.toKasparovCycle w.toKasparovCycle Tw
  hf : ProductWith c.toKasparovCycle w.toKasparovCycle f.toKasparovCycle Tf
  hT₀ : ∀ x y z, T (Tv x y) z=Tf x (Tw y z)
  hI : ∀ x x' η η', f.E.hilbert.inner (T x η) (T x' η')=
    b.E.hilbert.inner η (b.representation (v.E.hilbert.inner x x') η')
  hD : Dense (Submodule.span 𝕜 (Set.range fun p : v.E.hilbert.V × b.E.hilbert.V => T p.1 p.2) : Set f.E.hilbert.V)
  hR : ∀ a x η, f.representation a (T x η)=T (v.representation a x) η
  hΓ : ∀ x η, f.grading.val (T x η)=T (v.grading.val x) (b.grading.val η)
  hG : ∀ g x η, f.E.act g (T x η)=T (v.E.act g x) (b.E.act g η)
  hConn : ∀ x, (T x).comp b.operator.val-f.operator.val.comp (T (v.grading.val x)) ∈
    b.E.hilbert.mixedCompactOperators f.E.hilbert

namespace SkandalisLinkingInput

variable {c : Uniqueness.Cyc.{w} α β} {d : Uniqueness.Cyc.{w} β γ} {b : Uniqueness.Cyc.{w} γ δ}
    {v : Uniqueness.Cyc.{w} α γ} {w : Uniqueness.Cyc.{w} β δ} {f : Uniqueness.Cyc.{w} α δ}
  (I : SkandalisLinkingInput c d b v w f)


local notation "M" => f.E.hilbert
local notation "N" => w.E.hilbert
local notation "P" => b.E.hilbert
local notation "H" => sumModule (sumModule M N) P
local notation "diag" => diag3 M N P

abbrev E (_I : SkandalisLinkingInput c d b v w f) : EquivariantHilbertModule δ := sumEquivariant (sumEquivariant f.E w.E) b.E

def ampC : c.E.hilbert.adjointable →⋆ₐ[𝕜] (M).adjointable := ampHom I.hf.1 I.hf.2.1
def ampV : v.E.hilbert.adjointable →⋆ₐ[𝕜] (M).adjointable := ampHom I.hI I.hD
def ampD : d.E.hilbert.adjointable →⋆ₐ[𝕜] (N).adjointable := ampHom I.hw.1 I.hw.2.1
def ampCV : c.E.hilbert.adjointable →⋆ₐ[𝕜] v.E.hilbert.adjointable := ampHom I.hv.1 I.hv.2.1

def X : (H).adjointable := diag (I.ampC c.operator) 0 0
def Y : (H).adjointable := diag (I.ampV v.operator) (I.ampD d.operator) 0
def Z (_I : SkandalisLinkingInput c d b v w f) : (H).adjointable := diag f.operator w.operator b.operator
def W : (H).adjointable := diag 0 (I.ampD d.operator*w.operator+w.operator*I.ampD d.operator) 0
def π (_I : SkandalisLinkingInput c d b v w f) (a : A) : (H).adjointable := diag (repAdj f.toKasparovCycle a) 0 0
def Γ (_I : SkandalisLinkingInput c d b v w f) : (H).adjointable := diag f.grading w.grading b.grading
def e₀ (_I : SkandalisLinkingInput c d b v w f) : (H).adjointable := diag 1 0 0


def T₀ (x : c.E.hilbert.V) : (H).adjointable :=
  link12 M N P (I.Tf x) (creationAdjointOfInner I.hf.1 I.hf.2.1 x)
    (creationAdjointOfInner_isAdjoint I.hf.1 I.hf.2.1 x)
def T₁ (x : v.E.hilbert.V) : (H).adjointable :=
  link13 M N P (I.T x) (creationAdjointOfInner I.hI I.hD x)
    (creationAdjointOfInner_isAdjoint I.hI I.hD x)
def T₂ (x : d.E.hilbert.V) : (H).adjointable :=
  link23 M N P (I.Tw x) (creationAdjointOfInner I.hw.1 I.hw.2.1 x)
    (creationAdjointOfInner_isAdjoint I.hw.1 I.hw.2.1 x)

end SkandalisLinkingInput

end Bost.KK.Associativity
