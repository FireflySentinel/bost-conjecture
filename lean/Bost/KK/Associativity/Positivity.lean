module

public import Bost.KK.Uniqueness
public import Bost.KK.Associativity.ProductWithSmoothing
public import Bost.KK.Associativity.ContinuousPositivity

@[expose] public section

noncomputable section
open TopologicalSpace MeasureTheory MeasureTheory.Measure

namespace Bost.KK.Associativity

open Analytic Statement Uniqueness

universe w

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

omit [CStarRing A] [StarModule 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [CompleteSpace A] [Fact (IsCStar 𝕜 A)] [α.PreservesStar] [β.PreservesStar] [γ.PreservesStar] [β.StronglyContinuous] [γ.StronglyContinuous] [δ.StronglyContinuous] in
theorem exists_skandalisOperator {c : Uniqueness.Cyc.{w} α β}
    {d : Uniqueness.Cyc.{w} β γ} {b : Uniqueness.Cyc.{w} γ δ} {w : Uniqueness.Cyc.{w} β δ}
    {f : Uniqueness.Cyc.{w} α δ} {v : Uniqueness.Cyc.{w} α γ}
    {Tv : c.E.hilbert.V →L[𝕜] (d.E.hilbert.V →L[𝕜] v.E.hilbert.V)}
    {Tw : d.E.hilbert.V →L[𝕜] (b.E.hilbert.V →L[𝕜] w.E.hilbert.V)}
    {Tf : c.E.hilbert.V →L[𝕜] (w.E.hilbert.V →L[𝕜] f.E.hilbert.V)}
    {T : v.E.hilbert.V →L[𝕜] (b.E.hilbert.V →L[𝕜] f.E.hilbert.V)}
    (hc : IsSA c) (hd : IsSA d) (hb : IsSA b) (hvs : IsSA v) (hws : IsSA w) (hfs : IsSA f)
    (hv : ProductWith c.toKasparovCycle d.toKasparovCycle v.toKasparovCycle Tv)
    (hw : ProductWith d.toKasparovCycle b.toKasparovCycle w.toKasparovCycle Tw)
    (hf : ProductWith c.toKasparovCycle w.toKasparovCycle f.toKasparovCycle Tf)
    (hT₀ : ∀ e₁ e₂ e₃, T (Tv e₁ e₂) e₃ = Tf e₁ (Tw e₂ e₃))
    (hT : (∀ x x' η η', f.E.hilbert.inner (T x η) (T x' η') =
        b.E.hilbert.inner η (b.representation (v.E.hilbert.inner x x') η')) ∧
      Dense (Submodule.span 𝕜 (Set.range fun p : v.E.hilbert.V × b.E.hilbert.V => T p.1 p.2) :
        Set f.E.hilbert.V) ∧
      (∀ a x η, f.representation a (T x η) = T (v.representation a x) η) ∧
      (∀ x η, f.grading.val (T x η) = T (v.grading.val x) (b.grading.val η)) ∧
      (∀ g x η, f.E.act g (T x η) = T (v.E.act g x) (b.E.act g η)) ∧
      (∀ x, (T x).comp b.operator.val - f.operator.val.comp (T (v.grading.val x)) ∈
        b.E.hilbert.mixedCompactOperators f.E.hilbert)) :
    ∃ F' : f.toKasparovCycle.Operator, ∃ _hF' : ∀ a, Continuous fun g : G =>
        (f.E.translateMap g F'.val.val - F'.val.val) * f.representation a,
      star F'.val = F'.val ∧ PositiveAnticommutator f f.operator.val F'.val.val ∧
        ProductWith v.toKasparovCycle b.toKasparovCycle (f.toKasparovCycle.ofOperator F') T := by
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  let μ : Measure G := MeasureTheory.Measure.haar
  obtain ⟨q,hq⟩ := Bost.LocallyCompact.exists_haarAveragingWeight μ
  let cS := smoothCycle μ c hc q hq
  let dS := smoothCycle μ d hd q hq
  let bS := smoothCycle μ b hb q hq
  let vS := smoothCycle μ v hvs q hq
  let wS := smoothCycle μ w hws q hq
  let fS := smoothCycle μ f hfs q hq
  have hcS : IsSA cS := smoothCycle_isSA μ c hc q hq
  have hdS : IsSA dS := smoothCycle_isSA μ d hd q hq
  have hbS : IsSA bS := smoothCycle_isSA μ b hb q hq
  have hvS : IsSA vS := smoothCycle_isSA μ v hvs q hq
  have hwS : IsSA wS := smoothCycle_isSA μ w hws q hq
  have hfS : IsSA fS := smoothCycle_isSA μ f hfs q hq
  have hvc : ProductWith cS.toKasparovCycle dS.toKasparovCycle vS.toKasparovCycle Tv :=
    productWith_smoothed μ hc hd hvs q hq hv
  have hwc : ProductWith dS.toKasparovCycle bS.toKasparovCycle wS.toKasparovCycle Tw :=
    productWith_smoothed μ hd hb hws q hq hw
  have hfc : ProductWith cS.toKasparovCycle wS.toKasparovCycle fS.toKasparovCycle Tf :=
    productWith_smoothed μ hc hws hfs q hq hf
  let TS : vS.E.hilbert.V →L[𝕜] (bS.E.hilbert.V →L[𝕜] fS.E.hilbert.V) := T
  have hTs : (∀ x x' η η', fS.E.hilbert.inner (TS x η) (TS x' η') =
        bS.E.hilbert.inner η (bS.representation (vS.E.hilbert.inner x x') η')) ∧
      Dense (Submodule.span 𝕜 (Set.range fun p : vS.E.hilbert.V × bS.E.hilbert.V => TS p.1 p.2) :
        Set fS.E.hilbert.V) ∧
      (∀ a x η, fS.representation a (TS x η) = TS (vS.representation a x) η) ∧
      (∀ x η, fS.grading.val (TS x η) = TS (vS.grading.val x) (bS.grading.val η)) ∧
      (∀ g x η, fS.E.act g (TS x η) = TS (vS.E.act g x) (bS.E.act g η)) ∧
      (∀ x, (TS x).comp bS.operator.val-fS.operator.val.comp (TS (vS.grading.val x)) ∈
        bS.E.hilbert.mixedCompactOperators fS.E.hilbert) :=
    ⟨hT.1,hT.2.1,hT.2.2.1,hT.2.2.2.1,hT.2.2.2.2.1,
      connection_smoothed μ hb hfs q hq hT.1 hT.2.1 hT.2.2.2.2.1 hT.2.2.2.2.2⟩
  obtain ⟨F',hF',hFsa,hFpos,hFprod⟩ := exists_skandalisOperator_continuous
    (c:=cS) (d:=dS) (b:=bS) (v:=vS) (w:=wS) (f:=fS) (T:=TS)
    hcS hdS hbS hvS hwS hfS (smoothCycle_orbit μ c hc q hq) (smoothCycle_orbit μ d hd q hq)
    (smoothCycle_orbit μ b hb q hq) (smoothCycle_orbit μ v hvs q hq)
    (smoothCycle_orbit μ w hws q hq) (smoothCycle_orbit μ f hfs q hq) hvc hwc hfc hT₀ hTs
  let F₀ : f.toKasparovCycle.Operator := ⟨F'.val,F'.property⟩
  let zS := withOperator fS F' hF'
  have hzS : IsSA zS := hFsa
  have hProd₀ : ProductWith v.toKasparovCycle b.toKasparovCycle zS.toKasparovCycle T :=
    productWith_unsmoothed_inputs μ hvs hb q hq hzS hFprod
  exact ⟨F₀,hF',hFsa,positiveAnticommutator_unsmooth μ f hfs q hq F₀.val hFpos,hProd₀⟩

end Bost.KK.Associativity
