module

public import Bost.KK.Uniqueness.SelfAdjoint
public import Bost.Statement.IsCStar
public import Bost.Analytic.SeparablePathCoefficients
public import Bost.KK.Uniqueness.Homotopy
public import Bost.KK.Fiber.Product
public import Bost.KK.Fiber.Left
public import Bost.KK.Group.PathExtend
public import Bost.KK.Uniqueness.PositiveHomotopy
public import Bost.KK.Existence.ProductExistence
public import Bost.KK.Existence.ProductBridge

@[expose] public section

noncomputable section
open TopologicalSpace
open scoped unitInterval

namespace Bost.KK.Uniqueness

open Analytic Statement

universe w

variable {𝕜 : Type} [RCLike 𝕜] {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] {A B C : Type*}
  [NonUnitalNormedRing A] [StarRing A] [CStarRing A] [NormedSpace 𝕜 A] [StarModule 𝕜 A]
  [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [CompleteSpace A] [SeparableSpace A]
  [NonUnitalNormedRing B] [StarRing B] [CStarRing B] [NormedSpace 𝕜 B] [StarModule 𝕜 B]
  [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [SeparableSpace B]
  [NonUnitalNormedRing C] [StarRing C] [CStarRing C] [NormedSpace 𝕜 C] [StarModule 𝕜 C]
  [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C] [CompleteSpace C] [SeparableSpace C]
  [Fact (IsCStar 𝕜 A)] [Fact (IsCStar 𝕜 B)] [Fact (IsCStar 𝕜 C)]
  {α : IsometricAction 𝕜 G A} {β : IsometricAction 𝕜 G B} {γ : IsometricAction 𝕜 G C}
  [α.PreservesStar] [β.PreservesStar] [γ.PreservesStar]
  [α.StronglyContinuous] [β.StronglyContinuous] [γ.StronglyContinuous]

abbrev Cyc (α : IsometricAction 𝕜 G A) (β : IsometricAction 𝕜 G B) :=
  ContinuousKasparovCycle.{_, 0, _, _, w} α β

abbrev cl (c : Cyc.{w} α β) : ContinuousKasparovHomotopyClasses α β :=
  Quotient.mk (continuousKasparovHomotopySetoid α β) c

abbrev IsKP (c : Cyc.{w} α β) (d : Cyc.{w} β γ) (e : Cyc.{w} α γ) : Prop :=
  KasparovCycle.IsKasparovProduct c.toKasparovCycle d.toKasparovCycle e.toKasparovCycle

def SAHomotopic (α : IsometricAction 𝕜 G A) (β : IsometricAction 𝕜 G B)
    (x y : {c : Cyc.{w} α β // IsSA c}) : Prop :=
  Nonempty (ContinuousKasparovHomotopy x.1 y.1)

omit [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [CompleteSpace A] [Fact (IsCStar 𝕜 A)] [β.StronglyContinuous] [γ.StronglyContinuous] [CStarRing A] [StarModule 𝕜 A] [α.PreservesStar] [β.PreservesStar] in
theorem exists_isKasparovProduct_cycle (c : Cyc.{w} α β) (d : Cyc.{w} β γ) (hc : IsSA c)
    (hd : IsSA d) : ∃ e : Cyc.{w} α γ, IsKP c d e :=
  Bost.KK.Existence.exists_generalKasparovProduct d c hd hc

def PositiveAnticommutator (c : Cyc.{w} α γ) (F₀ F₁ : c.E.hilbert.V →L[𝕜] c.E.hilbert.V) : Prop :=
  ∀ a, ∃ k ∈ c.E.hilbert.compactOperators, KasparovCycle.IsPositiveOperator (M := c.E.hilbert)
    (c.representation a * (F₀ * F₁ + F₁ * F₀) * c.representation (star a) + k)

omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [StarModule 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [CompleteSpace A] [SeparableSpace A] [SeparableSpace C] [Fact (IsCStar 𝕜 A)] [α.PreservesStar] [γ.PreservesStar] [α.StronglyContinuous] [γ.StronglyContinuous] [CStarRing A] in
theorem cl_eq_of_positiveAnticommutator (e : Cyc.{w} α γ) (he : IsSA e)
    (F : e.toKasparovCycle.Operator) (hF : ∀ a, Continuous fun g : G =>
      (e.E.translateMap g F.val.val - F.val.val) * e.representation a)
    (hFs : star F.val = F.val) (hpos : PositiveAnticommutator e e.operator.val F.val.val) :
    cl e = cl (withOperator e F hF) := by
  obtain ⟨h⟩ := exists_positiveOperatorHomotopy e he F hF hFs hpos
  exact Quotient.sound (Relation.EqvGen.rel _ _ ⟨h⟩)

omit [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [CompleteSpace A] [Fact (IsCStar 𝕜 A)] [β.StronglyContinuous] [γ.StronglyContinuous] [CStarRing A] [StarModule 𝕜 A] [α.PreservesStar] [β.PreservesStar] in
theorem exists_positive_bridge {c : Cyc.{w} α β} {d : Cyc.{w} β γ} {e : Cyc.{w} α γ}
    {T : c.E.hilbert.V →L[𝕜] (d.E.hilbert.V →L[𝕜] e.E.hilbert.V)} (hc : IsSA c) (hd : IsSA d)
    (he : IsSA e) (hT : ProductWith c.toKasparovCycle d.toKasparovCycle e.toKasparovCycle T)
    (F : e.toKasparovCycle.Operator) (hFs : star F.val = F.val)
    (hFT : ProductWith c.toKasparovCycle d.toKasparovCycle (e.toKasparovCycle.ofOperator F) T) :
    ∃ F' : e.toKasparovCycle.Operator, ∃ _ : ∀ a, Continuous fun g : G =>
      (e.E.translateMap g F'.val.val - F'.val.val) * e.representation a,
      star F'.val = F'.val ∧ PositiveAnticommutator e e.operator.val F'.val.val ∧
        PositiveAnticommutator e F.val.val F'.val.val :=
  Bost.KK.Existence.exists_generalPositiveBridge d c e T hd hc he hT F hFs hFT

omit [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [CompleteSpace A] [Fact (IsCStar 𝕜 A)] [β.StronglyContinuous] [γ.StronglyContinuous] [CStarRing A] [StarModule 𝕜 A] [α.PreservesStar] [β.PreservesStar] in
theorem cl_eq_withOperator {c : Cyc.{w} α β} {d : Cyc.{w} β γ} {e : Cyc.{w} α γ}
    {T : c.E.hilbert.V →L[𝕜] (d.E.hilbert.V →L[𝕜] e.E.hilbert.V)} (hc : IsSA c) (hd : IsSA d)
    (he : IsSA e) (hT : ProductWith c.toKasparovCycle d.toKasparovCycle e.toKasparovCycle T)
    (F : e.toKasparovCycle.Operator) (hF : ∀ a, Continuous fun g : G =>
      (e.E.translateMap g F.val.val - F.val.val) * e.representation a)
    (hFs : star F.val = F.val)
    (hFT : ProductWith c.toKasparovCycle d.toKasparovCycle (e.toKasparovCycle.ofOperator F) T) :
    cl e = cl (withOperator e F hF) := by
  obtain ⟨F', hF', hF's, h₀, h₁⟩ := exists_positive_bridge hc hd he hT F hFs hFT
  have k₀ := cl_eq_of_positiveAnticommutator e he F' hF' hF's h₀
  have k₁ := cl_eq_of_positiveAnticommutator (withOperator e F hF) hFs
    (⟨F'.val, F'.property⟩ : (withOperator e F hF).toKasparovCycle.Operator) hF' hF's h₁
  exact k₀.trans k₁.symm

omit [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [CompleteSpace A] [Fact (IsCStar 𝕜 A)] [β.StronglyContinuous] [γ.StronglyContinuous] [CStarRing A] [StarModule 𝕜 A] [α.PreservesStar] [β.PreservesStar] in
theorem cl_eq_of_isKasparovProduct_same {c : Cyc.{w} α β} {d : Cyc.{w} β γ} {e e' : Cyc.{w} α γ}
    (h : IsKP c d e) (h' : IsKP c d e') : cl e = cl e' := by
  obtain ⟨hc, hd, he, T, hT⟩ := h
  obtain ⟨-, -, he', T', hT'⟩ := h'
  obtain ⟨F, hF, hFT, hFs, hcl⟩ := exists_transport hT hT' he'
  exact (cl_eq_withOperator hc hd he hT F hF hFs hFT).trans hcl

omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [StarModule 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [CompleteSpace A] [SeparableSpace A] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [SeparableSpace B] [Fact (IsCStar 𝕜 A)] [Fact (IsCStar 𝕜 B)] [α.PreservesStar] [β.PreservesStar] [α.StronglyContinuous] [β.StronglyContinuous] [CStarRing A] in
theorem eqvGen_saHomotopic {c c' : Cyc.{w} α β} (hc : IsSA c) (hc' : IsSA c')
    (h : cl c = cl c') : Relation.EqvGen (SAHomotopic α β) ⟨c, hc⟩ ⟨c', hc'⟩ := by
  have h₀ : Relation.EqvGen (fun u v : Cyc.{w} α β => Nonempty (ContinuousKasparovHomotopy u v))
      c c' := Quotient.exact h
  have key : ∀ u v : Cyc.{w} α β,
      Relation.EqvGen (fun u v : Cyc.{w} α β => Nonempty (ContinuousKasparovHomotopy u v)) u v →
      Relation.EqvGen (SAHomotopic α β) ⟨saCycle u, saCycle_isSA u⟩ ⟨saCycle v, saCycle_isSA v⟩ := by
    intro u v huv
    induction huv with
    | rel u v H => exact Relation.EqvGen.rel _ _ ⟨saHomotopy H.some⟩
    | refl u => exact Relation.EqvGen.refl _
    | symm u v _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans u v t _ _ ih ih' => exact Relation.EqvGen.trans _ _ _ ih ih'
  have k := key c c' h₀
  have e₁ : (⟨saCycle c, saCycle_isSA c⟩ : {x : Cyc.{w} α β // IsSA x}) = ⟨c, hc⟩ :=
    Subtype.ext (saCycle_eq c hc)
  have e₂ : (⟨saCycle c', saCycle_isSA c'⟩ : {x : Cyc.{w} α β // IsSA x}) = ⟨c', hc'⟩ :=
    Subtype.ext (saCycle_eq c' hc')
  rwa [e₁, e₂] at k

omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [StarModule 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [CompleteSpace A] [SeparableSpace A] [SeparableSpace B] [Fact (IsCStar 𝕜 A)] [α.PreservesStar] [β.PreservesStar] [α.StronglyContinuous] [β.StronglyContinuous] [CStarRing A] in
theorem cl_saCycle (c : Cyc.{w} α β) : cl (saCycle c) = cl c :=
  Quotient.sound (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨saOperatorHomotopy c⟩))

omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [StarModule 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [CompleteSpace A] [SeparableSpace A] [SeparableSpace B] [Fact (IsCStar 𝕜 A)] [α.PreservesStar] [β.PreservesStar] [α.StronglyContinuous] [β.StronglyContinuous] [CStarRing A] in
theorem exists_isSA_rep (c : Cyc.{w} α β) : ∃ d : Cyc.{w} α β, cl d = cl c ∧ IsSA d :=
  ⟨saCycle c, cl_saCycle c, saCycle_isSA c⟩

omit [β.StronglyContinuous] [γ.StronglyContinuous] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [CompleteSpace A] [Fact (IsCStar 𝕜 A)] [CStarRing A] [StarModule 𝕜 A] [α.PreservesStar] [β.PreservesStar] in
theorem exists_path_product_left
    {P : ContinuousKasparovCycle.{_, 0, _, _, w} α (sectionAction (J := I) β)} (hP : IsSA P)
    (d : Cyc.{w} β γ) (hd : IsSA d) :
    ∃ eI : ContinuousKasparovCycle.{_, 0, _, _, w} α (sectionAction (J := I) γ),
      ∀ (t : I) (c : Cyc.{w} α β), KasparovFiberEvaluation P.toKasparovCycle t c.toKasparovCycle →
        IsSA c → ∃ e : Cyc.{w} α γ, IsKP c d e ∧
          Nonempty (KasparovFiberEvaluation eI.toKasparovCycle t e.toKasparovCycle) := by
  have : SeparableSpace C(I, B) := by
    let : NormedSpace ℝ B := NormedSpace.restrictScalars ℝ 𝕜 B
    exact separableSpace_pathCoefficients
  have : SeparableSpace C(I, C) := by
    let : NormedSpace ℝ C := NormedSpace.restrictScalars ℝ 𝕜 C
    exact separableSpace_pathCoefficients
  have : Fact (IsCStar 𝕜 C(I, B)) := ⟨RealCStar.isCStar_continuousMap I Fact.out⟩
  have : Fact (IsCStar 𝕜 C(I, C)) := ⟨RealCStar.isCStar_continuousMap I Fact.out⟩
  have : (sectionAction (J := I) β).StronglyContinuous := P.continuous_codomain
  have : (sectionAction (J := I) γ).StronglyContinuous := Group.stronglyContinuous_sectionAction d
  obtain ⟨eI, h⟩ := exists_isKasparovProduct_cycle P (Group.pathExtend d) hP (Group.pathExtendSA d hd)
  refine ⟨eI, fun t c ev hc => ?_⟩
  let e := Fiber.fiberCycle eI t
  have h₁ := Fiber.fiberProductRight (Group.pathExtendEvaluation d t) h
    (show star (Fiber.evalPullback d t).operator = (Fiber.evalPullback d t).operator from hd)
  exact ⟨e, Fiber.fiberProductLeft (d := d.toKasparovCycle) ev h₁ hc, ⟨Fiber.fiberEvaluation eI t⟩⟩

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [StarModule 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [CompleteSpace A] [SeparableSpace A] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [SeparableSpace B] [SeparableSpace C] [Fact (IsCStar 𝕜 A)] [Fact (IsCStar 𝕜 B)] [α.PreservesStar] [β.PreservesStar] [γ.PreservesStar] [α.StronglyContinuous] [β.StronglyContinuous] [γ.StronglyContinuous] [CStarRing A] in
theorem exists_product_evaluation_right {c : Cyc.{w} α β}
    {D : ContinuousKasparovCycle.{_, 0, _, _, w} β (sectionAction (J := I) γ)}
    {eI : ContinuousKasparovCycle.{_, 0, _, _, w} α (sectionAction (J := I) γ)}
    (h : KasparovCycle.IsKasparovProduct c.toKasparovCycle D.toKasparovCycle eI.toKasparovCycle)
    {t : I} {d : Cyc.{w} β γ} (ev : KasparovFiberEvaluation D.toKasparovCycle t d.toKasparovCycle)
    (hd : IsSA d) : ∃ e : Cyc.{w} α γ, IsKP c d e ∧
      Nonempty (KasparovFiberEvaluation eI.toKasparovCycle t e.toKasparovCycle) :=
  ⟨Fiber.fiberCycle eI t, Fiber.fiberProductRight ev h hd, ⟨Fiber.fiberEvaluation eI t⟩⟩

omit [β.StronglyContinuous] [γ.StronglyContinuous] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [CompleteSpace A] [Fact (IsCStar 𝕜 A)] [CStarRing A] [StarModule 𝕜 A] [α.PreservesStar] [β.PreservesStar] in
theorem exists_homotopic_products_left {c c' : Cyc.{w} α β} (hc : IsSA c) (hc' : IsSA c')
    (h : ContinuousKasparovHomotopy c c') (d : Cyc.{w} β γ) (hd : IsSA d) :
    ∃ e e' : Cyc.{w} α γ, IsKP c d e ∧ IsKP c' d e' ∧ cl e = cl e' := by
  obtain ⟨eI, heI⟩ := exists_path_product_left (saCycle_isSA h.pathCycle) d hd
  obtain ⟨e₀, he₀, ⟨ev₀⟩⟩ := heI 0 (saCycle c) (saEvaluation h.start) (saCycle_isSA c)
  obtain ⟨e₁, he₁, ⟨ev₁⟩⟩ := heI 1 (saCycle c') (saEvaluation h.finish) (saCycle_isSA c')
  rw [saCycle_eq c hc] at he₀
  rw [saCycle_eq c' hc'] at he₁
  exact ⟨e₀, e₁, he₀, he₁, Quotient.sound (Relation.EqvGen.rel _ _ ⟨⟨eI, ev₀, ev₁⟩⟩)⟩

omit [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [CompleteSpace A] [Fact (IsCStar 𝕜 A)] [γ.StronglyContinuous] [β.StronglyContinuous] [CStarRing A] [StarModule 𝕜 A] [α.PreservesStar] [β.PreservesStar] in
theorem exists_homotopic_products_right {d d' : Cyc.{w} β γ} (hd : IsSA d) (hd' : IsSA d')
    (h : ContinuousKasparovHomotopy d d') (c : Cyc.{w} α β) (hc : IsSA c) :
    ∃ e e' : Cyc.{w} α γ, IsKP c d e ∧ IsKP c d' e' ∧ cl e = cl e' := by
  have : SeparableSpace C(I, C) := by
    let : NormedSpace ℝ C := NormedSpace.restrictScalars ℝ 𝕜 C
    exact separableSpace_pathCoefficients
  have : Fact (IsCStar 𝕜 C(I, C)) := ⟨RealCStar.isCStar_continuousMap I Fact.out⟩
  have : (sectionAction (J := I) γ).StronglyContinuous := Group.stronglyContinuous_sectionAction d
  obtain ⟨eI, heI⟩ := exists_isKasparovProduct_cycle c (saCycle h.pathCycle) hc
    (saCycle_isSA h.pathCycle)
  obtain ⟨e₀, he₀, ⟨ev₀⟩⟩ := exists_product_evaluation_right heI (t := 0) (d := saCycle d)
    (saEvaluation h.start) (saCycle_isSA d)
  obtain ⟨e₁, he₁, ⟨ev₁⟩⟩ := exists_product_evaluation_right heI (t := 1) (d := saCycle d')
    (saEvaluation h.finish) (saCycle_isSA d')
  rw [saCycle_eq d hd] at he₀
  rw [saCycle_eq d' hd'] at he₁
  exact ⟨e₀, e₁, he₀, he₁, Quotient.sound (Relation.EqvGen.rel _ _ ⟨⟨eI, ev₀, ev₁⟩⟩)⟩

omit [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [CompleteSpace A] [Fact (IsCStar 𝕜 A)] [β.StronglyContinuous] [γ.StronglyContinuous] [CStarRing A] [StarModule 𝕜 A] [α.PreservesStar] [β.PreservesStar] in
theorem left_invariance {d : Cyc.{w} β γ} (hd : IsSA d) {x y : {c : Cyc.{w} α β // IsSA c}}
    (hxy : Relation.EqvGen (SAHomotopic α β) x y) :
    ∀ e e' : Cyc.{w} α γ, IsKP x.1 d e → IsKP y.1 d e' → cl e = cl e' := by
  induction hxy with
  | rel x y h =>
    intro e e' he he'
    obtain ⟨e₀, e₀', h₀, h₀', heq⟩ := exists_homotopic_products_left x.2 y.2 h.some d hd
    exact (cl_eq_of_isKasparovProduct_same he h₀).trans
      (heq.trans (cl_eq_of_isKasparovProduct_same h₀' he'))
  | refl x =>
    intro e e' he he'
    exact cl_eq_of_isKasparovProduct_same he he'
  | symm x y _ ih =>
    intro e e' he he'
    exact (ih e' e he' he).symm
  | trans x y z _ _ ih ih' =>
    intro e e' he he'
    obtain ⟨e'', he''⟩ := exists_isKasparovProduct_cycle y.1 d y.2 hd
    exact (ih e e'' he he'').trans (ih' e'' e' he'' he')

omit [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [CompleteSpace A] [Fact (IsCStar 𝕜 A)] [β.StronglyContinuous] [γ.StronglyContinuous] [CStarRing A] [StarModule 𝕜 A] [α.PreservesStar] [β.PreservesStar] in
theorem right_invariance {c : Cyc.{w} α β} (hc : IsSA c) {x y : {d : Cyc.{w} β γ // IsSA d}}
    (hxy : Relation.EqvGen (SAHomotopic β γ) x y) :
    ∀ e e' : Cyc.{w} α γ, IsKP c x.1 e → IsKP c y.1 e' → cl e = cl e' := by
  induction hxy with
  | rel x y h =>
    intro e e' he he'
    obtain ⟨e₀, e₀', h₀, h₀', heq⟩ := exists_homotopic_products_right x.2 y.2 h.some c hc
    exact (cl_eq_of_isKasparovProduct_same he h₀).trans
      (heq.trans (cl_eq_of_isKasparovProduct_same h₀' he'))
  | refl x =>
    intro e e' he he'
    exact cl_eq_of_isKasparovProduct_same he he'
  | symm x y _ ih =>
    intro e e' he he'
    exact (ih e' e he' he).symm
  | trans x y z _ _ ih ih' =>
    intro e e' he he'
    obtain ⟨e'', he''⟩ := exists_isKasparovProduct_cycle c y.1 hc y.2
    exact (ih e e'' he he'').trans (ih' e'' e' he'' he')

omit [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [CompleteSpace A] [Fact (IsCStar 𝕜 A)] [β.StronglyContinuous] [γ.StronglyContinuous] [CStarRing A] [StarModule 𝕜 A] [α.PreservesStar] [β.PreservesStar] in
theorem cl_eq_of_isKasparovProduct {c c' : Cyc.{w} α β} {d d' : Cyc.{w} β γ}
    {e e' : Cyc.{w} α γ} (hc : cl c = cl c') (hd : cl d = cl d') (h : IsKP c d e)
    (h' : IsKP c' d' e') : cl e = cl e' := by
  obtain ⟨e'', he''⟩ := exists_isKasparovProduct_cycle c' d h'.1 h.2.1
  exact (left_invariance h.2.1 (eqvGen_saHomotopic h.1 h'.1 hc) e e'' h he'').trans
    (right_invariance h'.1 (eqvGen_saHomotopic h.2.1 h'.2.1 hd) e'' e' he'' h')

end Bost.KK.Uniqueness
