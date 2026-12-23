module

public import Bost.Almost.DeRhamFieldContractionDefectBase

@[expose] public noncomputable section

open Set Filter Topology ContinuousLinearMap Bost.Analytic Bost.Analytic.BanachPair Bost.LocallyCompact
open scoped ENNReal

namespace Bost.Lafforgue.Chart

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
    [MulAction Q V] (C : Chart V Q)
    {Z : Type} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
    (t a p q : Z → ℝ) (ht : Continuous t) (ha : Continuous a) (hp : Continuous p) (hq : Continuous q)
    (hp1 : ∀ z, 1 < p z) (hq1 : ∀ z, 1 < q z)
    [∀ z, Fact (1 ≤ ENNReal.ofReal (p z))] [∀ z, Fact (1 ≤ ENNReal.ofReal (q z))]
    [∀ z, (ENNReal.ofReal (p z)).HolderConjugate (ENNReal.ofReal (q z))]
    (hz : ∀ z, C.regionA (t z) (a z) (ENNReal.ofReal (p z)))
    {M : ℝ} (hM : 0 ≤ M) (ht₁ : ∀ z, 0 ≤ t z) (ht₂ : ∀ z, t z ≤ M)

attribute [local instance] expLeftContraction expMixedContraction expPairContraction

local notation "F" => C.deRhamChainField t p q ht hp hq hp1 hq1
local notation "J" => C.deRhamFieldCorrectedContraction t a p q ht ha hp hq hp1 hq1 hz
local notation "n" => C.deRhamCorrectionCount t a p q ht ha hp hq hp1 hq1
local notation:max "hG " z:max => C.deRhamFieldGraphBound t a p q ht ha hp hq hp1 hq1 z
local notation:max "hA " z:max => C.deRhamFieldAmbientBound t a p q ht ha hp hq hp1 hq1 z
local notation "A" => C.deRhamFieldAction (leftJRightWeight t p hp1) (leftJWeight t q hq1)
  (ht.prodMk (hp.subtype_mk fun z => zero_lt_one.trans (hp1 z))) (continuous_leftJWeight t q ht hq hq1)
  (fun _ => rfl) hM ht₁ ht₂

local notation:max "P " z:max => ENNReal.ofReal (p z)
local notation:max "Q₀ " z:max => ENNReal.ofReal (q z)
local notation:max "S " z:max g:max => C.deRhamContractionGroupFirst (t := t z) (p := P z) ENNReal.ofReal_ne_top (a z) n (hA z) g
local notation:max "H " z:max g:max => C.deRhamContractionGroupSecond (t := t z) (p := P z) ENNReal.ofReal_ne_top (a z) n (hA z) (hz z) g
local notation:max "T " z:max g:max => FieldPair.OperatorFamily.fiberDefect A J z g

local notation:max "Errors " u:max v:max z:max g:max ε:max => C.deRhamContractionRankErrors t a p q ht ha hp hq hp1 hq1 hz u v z g ε

local notation:max "Propagates " E:max => C.deRhamContractionRankPropagation t a p q ht ha hp hq hp1 hq1 hz E

section FixedWeight

omit [CompactSpace Z] [T2Space Z] [Group Q] [IsTopologicalGroup Q] in
private theorem eventually_of_subtype_prod {E : Set Z} {z₀ : E} {g₀ : Q} {R : Z × Q → Prop}
    (hR : ∀ᶠ w : E × Q in 𝓝 (z₀,g₀), R (w.1.val,w.2)) :
    ∀ᶠ w : Z × Q in 𝓝 (z₀.val,g₀), w.1∈E → R w := by
  obtain ⟨U,W,hU,hzU,hW,hgW,hUW⟩ := mem_nhds_prod_iff'.mp hR
  obtain ⟨U',hU',hpre⟩ := isOpen_induced_iff.mp hU
  have hzU' : z₀.val∈U' := by
    change z₀∈Subtype.val ⁻¹' U'
    rw [hpre]
    exact hzU
  refine mem_nhds_prod_iff'.mpr ⟨U',W,hU',hzU',hW,hgW,?_⟩
  intro w hw hE
  exact hUW (show ((⟨w.1,hE⟩ : E),w.2)∈U ×ˢ W from ⟨by rw [← hpre]; exact hw.1,hw.2⟩)

omit [IsTopologicalGroup Q] in
private theorem contractionGroupFirst_rank_norm_eq {r r' : ℝ} {p p' : ℝ≥0∞}
    [Fact (1≤p)] [Fact (1≤p')] (hr : r=r') (he : p=p') (hp : p≠∞) (hp' : p'≠∞)
    (β : ℝ) (m : ℕ) (g : Q) (R : C.AmbientFormOperator)
    (h : ‖((β/m:ℝ):ℂ) • C.rhoWedgeOp r p*C.KOp (s := r) hp‖<1)
    (h' : ‖((β/m:ℝ):ℂ) • C.rhoWedgeOp r' p'*C.KOp (s := r') hp'‖<1) :
    ‖C.deRhamContractionGroupFirst hp β m h g-R.op r p hp‖=
      ‖C.deRhamContractionGroupFirst hp' β m h' g-R.op r' p' hp'‖ := by
  subst r'
  subst p'
  rfl

omit [IsTopologicalGroup Q] in
private theorem contractionGroupSecond_rank_norm_eq {r r' : ℝ} {p p' : ℝ≥0∞}
    [Fact (1≤p)] [Fact (1≤p')] (hr : r=r') (he : p=p') (hp : p≠∞) (hp' : p'≠∞)
    (β : ℝ) (m : ℕ) (g : Q) (R : C.AmbientFormOperator)
    (h : ‖((β/m:ℝ):ℂ) • C.rhoWedgeOp r p*C.KOp (s := r) hp‖<1)
    (h' : ‖((β/m:ℝ):ℂ) • C.rhoWedgeOp r' p'*C.KOp (s := r') hp'‖<1)
    (hR : C.regionA r β p) (hR' : C.regionA r' β p') :
    ‖C.deRhamContractionGroupSecond hp β m h hR g-R.op r p hp‖=
      ‖C.deRhamContractionGroupSecond hp' β m h' hR' g-R.op r' p' hp'‖ := by
  subst r'
  subst p'
  rfl

omit [IsTopologicalGroup Q] in
private theorem correctionStep_norm_eq {r r' : ℝ} {p p' : ℝ≥0∞} [Fact (1≤p)] [Fact (1≤p')]
    (hr : r=r') (he : p=p') (hp : p≠∞) (hp' : p'≠∞) (β : ℝ) (m : ℕ) :
    ‖((β/m:ℝ):ℂ) • C.rhoWedgeOp r p*C.KOp (s := r) hp‖ =
      ‖((β/m:ℝ):ℂ) • C.rhoWedgeOp r' p'*C.KOp (s := r') hp'‖ := by
  subst r'
  subst p'
  rfl

theorem deRhamContractionRankPropagation_fixedWeight :
    Propagates (fun z => {w | t w=t z ∧ p w=p z ∧ q w=q z}) := by
  intro z₀ g₀ ε hε
  let E := {z : Z | t z=t z₀ ∧ p z=p z₀ ∧ q z=q z₀}
  have hE : IsClosed E := (isClosed_eq ht continuous_const).inter
    ((isClosed_eq hp continuous_const).inter (isClosed_eq hq continuous_const))
  let : CompactSpace E := isCompact_iff_compactSpace.mp hE.isCompact
  let zc : E := ⟨z₀,rfl,rfl,rfl⟩
  let b (z : E) := a z.val
  have hb : Continuous b := ha.comp continuous_subtype_val
  have hR (z : E) : C.regionA (t z₀) (b z) (P z₀) := by
    simpa only [b,z.property.1,z.property.2.1] using hz z.val
  have hB (z : E) : ‖((b z/n:ℝ):ℂ) • C.rhoWedgeOp (t z₀) (P z₀)*
      C.KOp (s := t z₀) ENNReal.ofReal_ne_top‖<1 := by
    rw [← C.correctionStep_norm_eq z.property.1 (congrArg ENNReal.ofReal z.property.2.1)
      ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top]
    exact hA z.val
  let S' (w : E × Q) := C.deRhamContractionGroupFirst ENNReal.ofReal_ne_top (b w.1) n (hB w.1) w.2
  let H' (w : E × Q) := C.deRhamContractionGroupSecond ENNReal.ofReal_ne_top (b w.1) n (hB w.1) (hR w.1) w.2
  have hc : Continuous S' ∧ Continuous H' := C.deRhamContractionGroup_parameterContinuous
    b hb (t z₀) (p z₀) (q z₀) (hp1 z₀) (hq1 z₀) n hR hB
  refine ⟨ε/2,half_pos hε,fun u v h => ?_⟩
  let RS := C.ambientGraphRank u v
  let RH := C.ambientGraphRankDefect u v
  have hS₀ : ‖S' (zc,g₀)-RS.op (t z₀) (P z₀) ENNReal.ofReal_ne_top‖<ε := by
    rw [C.ambientGraphRank_op (q := Q₀ z₀) (u := u) (b := v) (hp := ENNReal.ofReal_ne_top)]
    exact h.1.trans_lt (half_lt_self hε)
  have hH₀ : ‖H' (zc,g₀)-RH.op (t z₀) (P z₀) ENNReal.ofReal_ne_top‖<ε := by
    rw [C.ambientGraphRankDefect_op (q := Q₀ z₀) (u := u) (b := v) (hp := ENNReal.ofReal_ne_top)]
    exact h.2.trans_lt (half_lt_self hε)
  have hS' := (hc.1.sub (continuous_const (y := RS.op (t z₀) (P z₀) ENNReal.ofReal_ne_top))).norm.continuousAt
    (Iic_mem_nhds hS₀)
  have hH' := (hc.2.sub (continuous_const (y := RH.op (t z₀) (P z₀) ENNReal.ofReal_ne_top))).norm.continuousAt
    (Iic_mem_nhds hH₀)
  apply eventually_of_subtype_prod (E := E) (z₀ := zc)
  filter_upwards [hS',hH'] with w hwS hwH
  have ht' := w.1.property.1
  have hp' := congrArg ENNReal.ofReal w.1.property.2.1
  have hS'' := C.contractionGroupFirst_rank_norm_eq ht' hp' ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    (a w.1.val) n w.2 RS (hA w.1.val) (hB w.1)
  have hH'' := C.contractionGroupSecond_rank_norm_eq ht' hp' ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    (a w.1.val) n w.2 RH (hA w.1.val) (hB w.1) (hz w.1.val) (hR w.1)
  refine ⟨?_,?_⟩
  · rw [← C.ambientGraphRank_op (q := Q₀ w.1.val) (u := u) (b := v) (hp := ENNReal.ofReal_ne_top)]
    exact hS''.trans_le hwS
  · rw [← C.ambientGraphRankDefect_op (q := Q₀ w.1.val) (u := u) (b := v) (hp := ENNReal.ofReal_ne_top)]
    exact hH''.trans_le hwH

end FixedWeight

include ht ha hp hq in
omit [CompactSpace Z] [T2Space Z] [∀ z, Fact (1 ≤ ENNReal.ofReal (p z))]
  [∀ z, Fact (1 ≤ ENNReal.ofReal (q z))]
  [∀ z, (ENNReal.ofReal (p z)).HolderConjugate (ENNReal.ofReal (q z))] in
theorem deRhamContraction_fixedTwist_or_fixedWeight_nhds {β r l m : ℝ}
    (hPath : ∀ z, a z=β ∨ t z=r ∧ p z=l ∧ q z=m) (z₀ : Z) :
    {w | a w=a z₀} ∪ {w | t w=t z₀ ∧ p w=p z₀ ∧ q w=q z₀} ∈ 𝓝 z₀ := by
  let v (z : Z) : ℝ × ℝ × ℝ := (t z,p z,q z)
  have hv : Continuous v := ht.prodMk (hp.prodMk hq)
  have hp' (z : Z) : a z=β ∨ v z=(r,l,m) := by
    rcases hPath z with h | ⟨h,h',h''⟩
    · exact Or.inl h
    · exact Or.inr (Prod.ext h (Prod.ext h' h''))
  have heq {w : Z} (h : v w=v z₀) : t w=t z₀ ∧ p w=p z₀ ∧ q w=q z₀ :=
    ⟨congrArg Prod.fst h,congrArg (fun v : ℝ × ℝ × ℝ => v.2.1) h,
      congrArg (fun v : ℝ × ℝ × ℝ => v.2.2) h⟩
  by_cases ha₀ : a z₀=β
  · by_cases hv₀ : v z₀=(r,l,m)
    · exact Eventually.of_forall fun w => (hp' w).elim
        (fun h => Or.inl (h.trans ha₀.symm)) (fun h => Or.inr (heq (h.trans hv₀.symm)))
    · have hv' : ∀ᶠ w in 𝓝 z₀, v w≠(r,l,m) := (hv.tendsto z₀).eventually (eventually_ne_nhds hv₀)
      exact hv'.mono fun w hw => Or.inl (((hp' w).resolve_right hw).trans ha₀.symm)
  · have hv₀ := (hp' z₀).resolve_left ha₀
    have ha' : ∀ᶠ w in 𝓝 z₀, a w≠β := (ha.tendsto z₀).eventually (eventually_ne_nhds ha₀)
    exact ha'.mono fun w hw => Or.inr (heq (((hp' w).resolve_left hw).trans hv₀.symm))

end Bost.Lafforgue.Chart
