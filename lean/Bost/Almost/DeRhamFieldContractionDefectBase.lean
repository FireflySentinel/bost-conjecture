module

public import Bost.Almost.DeRhamContractionCornerBounds
public import Bost.Almost.DeRhamContractionParameter
public import Bost.Almost.DeRhamFieldDifferentialDefect
public import Bost.Almost.DeRhamFieldContractionPolynomial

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

local instance expLeftContraction : ∀ z, Fact (1 ≤ ENNReal.ofReal ((leftJWeight t q hq1 z).2.val)) :=
  fun z => ⟨ENNReal.one_le_ofReal.mpr (hq1 z).le⟩

local instance expMixedContraction : ∀ z, (ENNReal.ofReal (p z)).HolderConjugate
    (ENNReal.ofReal ((leftJWeight t q hq1 z).2.val)) :=
  fun z => inferInstanceAs ((ENNReal.ofReal (p z)).HolderConjugate (ENNReal.ofReal (q z)))

local instance expPairContraction : ∀ z, (ENNReal.ofReal ((leftJRightWeight t p hp1 z).2.val)).HolderConjugate
    (ENNReal.ofReal ((leftJWeight t q hq1 z).2.val)) :=
  fun z => inferInstanceAs ((ENNReal.ofReal (p z)).HolderConjugate (ENNReal.ofReal (q z)))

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

omit [IsTopologicalGroup Q] in
theorem deRhamFieldContractionDefect_right (z : Z) (g : Q) (x : C.Edom (t z) (P z)) :
    ((T z g).2 x).val = (S z g x.val.1,H z g x.val.1-S z g x.val.2) := by
  have hn := C.deRhamFieldCorrectionCount_ne_zero t a p q ht ha hp hq hp1 hq1
  have h₀ : (T z g).2 x = ((A).fiberGroup (F) z).rightAction.action g
      (((J).fiber z).2 (((A).fiberGroup (F) z).rightAction.action g⁻¹ x)) - ((J).fiber z).2 x :=
    congrArg (fun y => y - ((J).fiber z).2 x) (((A).fiberGroup (F) z).translate_right g ((J).fiber z) x)
  have hU : ((A).fiberGroup (F) z).rightAction.action =
      (C.deRhamRightActionAt (s := t z) (p := P z) (hz z).1 ENNReal.ofReal_ne_top).action := rfl
  rw [hU] at h₀
  have hm : ((C.deRhamRightActionAt (s := t z) (p := P z) (hz z).1 ENNReal.ofReal_ne_top).action g
      (C.deRhamCorrectedJ (t := t z) (p := P z) ENNReal.ofReal_ne_top (a z) n (hG z) (hz z)
        ((C.deRhamRightActionAt (s := t z) (p := P z) (hz z).1 ENNReal.ofReal_ne_top).action g⁻¹ x)) -
      C.deRhamCorrectedJ (t := t z) (p := P z) ENNReal.ofReal_ne_top (a z) n (hG z) (hz z) x).val =
      (S z g x.val.1,H z g x.val.1-S z g x.val.2) :=
    C.deRhamContractionGroup_matrix (t := t z) (p := P z) ENNReal.ofReal_ne_top (a z) n (hG z) (hA z)
      (hz z) hn g x
  have hD (y : C.Edom (t z) (P z)) : ((J).fiber z).2 y =
      C.deRhamCorrectedJ (t := t z) (p := P z) ENNReal.ofReal_ne_top (a z) n (hG z) (hz z) y :=
    congrArg (fun f : C.Edom (t z) (P z) →L[ℂ] C.Edom (t z) (P z) => f y)
      (C.deRhamFieldCorrectedContraction_right t a p q ht ha hp hq hp1 hq1 hz z)
  have h₁ := h₀.trans (congrArg₂ (fun u v : C.Edom (t z) (P z) => u - v)
    (congrArg ((C.deRhamRightActionAt (s := t z) (p := P z) (hz z).1 ENNReal.ofReal_ne_top).action g)
      (hD ((C.deRhamRightActionAt (s := t z) (p := P z) (hz z).1 ENNReal.ofReal_ne_top).action g⁻¹ x))) (hD x))
  exact (congrArg Subtype.val h₁).trans hm

omit [IsTopologicalGroup Q] in
private theorem deRhamFieldContractionDefect_module (z : Z) (g : Q) :
    ((F).fiberPair z).IsModuleOperator (T z g) :=
  isModuleOperator_sub (scalarTranslate_module ((A).fiberGroup (F) z) (fun _ _ => rfl) (fun _ _ => rfl)
    ((J).module_fiber z) g) ((J).module_fiber z)

local notation:max "rankS " z:max u:max v:max => C.plainRank (s := t z) (p := P z) (q := Q₀ z)
  (fun i => C.testFormGraphEmb (u i)) (fun i => C.testDualGraphEmb (v i))
local notation:max "rankH " z:max u:max v:max => C.plainRankDefect (s := t z) (p := P z) (q := Q₀ z)
  (fun i => C.testFormGraphEmb (u i)) (fun i => C.testDualGraphEmb (v i))

def deRhamContractionRankErrors {k : ℕ} (u : Fin k → testFormSubmodule (V := V)) (v : Fin k → C.testDualCore)
    (z : Z) (g : Q) (ε : ℝ) : Prop :=
  ‖S z g-rankS z u v‖≤ε ∧ ‖H z g-rankH z u v‖≤ε

local notation:max "Errors " u:max v:max z:max g:max ε:max => C.deRhamContractionRankErrors t a p q ht ha hp hq hp1 hq1 hz u v z g ε

def deRhamContractionRankPropagation (E : Z → Set Z) : Prop :=
  ∀ z₀ g₀ ε, 0<ε → ∃ δ>0, ∀ {k : ℕ} (u : Fin k → testFormSubmodule (V := V)) (v : Fin k → C.testDualCore),
    Errors u v z₀ g₀ δ →
      ∀ᶠ w : Z × Q in 𝓝 (z₀,g₀), w.1 ∈ E z₀ → Errors u v w.1 w.2 ε

local notation:max "Propagates " E:max => C.deRhamContractionRankPropagation t a p q ht ha hp hq hp1 hq1 hz E

omit [IsTopologicalGroup Q] in
theorem deRhamContractionRankPropagation_union (E E' : Z → Set Z)
    (hE : Propagates E) (hE' : Propagates E') :
    Propagates (fun z => E z ∪ E' z) := by
  intro z₀ g₀ ε hε
  obtain ⟨δ,hδ,h⟩ := hE z₀ g₀ ε hε
  obtain ⟨δ',hδ',h'⟩ := hE' z₀ g₀ ε hε
  refine ⟨min δ δ',lt_min hδ hδ',fun u v huv => ?_⟩
  have hl := h u v ⟨huv.1.trans (min_le_left _ _),huv.2.trans (min_le_left _ _)⟩
  have hr := h' u v ⟨huv.1.trans (min_le_right _ _),huv.2.trans (min_le_right _ _)⟩
  filter_upwards [hl,hr] with w hw hw' hm
  exact hm.elim hw hw'

omit [IsTopologicalGroup Q] in
private theorem deRhamFieldContraction_rank_error (z : Z) (g : Q) {k : ℕ}
    (u : Fin k → testFormSubmodule (V := V)) (v : Fin k → C.testDualCore) {δ : ℝ}
    (hS : ‖S z g-rankS z u v‖≤δ) (hH : ‖H z g-rankH z u v‖≤δ) :
    ‖T z g-∑ i,((F).fiberPair z).rankOne ((F).R.emb z (u i)) ((F).L.emb z (v i))‖≤3*δ := by
  have hm := C.deRhamFieldContractionDefect_module t a p q ht ha hp hq hp1 hq1 hz hM ht₁ ht₂ z g
  have hright := C.deRhamFieldContractionDefect_right t a p q ht ha hp hq hp1 hq1 hz hM ht₁ ht₂ z g
  have hleft := C.plainGraph_left_matrix (q := Q₀ z) (ENNReal.one_lt_ofReal.mpr (hp1 z)) ENNReal.ofReal_ne_top
    _ hm _ _ hright
  exact C.plainGraph_pair_rank_error (q := Q₀ z) (ENNReal.one_lt_ofReal.mpr (hp1 z)) ENNReal.ofReal_ne_top
    (fun i => C.testFormGraphEmb (u i)) (fun i => C.testDualGraphEmb (v i))
    _ _ _ hright hleft hS hH

omit [IsTopologicalGroup Q] in
theorem deRhamFieldContractionDefect_localRank
    (E : Z → Set Z) (hE : Propagates E) (hCover : ∀ z₀, E z₀ ∈ 𝓝 z₀)
    (g₀ : Q) (z₀ : Z) {ε : ℝ} (hε : 0<ε) :
    ∃ (U : Set Z), IsOpen U ∧ z₀∈U ∧ ∃ W ∈ 𝓝 g₀,
      ∃ (k : ℕ) (u : Fin k → (F).R.Core) (v : Fin k → (F).L.Core), ∀ z ∈ U, ∀ g ∈ W,
        ‖T z g-∑ i,((F).fiberPair z).rankOne ((F).R.emb z (u i)) ((F).L.emb z (v i))‖≤ε := by
  let e := ε/3
  have he : 0<e := div_pos hε (by norm_num)
  obtain ⟨δ,hδ,hprop⟩ := hE z₀ g₀ e he
  have hAnti : AnticommutatorOn (C.Edom (t z₀) (P z₀)) (S z₀ g₀) (H z₀ g₀) := by
    intro x hx
    let y : C.Edom (t z₀) (P z₀) := ⟨x,hx⟩
    exact (C.deRhamFieldContractionDefect_right t a p q ht ha hp hq hp1 hq1 hz hM ht₁ ht₂ z₀ g₀ y) ▸
      ((T z₀ g₀).2 y).property
  obtain ⟨k,u,v,hS,hH⟩ := C.plainGraph_regularizedRank_approx (q := Q₀ z₀)
    (ENNReal.one_lt_ofReal.mpr (hp1 z₀)) ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top _ _ hAnti
    (C.deRhamContractionGroupFirst_compact ENNReal.ofReal_ne_top (a z₀) n (hA z₀) (hz z₀) g₀)
    (C.deRhamContractionGroupSecond_compact ENNReal.ofReal_ne_top (a z₀) n (hA z₀) (hz z₀) g₀) δ hδ
  have h := (((continuous_fst : Continuous (Prod.fst : Z × Q → Z)).tendsto (z₀,g₀)).eventually
    (hCover z₀)).mp (hprop u v ⟨hS,hH⟩)
  obtain ⟨U,W,hU,hzU,hW,hgW,hle⟩ := mem_nhds_prod_iff'.mp h
  refine ⟨U,hU,hzU,W,hW.mem_nhds hgW,k,u,v,?_⟩
  intro z hzu g hgw
  have hRank := hle (show (z,g)∈U ×ˢ W from ⟨hzu,hgw⟩)
  exact (C.deRhamFieldContraction_rank_error t a p q ht ha hp hq hp1 hq1 hz hM ht₁ ht₂ z g u v
    hRank.1 hRank.2).trans_eq (by dsimp [e]; ring)

omit [IsTopologicalGroup Q] in
theorem deRhamFieldContractionDefect (E : Z → Set Z) (hE : Propagates E) (hCover : ∀ z₀, E z₀ ∈ 𝓝 z₀) :
    FieldPair.ContinuousCompactDefect ((A).sectionCovariance (F)) (J).sectionOp := by
  have hl := C.deRhamFieldContractionDefect_localRank t a p q ht ha hp hq hp1 hq1 hz hM ht₁ ht₂ E hE hCover
  refine ⟨(J).evaluates.moduleOperator (J).module_fiber,fun g => ?_,continuous_iff_continuousAt.mpr (fun g => ?_)⟩
  · refine (J).defect_compact A g (fun z ε hε => ?_)
    obtain ⟨U,hU,hz,W,hW,k,u,v,h⟩ := hl g z hε
    exact ⟨U,hU,hz,k,u,v,fun w hw => h w hw g (mem_of_mem_nhds hW)⟩
  · exact (J).defect_continuousAt A g (fun z _ hε => hl g z hε)

end Bost.Lafforgue.Chart
