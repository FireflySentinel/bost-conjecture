module

public import Bost.Almost.DeRhamFieldDifferentialDefectBase
public import Bost.Almost.DeRhamDifferentialRankBox

@[expose] public noncomputable section

open Set Filter Topology MeasureTheory ContinuousLinearMap
open scoped ENNReal
open Bost.Analytic Bost.Analytic.BanachPair Bost.LocallyCompact

namespace Bost.Lafforgue

namespace Chart

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
    [MulAction Q V] (C : Chart V Q)
    {Z : Type} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
    (t a p q : Z → ℝ) (ht : Continuous t) (ha : Continuous a) (hp : Continuous p) (hq : Continuous q)
    (hp1 : ∀ z, 1 < p z) (hq1 : ∀ z, 1 < q z)
    [∀ z, Fact (1 ≤ ENNReal.ofReal (p z))] [∀ z, Fact (1 ≤ ENNReal.ofReal (q z))]
    [∀ z, (ENNReal.ofReal (p z)).HolderConjugate (ENNReal.ofReal (q z))]
    {M : ℝ} (hM : 0 ≤ M) (ht₁ : ∀ z, 0 ≤ t z) (ht₂ : ∀ z, t z ≤ M)

local instance expLeftDifferentialLocal : ∀ z, Fact (1 ≤ ENNReal.ofReal ((leftJWeight t q hq1 z).2.val)) :=
  fun z => ⟨ENNReal.one_le_ofReal.mpr (hq1 z).le⟩

local instance expMixedDifferentialLocal : ∀ z, (ENNReal.ofReal (p z)).HolderConjugate
    (ENNReal.ofReal ((leftJWeight t q hq1 z).2.val)) :=
  fun z => inferInstanceAs ((ENNReal.ofReal (p z)).HolderConjugate (ENNReal.ofReal (q z)))

local instance expPairDifferentialLocal : ∀ z, (ENNReal.ofReal ((leftJRightWeight t p hp1 z).2.val)).HolderConjugate
    (ENNReal.ofReal ((leftJWeight t q hq1 z).2.val)) :=
  fun z => inferInstanceAs ((ENNReal.ofReal (p z)).HolderConjugate (ENNReal.ofReal (q z)))

local notation "F" => C.deRhamChainField t p q ht hp hq hp1 hq1
local notation "D" => C.deRhamFieldCorrectedDifferential t a p q ht ha hp hq hp1 hq1
local notation "n" => C.deRhamCorrectionCount t a p q ht ha hp hq hp1 hq1
local notation:max "hG" z:max => C.deRhamFieldGraphBound t a p q ht ha hp hq hp1 hq1 z
local notation:max "hA" z:max => C.deRhamFieldAmbientBound t a p q ht ha hp hq hp1 hq1 z
local notation "A" => C.deRhamFieldAction (leftJRightWeight t p hp1) (leftJWeight t q hq1)
  (ht.prodMk (hp.subtype_mk fun z => zero_lt_one.trans (hp1 z))) (continuous_leftJWeight t q ht hq hq1)
  (fun _ => rfl) hM ht₁ ht₂

local notation:max "P" z:max => ENNReal.ofReal (p z)
local notation:max "Q₀" z:max => ENNReal.ofReal (q z)
local notation:max "S" z:max g:max => C.deRhamDifferentialGroupFirst (t := t z) (p := P z) ENNReal.ofReal_ne_top (a z) n (hA z) g
local notation:max "H" z:max g:max => C.deRhamDifferentialGroupSecond (t := t z) (p := P z) ENNReal.ofReal_ne_top (a z) n (hA z) g
local notation:max "T" z:max g:max => FieldPair.OperatorFamily.fiberDefect A D z g

theorem deRhamFieldDifferentialDefect_localRank (g₀ : Q) (z₀ : Z) {ε : ℝ} (hε : 0 < ε) :
    ∃ (U : Set Z), IsOpen U ∧ z₀ ∈ U ∧ ∃ W ∈ 𝓝 g₀,
      ∃ (m : ℕ) (u : Fin m → (F).R.Core) (b : Fin m → (F).L.Core),
      ∀ z ∈ U, ∀ g ∈ W,
        ‖T z g-∑ i, ((F).fiberPair z).rankOne ((F).R.emb z (u i)) ((F).L.emb z (b i))‖ ≤ ε := by
  let o : ℝ × ℝ := (t z₀,(p z₀)⁻¹)
  have ho : allWeightRegion o :=
    ⟨inv_pos.mpr (zero_lt_one.trans (hp1 z₀)),inv_lt_one_of_one_lt₀ (hp1 z₀)⟩
  obtain ⟨δ,L,hδ,hL,hbox⟩ := exists_allWeightParameter_box o ho
  let K := 8*Real.exp (4*L)
  let e := ε/(36*K)
  have hK : 0 < K := by dsimp [K]; positivity
  have hK1 : 1 ≤ K := by
    have he := Real.one_le_exp (show 0 ≤ 4*L by positivity)
    dsimp [K]
    linarith
  have he : 0 < e := div_pos hε (by positivity)
  have he' : K*(3*e) < ε/6 := by dsimp [e]; field_simp; linarith
  have hanti : AnticommutatorOn (C.Edom (t z₀) (P z₀)) (S z₀ g₀) (H z₀ g₀) := by
    intro x hx
    let y : C.Edom (t z₀) (P z₀) := ⟨x,hx⟩
    exact (C.deRhamFieldDifferentialDefect_right t a p q ht ha hp hq hp1 hq1 hM ht₁ ht₂ z₀ g₀ y) ▸
      ((T z₀ g₀).2 y).property
  obtain ⟨m,u,b,hS₀,hH₀⟩ := C.plainGraph_regularizedRank_approx (q := Q₀ z₀)
    (ENNReal.one_lt_ofReal.mpr (hp1 z₀)) ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top _ _ hanti
    (C.deRhamDifferentialGroupFirst_compact (ENNReal.one_lt_ofReal.mpr (hp1 z₀))
      ENNReal.ofReal_ne_top (a z₀) n (hA z₀) g₀)
    (C.deRhamDifferentialGroupSecond_compact (ENNReal.one_lt_ofReal.mpr (hp1 z₀))
      ENNReal.ofReal_ne_top (a z₀) n (hA z₀) g₀) e he
  obtain ⟨N,U,hU,hpoly⟩ := C.deRhamFieldDifferentialDefect_polynomial_approx t a p q ht ha hp hq hp1 hq1
    hM ht₁ ht₂ g₀ he
  let Sₚ (w : ℝ × Q) := C.differentialGroupFirstPolynomial w.1 n N w.2
  let Hₚ (w : ℝ × Q) := C.differentialGroupSecondPolynomial w.1 n N w.2
  let f (w : ℝ × Q) := ((Sₚ w).sub (C.ambientGraphRank u b)).toAllWeight
  let h (w : ℝ × Q) := ((Hₚ w).sub (C.ambientGraphRankDefect u b)).toAllWeight
  let w₀ := (a z₀,g₀)
  have hSM := (hpoly g₀ (mem_of_mem_nhds hU) z₀).1
  have hHM := (hpoly g₀ (mem_of_mem_nhds hU) z₀).2
  have hSM' := (norm_sub_le_norm_sub_add_norm_sub (Sₚ w₀ |>.op (t z₀) (P z₀) ENNReal.ofReal_ne_top)
      (S z₀ g₀) _).trans (add_le_add ((norm_sub_rev _ _).trans_le hSM) hS₀)
  have hHM' := (norm_sub_le_norm_sub_add_norm_sub (Hₚ w₀ |>.op (t z₀) (P z₀) ENNReal.ofReal_ne_top)
      (H z₀ g₀) _).trans (add_le_add ((norm_sub_rev _ _).trans_le hHM) hH₀)
  have ho' : o = (t z₀,(P z₀).toReal⁻¹) := by
    simp [o,ENNReal.toReal_ofReal (zero_lt_one.trans (hp1 z₀)).le]
  obtain ⟨δ',hδ',hsmall⟩ := C.differentialGroupRank_eventually_small (q₀ := Q₀ z₀) n N u b
    (ENNReal.one_lt_ofReal.mpr (hp1 z₀)) ENNReal.ofReal_ne_top g₀ hδ hL (ho' ▸ hbox) (ho' ▸ ho) he he' hSM' hHM'
  rw [← ho'] at hsmall
  let v (z : Z) : ℝ × ℝ := (t z,(p z)⁻¹)
  have hv : ∀ᶠ z in 𝓝 z₀, v z ∈ interpBox o δ' := by
    have ht' : Continuous fun z => |t z-t z₀| := (ht.sub continuous_const).abs
    have hp' : Continuous fun z => |(p z)⁻¹-(p z₀)⁻¹| :=
      ((hp.inv₀ fun z => (zero_lt_one.trans (hp1 z)).ne').sub continuous_const).abs
    have ht'' := ht'.continuousAt.eventually_lt_const (show |t z₀-t z₀| < δ' by simpa using hδ')
    have hp'' := hp'.continuousAt.eventually_lt_const (show |(p z₀)⁻¹-(p z₀)⁻¹| < δ' by simpa using hδ')
    exact (ht''.and hp'').mono fun z hz => ⟨hz.1.le,hz.2.le⟩
  let F₀ (x : Z × Q) := (a x.1,x.2)
  have hF₀ : Continuous F₀ := (ha.comp continuous_fst).prodMk continuous_snd
  have hv' := (continuous_fst.tendsto (z₀,g₀)).eventually hv
  have hs' := (hF₀.tendsto (z₀,g₀)).eventually hsmall
  have hnbh : ∀ᶠ w : Z × Q in 𝓝 (z₀,g₀), v w.1 ∈ interpBox o δ' ∧
      ∀ x ∈ interpBox o δ', (f (F₀ w)).normAt C x ≤ ε/6 ∧ (h (F₀ w)).normAt C x ≤ ε/6 :=
    hv'.and hs'
  obtain ⟨U',W,hU',hz₀,hW,hg₀,hUW⟩ := mem_nhds_prod_iff'.mp hnbh
  refine ⟨U',hU',hz₀,W ∩ U,inter_mem (hW.mem_nhds hg₀) hU,m,u,b,?_⟩
  intro z hz g hg
  have hnb := hUW (show (z,g) ∈ U' ×ˢ W from ⟨hz,hg.1⟩)
  have hc := hnb.2 (v z) hnb.1
  have hvz : v z = (t z,(P z).toReal⁻¹) := by
    simp [v,ENNReal.toReal_ofReal (zero_lt_one.trans (hp1 z)).le]
  rw [hvz,AllWeightOperator.normAt_of_weights C ENNReal.ofReal_ne_top _
    (ENNReal.one_lt_ofReal.mpr (hp1 z)),AllWeightOperator.normAt_of_weights C ENNReal.ofReal_ne_top _
    (ENNReal.one_lt_ofReal.mpr (hp1 z))] at hc
  obtain ⟨hSₚ,hHₚ⟩ := C.allWeightGraphRank_error (q := Q₀ z) (hp := ENNReal.ofReal_ne_top) (u := u) (b := b)
    (Sₚ (a z,g)) (Hₚ (a z,g)) hc.1 hc.2
  have hbnd : e+ε/6 ≤ ε/3 := by
    have he₀ : e ≤ ε/6 := (div_le_iff₀ (by positivity)).mpr (by nlinarith [mul_le_mul_of_nonneg_left hK1 hε.le])
    linarith
  have hS' := (norm_sub_le_norm_sub_add_norm_sub (S z g) ((Sₚ (a z,g)).op (t z) (P z) ENNReal.ofReal_ne_top) _).trans
    ((add_le_add (hpoly g hg.2 z).1 hSₚ).trans hbnd)
  have hH' := (norm_sub_le_norm_sub_add_norm_sub (H z g) ((Hₚ (a z,g)).op (t z) (P z) ENNReal.ofReal_ne_top) _).trans
    ((add_le_add (hpoly g hg.2 z).2 hHₚ).trans hbnd)
  exact (C.deRhamFieldDifferentialDefect_rank_error t a p q ht ha hp hq hp1 hq1 hM ht₁ ht₂ z g u b
    hS' hH').trans_eq (by ring)

theorem deRhamFieldDifferentialDefect :
    FieldPair.ContinuousCompactDefect ((A).sectionCovariance (F)) (D).sectionOp := by
  have hl := C.deRhamFieldDifferentialDefect_localRank t a p q ht ha hp hq hp1 hq1 hM ht₁ ht₂
  refine ⟨(D).evaluates.moduleOperator (D).module_fiber,fun g => ?_,continuous_iff_continuousAt.mpr (fun g => ?_)⟩
  · refine (D).defect_compact A g (fun z ε hε => ?_)
    obtain ⟨U,hU,hz,W,hW,m,x,y,hxy⟩ := hl g z hε
    exact ⟨U,hU,hz,m,x,y,fun w hw => hxy w hw g (mem_of_mem_nhds hW)⟩
  · exact (D).defect_continuousAt A g (fun z ε hε => hl g z hε)

end Chart
end Bost.Lafforgue
