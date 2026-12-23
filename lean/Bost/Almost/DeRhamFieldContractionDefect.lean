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


section FixedTwist

local notation:max "X " z:max => C.wLp (t z) (P z)

omit [TopologicalSpace Z] [CompactSpace Z] [T2Space Z] [IsTopologicalGroup Q] in
private theorem contractionRankDifference_op (z : Z) (G : C.CompatibleOperator) (R : C.AmbientFormOperator)
    (U : X z →L[ℂ] X z)
    (hT : G.op (t z+a z) (P z) (hz z).2.2 = C.thetaConjugateForm (a := a z) U) :
    (G.sub ((R.shift (a z)).toCompatible)).op (t z+a z) (P z) (hz z).2.2 =
      C.thetaConjugateForm (a := a z) (U-R.op (t z) (P z) ENNReal.ofReal_ne_top) := by
  change G.op (t z+a z) (P z) (hz z).2.2-
    (R.shift (a z)).toAllWeight.op (t z+a z) (P z) ENNReal.ofReal_ne_top = _
  rw [hT,AmbientFormOperator.shift_op_thetaConjugate C]
  exact (C.thetaConjugateForm_sub (a := a z) _ _).symm

private theorem exists_contractionRankMargins {ε K D : ℝ} (hε : 0<ε) (hK : 1≤K) (hD : 1≤D) :
    ∃ e η : ℝ, 0<e ∧ 0<η ∧ K*(D*(3*e))<η ∧ e+D*η≤ε := by
  have hk : 0<K := zero_lt_one.trans_le hK
  have hd : 0<D := zero_lt_one.trans_le hD
  let η := ε/(2*D)
  let e := η/(4*K*D)
  have hη : 0<η := div_pos hε (by positivity)
  have he : 0<e := div_pos hη (by positivity)
  refine ⟨e,η,he,hη,?_,?_⟩
  · rw [show K*(D*(3*e))=3*η/4 by dsimp [e]; field_simp [hk.ne',hd.ne']]
    linarith
  · have hηε : η≤ε/2 := by
      apply (div_le_iff₀ (by positivity)).mpr
      nlinarith [mul_le_mul_of_nonneg_left hD hε.le]
    have heη : e≤η := by
      apply (div_le_iff₀ (by positivity)).mpr
      have hKD := mul_le_mul hK hD zero_le_one hk.le
      nlinarith [mul_le_mul_of_nonneg_left hKD hη.le]
    have hηD : D*η=ε/2 := by dsimp [η]; field_simp [hd.ne']
    linarith

include ht ha hp hp1 in
omit [CompactSpace Z] [T2Space Z] [IsTopologicalGroup Q] in
private theorem deRhamContractionRankPropagation_fixedTwist_one
    (L : ∀ z, Q → X z →L[ℂ] X z) (Lₙ : ∀ z, ℕ → Q → X z →L[ℂ] X z)
    (Fₙ : ℝ → ℕ → Q → C.CompatibleOperator)
    (hL : ∀ z, Continuous (L z))
    (hF : ∀ z N g, (Fₙ (a z) N g).op (t z+a z) (P z) (hz z).2.2=
      C.thetaConjugateForm (a := a z) (Lₙ z N g))
    (hApx : ∀ g₀ ε, 0<ε → ∃ N, ∀ᶠ g in 𝓝 g₀, ∀ z, ‖L z g-Lₙ z N g‖ ≤ ε)
    (hBound : ∀ β N (R : C.CompatibleOperator) g₀ x, C.interpRegion x →
      ∃ M ≥ 0, ∀ᶠ g in 𝓝 g₀, ((Fₙ β N g).sub R).normAt C x ≤ M)
    (z₀ : Z) (g₀ : Q) (ε : ℝ) (hε : 0<ε) :
    ∃ δ>0, ∀ R : C.AmbientFormOperator, ‖L z₀ g₀-R.op (t z₀) (P z₀) ENNReal.ofReal_ne_top‖≤δ →
      ∀ᶠ w : Z × Q in 𝓝 (z₀,g₀), a w.1=a z₀ → ‖L w.1 w.2-R.op (t w.1) (P w.1) ENNReal.ofReal_ne_top‖≤ε := by
  let v (z : Z) := (t z+a z, (p z)⁻¹)
  have hv : Continuous v := (ht.add ha).prodMk (hp.inv₀ fun z => (zero_lt_one.trans (hp1 z)).ne')
  have hval (z : Z) : v z=(t z+a z,(P z).toReal⁻¹) := by
    simp only [v,ENNReal.toReal_ofReal (zero_lt_one.trans (hp1 z)).le]
  have hv₀ : C.interpRegion (v z₀) := by rw [hval]; exact C.region_interpRegion (hz z₀).2.2
  obtain ⟨d,B,hd,hB,hbox⟩ := C.exists_interpParameter_box (v z₀) hv₀
  let K := 8*Real.exp (4*B)
  let D := (Real.exp |a z₀|)^2
  have hk : 1≤K := by
    dsimp [K]
    linarith [Real.one_le_exp (show 0≤4*B by positivity)]
  have hD : 1≤D := one_le_pow₀ (Real.one_le_exp (abs_nonneg _))
  obtain ⟨e,η,he,_,hb,heε⟩ := exists_contractionRankMargins hε hk hD
  obtain ⟨N,hN⟩ := hApx g₀ e he
  refine ⟨e,he,fun R hR => ?_⟩
  let G (g : Q) := (Fₙ (a z₀) N g).sub ((R.shift (a z₀)).toCompatible)
  have hgroup : ∀ᶠ g in 𝓝 g₀, ‖L z₀ g-L z₀ g₀‖≤e := by
    have hn : Continuous fun g => ‖L z₀ g-L z₀ g₀‖ := ((hL z₀).sub continuous_const).norm
    exact hn.continuousAt.eventually (Iic_mem_nhds (by simpa only [sub_self,norm_zero] using he))
  have hcen : ∀ᶠ g in 𝓝 g₀, (G g).normAt C (v z₀)≤D*(3*e) := by
    filter_upwards [hN,hgroup] with g hg hg'
    rw [hval,CompatibleOperator.normAt_region C _ (hz z₀).2.2]
    change ‖((Fₙ (a z₀) N g).sub ((R.shift (a z₀)).toCompatible)).op _ _ (hz z₀).2.2‖≤_
    rw [C.contractionRankDifference_op t a p hz z₀ _ _ _ (hF z₀ N g)]
    apply (C.thetaConjugateForm_norm_le (a := a z₀) _).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have h₁ : ‖Lₙ z₀ N g-L z₀ g‖≤e := by simpa only [norm_sub_rev] using hg z₀
    have h₂ := (norm_sub_le_norm_sub_add_norm_sub (L z₀ g) (L z₀ g₀) _).trans (add_le_add hg' hR)
    exact (norm_sub_le_norm_sub_add_norm_sub _ (L z₀ g) _).trans
      ((add_le_add h₁ h₂).trans_eq (by ring))
  obtain ⟨d',hd',hsmall⟩ := C.compatibleOperator_normAt_eventually_small g₀ G hd hB hbox
    (by positivity) hb hcen (hBound (a z₀) N ((R.shift (a z₀)).toCompatible) g₀)
  have hV : ∀ᶠ w : Z × Q in 𝓝 (z₀,g₀), v w.1 ∈ interpBox (v z₀) d' :=
    (hv.comp continuous_fst).continuousAt (interpBox_mem_nhds _ hd')
  filter_upwards [hV,(continuous_snd.tendsto (z₀,g₀)).eventually hN,
    (continuous_snd.tendsto (z₀,g₀)).eventually hsmall] with w hw hNw hs hwA
  have heval : G w.2=(Fₙ (a w.1) N w.2).sub ((R.shift (a w.1)).toCompatible) := by simp only [G,hwA]
  have hsmall' := hs (v w.1) hw
  rw [hval,heval,CompatibleOperator.normAt_region C _ (hz w.1).2.2,
    C.contractionRankDifference_op t a p hz w.1 _ _ _ (hF w.1 N w.2)] at hsmall'
  have hR' := (C.norm_le_thetaConjugateForm (a := a w.1) (Lₙ w.1 N w.2-R.op (t w.1) (P w.1) ENNReal.ofReal_ne_top)).trans
    (mul_le_mul_of_nonneg_left hsmall' (by positivity))
  rw [hwA] at hR'
  exact (norm_sub_le_norm_sub_add_norm_sub _ (Lₙ w.1 N w.2) _).trans
    ((add_le_add (hNw w.1) hR').trans heε)

private theorem continuous_unitSection {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    (f : α → β) (hf : Continuous fun w : Unit × α => f w.2) : Continuous f :=
  hf.comp (Continuous.prodMk_right ())

include hM ht₂ in
theorem deRhamContractionRankPropagation_fixedTwist : Propagates (fun z => {w | a w=a z}) := by
  intro z₀ g₀ ε hε
  have hc (z : Z) : Continuous (fun g => S z g) ∧ Continuous (fun g => H z g) := by
    have h := C.deRhamContractionGroup_parameterContinuous (Z := Unit) (fun _ => a z) continuous_const
      (t z) (p z) (q z) (hp1 z) (hq1 z) n (fun _ => hz z) (fun _ => hA z)
    exact ⟨continuous_unitSection _ h.1,continuous_unitSection _ h.2⟩
  have hApx (g : Q) (e : ℝ) (he : 0<e) :=
    C.deRhamFieldContractionDefect_polynomial_approx t a p q ht ha hp hq hp1 hq1 hz hM ht₂ g he
  have hb₁ (β : ℝ) (N : ℕ) (R : C.CompatibleOperator) (g : Q) (x : ℝ × ℝ) (hx : C.interpRegion x) :
      ∃ K ≥ 0, ∀ᶠ k in 𝓝 g, ((C.contractionGroupFirstPolynomial β n N k).sub R).normAt C x≤K := by
    let : Fact (1 ≤ interpExponent x.2) := ⟨(interpExponent_one_lt hx.1.1 hx.1.2).le⟩
    obtain ⟨K,hK,hb⟩ := C.contractionGroupFirstPolynomial_cornerBound (C.interpRegion_region hx) g β n N R
    exact ⟨K,hK,hb.mono fun k hk => by rw [CompatibleOperator.normAt_eq C _ hx]; exact hk⟩
  have hb₂ (β : ℝ) (N : ℕ) (R : C.CompatibleOperator) (g : Q) (x : ℝ × ℝ) (hx : C.interpRegion x) :
      ∃ K ≥ 0, ∀ᶠ k in 𝓝 g, ((C.contractionGroupSecondPolynomial β n N k).sub R).normAt C x≤K := by
    let : Fact (1 ≤ interpExponent x.2) := ⟨(interpExponent_one_lt hx.1.1 hx.1.2).le⟩
    obtain ⟨K,hK,hb⟩ := C.contractionGroupSecondPolynomial_cornerBound (C.interpRegion_region hx) g β n N R
    exact ⟨K,hK,hb.mono fun k hk => by rw [CompatibleOperator.normAt_eq C _ hx]; exact hk⟩
  obtain ⟨e₁,he₁,h₁⟩ := C.deRhamContractionRankPropagation_fixedTwist_one t a p ht ha hp hp1 hz
    (fun z g => S z g) (fun z N => C.contractionGroupFirstNative (hz z) n N)
    (fun β N => C.contractionGroupFirstPolynomial β n N) (fun z => (hc z).1)
    (fun z N g => C.contractionGroupFirstPolynomial_op (hz z) n N g)
    (fun g e he => by
      obtain ⟨N,U,hU,h⟩ := hApx g e he
      exact ⟨N,Filter.mem_of_superset hU fun k hk z => (h k hk z).1⟩) hb₁ z₀ g₀ ε hε
  obtain ⟨e₂,he₂,h₂⟩ := C.deRhamContractionRankPropagation_fixedTwist_one t a p ht ha hp hp1 hz
    (fun z g => H z g) (fun z N => C.contractionGroupSecondNative (hz z) n N)
    (fun β N => C.contractionGroupSecondPolynomial β n N) (fun z => (hc z).2)
    (fun z N g => C.contractionGroupSecondPolynomial_op (hz z) n N g)
    (fun g e he => by
      obtain ⟨N,U,hU,h⟩ := hApx g e he
      exact ⟨N,Filter.mem_of_superset hU fun k hk z => (h k hk z).2⟩) hb₂ z₀ g₀ ε hε
  refine ⟨min e₁ e₂,lt_min he₁ he₂,fun u v h => ?_⟩
  have ha₁ := h₁ (C.ambientGraphRank u v) (by
    rw [C.ambientGraphRank_op (q := Q₀ z₀) (u := u) (b := v) (hp := ENNReal.ofReal_ne_top)]
    exact h.1.trans (min_le_left _ _))
  have ha₂ := h₂ (C.ambientGraphRankDefect u v) (by
    rw [C.ambientGraphRankDefect_op (q := Q₀ z₀) (u := u) (b := v) (hp := ENNReal.ofReal_ne_top)]
    exact h.2.trans (min_le_right _ _))
  filter_upwards [ha₁,ha₂] with w hw₁ hw₂ hw
  exact ⟨by simpa only [C.ambientGraphRank_op (q := Q₀ w.1) (u := u) (b := v) (hp := ENNReal.ofReal_ne_top)] using hw₁ hw,
    by simpa only [C.ambientGraphRankDefect_op (q := Q₀ w.1) (u := u) (b := v) (hp := ENNReal.ofReal_ne_top)] using hw₂ hw⟩

end FixedTwist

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
omit [CompactSpace Z] [T2Space Z] [∀ z, Fact (1 ≤ ENNReal.ofReal (p z))] [∀ z, Fact (1 ≤ ENNReal.ofReal (q z))]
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

theorem deRhamFieldContractionDefect_threeStage {β r l m : ℝ}
    (hPath : ∀ z, a z=β ∨ t z=r ∧ p z=l ∧ q z=m) :
    FieldPair.ContinuousCompactDefect ((A).sectionCovariance (F)) (J).sectionOp := by
  let E (z : Z) := {w | a w=a z}
  let E' (z : Z) := {w | t w=t z ∧ p w=p z ∧ q w=q z}
  have hE : Propagates E := C.deRhamContractionRankPropagation_fixedTwist
    t a p q ht ha hp hq hp1 hq1 hz hM ht₂
  have hE' : Propagates E' := C.deRhamContractionRankPropagation_fixedWeight t a p q ht ha hp hq hp1 hq1 hz
  exact C.deRhamFieldContractionDefect t a p q ht ha hp hq hp1 hq1 hz hM ht₁ ht₂
    (fun z => E z ∪ E' z) (C.deRhamContractionRankPropagation_union t a p q ht ha hp hq hp1 hq1 hz E E' hE hE')
    (deRhamContraction_fixedTwist_or_fixedWeight_nhds t a p q ht ha hp hq hPath)

end Bost.Lafforgue.Chart
