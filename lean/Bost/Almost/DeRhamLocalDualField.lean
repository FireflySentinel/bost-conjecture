module
public import Bost.Almost.DeRhamLocalDualRaw
public import Bost.Almost.DeRhamLocalField
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal
namespace Bost.Lafforgue.Chart

theorem exists_eventually_norm_sub_lt {Z ι : Type*} [TopologicalSpace Z] {F : Z → Type*}
    [∀ z, SeminormedAddCommGroup (F z)] (x : ∀ z, F z) (e : ∀ z, ι → F z) (z₀ : Z) (hd : DenseRange (e z₀))
    (r : ι → Z → ℝ) (hn : ∀ d z, ‖x z-e z d‖ = r d z) (hc : ∀ d, Tendsto (r d) (𝓝 z₀) (𝓝 (r d z₀)))
    (ε : ℝ) (hε : 0 < ε) : ∃ d, ∀ᶠ z in 𝓝 z₀, ‖x z-e z d‖ < ε := by
  obtain ⟨d,hd'⟩ := hd.exists_dist_lt (x z₀) hε
  rw [dist_eq_norm,hn] at hd'
  exact ⟨d,((hc d).eventually_lt_const hd').mono fun z hz => (hn d z).symm ▸ hz⟩

theorem submodulePair_norm_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (D : Submodule ℂ (E × E)) (u v : D) :
    ‖u-v‖ = max ‖u.val.1-v.val.1‖ ‖u.val.2-v.val.2‖ := rfl

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V] (C : Chart V Q)
    {Z : Type*} [TopologicalSpace Z] [CompactSpace Z]
    (t p q : Z → ℝ) (ht : Continuous t) (hq : Continuous q)
    (hp1 : ∀ z, 1 < p z) (hq1 : ∀ z, 1 < q z)
    [∀ z, Fact (1 ≤ ENNReal.ofReal (p z))] [∀ z, Fact (1 ≤ ENNReal.ofReal (q z))]
    [∀ z, (ENNReal.ofReal (p z)).HolderConjugate (ENNReal.ofReal (q z))]

local notation "P" => fun z => ENNReal.ofReal (p z)
local notation "Q₀" => fun z => ENNReal.ofReal (q z)
local notation "ρ" => leftJRightWeight t p hp1
local notation "σ" => leftJWeight t q hq1
local notation "hσ" => continuous_leftJWeight t q ht hq hq1
local notation "hQ" => fun z => le_of_lt (hq1 z)
local notation "hP" => fun z => ENNReal.one_lt_ofReal.mpr (hp1 z)
local notation "Y" => fun z => C.wLp (-(t z)) (Q₀ z)
local notation "D" => fun z => C.EdomDual (s := t z) (p := P z) (q := Q₀ z)
local notation "emb" => fun z => C.testDualGraphEmb (s := t z) (p := P z) (q := Q₀ z)
local notation "K" => fun z => C.localKDualGraph (s := t z) (q := Q₀ z) (hP z) ENNReal.ofReal_ne_top
local notation "W" => fun z => C.wedgeDualGraph (s := t z) (q := Q₀ z) (hP z) ENNReal.ofReal_ne_top

local instance localDualGraphSeminorm (z : Z) : SeminormedAddCommGroup (D z) := Submodule.seminormedAddCommGroup (D z)
local instance localDualGraphNorm (z : Z) : NormedAddCommGroup (D z) := Submodule.normedAddCommGroup (D z)
local instance localDualGraphSpace (z : Z) : NormedSpace ℂ (D z) := Submodule.normedSpace (D z)

omit [CompactSpace Z] in
theorem localKDualGraph_raw_first (y : C.testDualCore) (z : Z) :
    (((K z (emb z y)).val.1 : C.Amb) : V → Lam V) =ᵐ[C.vol]
      (C.localKRawSection t p q hp1 hq1 y.val.1).raw z := by
  have h := congrArg Prod.fst (C.localKDualGraph_val (hP z) ENNReal.ofReal_ne_top (emb z y))
  exact EventuallyEq.of_eq (congrArg (fun u : Y z => ((u : C.Amb) : V → Lam V)) h)

omit [CompactSpace Z] in
theorem localKDualGraph_raw_second (y : C.testDualCore) (z : Z) :
    (((K z (emb z y)).val.2 : C.Amb) : V → Lam V) =ᵐ[C.vol]
      (C.localKRawSecond t p q ht hq hp1 hq1 y).raw z := by
  let a := (emb z y).val.1
  let b := (emb z y).val.2
  let et := C.formTranspose (q := Q₀ z) (hP z) ENNReal.ofReal_ne_top (C.EOp (s := t z) ENNReal.ofReal_ne_top)
  let kt := C.formTranspose (q := Q₀ z) (hP z) ENNReal.ofReal_ne_top (C.KOp (s := t z) ENNReal.ofReal_ne_top)
  have he : (K z (emb z y)).val.2 = a-et a-kt b :=
    congrArg Prod.snd (C.localKDualGraph_val (hP z) ENNReal.ofReal_ne_top (emb z y))
  have ha := C.testWeighted_coe (t := -(t z)) (p := Q₀ z) y.val.1
  have hb : ((et a : C.Amb) : V → Lam V) =ᵐ[C.vol] (C.localERawSection t p q hp1 hq1 y.val.1).raw z := EventuallyEq.rfl
  have hc : ((kt b : C.Amb) : V → Lam V) =ᵐ[C.vol] (C.localKRawSection t p q hp1 hq1 y.val.2).raw z := EventuallyEq.rfl
  have hd := C.weightedRaw_sub_ae (C.weightedRaw_sub_ae ha hb) hc
  refine (EventuallyEq.of_eq (congrArg (fun u : Y z => ((u : C.Amb) : V → Lam V)) he)).trans ?_
  simp only [localKRawSecond,raw_sub_eq_aux]
  exact hd

omit [CompactSpace Z] in
theorem localWedgeDualGraph_raw_first (y : C.testDualCore) (z : Z) :
    (((W z (emb z y)).val.1 : C.Amb) : V → Lam V) =ᵐ[C.vol]
      (C.localWedgeRawFirst t q ht hq hq1 y.val.1).raw z := by
  let a := (emb z y).val.1
  have h := congrArg Prod.fst (C.wedgeDualGraph_val (hP z) ENNReal.ofReal_ne_top (emb z y))
  have he := h.trans (C.formTranspose_rhoWedgeOp (hP z) ENNReal.ofReal_ne_top a)
  have ha := C.rhoWedgeAdjointOp_coe a
  have hb := C.testWeighted_coe (t := -(t z)) (p := Q₀ z) y.val.1
  refine (EventuallyEq.of_eq (congrArg (fun u : Y z => ((u : C.Amb) : V → Lam V)) he)).trans (ha.trans ?_)
  filter_upwards [hb] with x hx
  exact congrArg (C.rhoWedgeAdjointField x) hx

omit [CompactSpace Z] in
theorem localWedgeDualGraph_raw_second (y : C.testDualCore) (z : Z) :
    (((W z (emb z y)).val.2 : C.Amb) : V → Lam V) =ᵐ[C.vol]
      (C.localWedgeRawSecond t q ht hq hq1 y).raw z := by
  let a := (emb z y).val.1
  let b := (emb z y).val.2
  let w := C.rhoWedgeAdjointOp (-(t z)) (Q₀ z)
  have he := congrArg Prod.snd (C.wedgeDualGraph_val (hP z) ENNReal.ofReal_ne_top (emb z y))
  have he' : (W z (emb z y)).val.2 = -w (b+w a) := by
    exact he.trans (congrArg Neg.neg ((C.formTranspose_rhoWedgeOp (hP z) ENNReal.ofReal_ne_top _).trans
      (congrArg w (congrArg (b+·) (C.formTranspose_rhoWedgeOp (hP z) ENNReal.ofReal_ne_top a)))))
  have ha := C.rhoWedgeAdjointOp_coe a
  have hb := C.testWeighted_coe (t := -(t z)) (p := Q₀ z) y.val.1
  have hw : ((w a : C.Amb) : V → Lam V) =ᵐ[C.vol] (C.localWedgeRawFirst t q ht hq hq1 y.val.1).raw z := ha.trans
    (hb.mono fun x hx => congrArg (C.rhoWedgeAdjointField x) hx)
  have hc := C.weightedRaw_add_ae (C.testWeighted_coe (t := -(t z)) (p := Q₀ z) y.val.2) hw
  have hd := (C.rhoWedgeAdjointOp_coe (b+w a)).trans (hc.mono fun x hx => congrArg (C.rhoWedgeAdjointField x) hx)
  have hf := C.weightedRaw_smul_ae (-1:ℂ) hd
  refine (EventuallyEq.of_eq (congrArg (fun u : Y z => ((u : C.Amb) : V → Lam V)) he')).trans ?_
  simp only [neg_one_smul] at hf
  exact hf

def localDualGraphDistance (T : ∀ z, D z →L[ℂ] D z) (y d : C.testDualCore) (z : Z) : ℝ :=
  let u := (T z (emb z y)).val
  let v := (emb z d).val
  max ‖u.1-v.1‖ ‖u.2-v.2‖

omit [CompactSpace Z] in
theorem localDualGraphDistance_norm (T : ∀ z, D z →L[ℂ] D z) (y d : C.testDualCore)
    (A H : C.WeightedRawSection σ)
    (hA : ∀ z, (((T z (emb z y)).val.1 : C.Amb) : V → Lam V) =ᵐ[C.vol] A.raw z)
    (hH : ∀ z, (((T z (emb z y)).val.2 : C.Amb) : V → Lam V) =ᵐ[C.vol] H.raw z) (z : Z) :
    C.localDualGraphDistance t p q T y d z =
      max (C.testWeightedNorm (A.raw z-C.frmT d.val.1.val) (σ z))
        (C.testWeightedNorm (H.raw z-C.frmT d.val.2.val) (σ z)) := by
  let u := (T z (emb z y)).val
  let v := (emb z d).val
  have he₁ : ((v.1 : C.Amb) : V → Lam V) =ᵐ[C.vol] C.frmT d.val.1.val :=
    C.pt_coe_ambOf (C.pt_isTest_continuous d.val.1.val d.val.1.property).aestronglyMeasurable
  have he₂ : ((v.2 : C.Amb) : V → Lam V) =ᵐ[C.vol] C.frmT d.val.2.val :=
    C.pt_coe_ambOf (C.pt_isTest_continuous d.val.2.val d.val.2.property).aestronglyMeasurable
  exact congrArg₂ max (C.weightedRaw_norm (C.weightedRaw_sub_ae (hA z) he₁))
    (C.weightedRaw_norm (C.weightedRaw_sub_ae (hH z) he₂))

omit [CompactSpace Z] in
include ht hq in
theorem localDualGraphDistance_continuous (T : ∀ z, D z →L[ℂ] D z) (y d : C.testDualCore)
    (A H : C.WeightedRawSection σ)
    (hA : ∀ z, (((T z (emb z y)).val.1 : C.Amb) : V → Lam V) =ᵐ[C.vol] A.raw z)
    (hH : ∀ z, (((T z (emb z y)).val.2 : C.Amb) : V → Lam V) =ᵐ[C.vol] H.raw z) (z₀ : Z) :
    Tendsto (C.localDualGraphDistance t p q T y d) (𝓝 z₀) (𝓝 (C.localDualGraphDistance t p q T y d z₀)) := by
  let U := A.sub (C.rawTestConstant t q hq1 d.val.1) hσ hQ
  let V' := H.sub (C.rawTestConstant t q hq1 d.val.2) hσ hQ
  have he (z : Z) : C.localDualGraphDistance t p q T y d z =
      max (C.testWeightedNorm (U.raw z) (σ z)) (C.testWeightedNorm (V'.raw z) (σ z)) := by
    exact (C.localDualGraphDistance_norm t p q hq1 T y d A H hA hH z).trans
      (congrArg₂ max
        (congrArg (fun f => C.testWeightedNorm f (σ z)) (C.raw_sub_eq_aux A (C.rawTestConstant t q hq1 d.val.1) hσ hQ z).symm)
        (congrArg (fun f => C.testWeightedNorm f (σ z)) (C.raw_sub_eq_aux H (C.rawTestConstant t q hq1 d.val.2) hσ hQ z).symm))
  have h := (U.norm_tendsto hσ hQ z₀).max (V'.norm_tendsto hσ hQ z₀)
  exact (he z₀).symm ▸ h.congr' (Eventually.of_forall fun z => (he z).symm)

omit [TopologicalSpace Z] [CompactSpace Z] in
theorem localDualGraph_norm_sub (T : ∀ z, D z →L[ℂ] D z) (y d : C.testDualCore) (z : Z) :
    ‖T z (emb z y)-emb z d‖ = C.localDualGraphDistance t p q T y d z := by
  unfold localDualGraphDistance
  exact submodulePair_norm_sub _ _ _

omit [CompactSpace Z] in
include ht hq hp1 hq1 in
theorem localDualGraph_core_approx (T : ∀ z, D z →L[ℂ] D z)
    (A H : C.testDualCore → C.WeightedRawSection σ)
    (hA : ∀ y z, (((T z (emb z y)).val.1 : C.Amb) : V → Lam V) =ᵐ[C.vol] (A y).raw z)
    (hH : ∀ y z, (((T z (emb z y)).val.2 : C.Amb) : V → Lam V) =ᵐ[C.vol] (H y).raw z)
    (y : C.testDualCore) (z₀ : Z) (ε : ℝ) (hε : 0 < ε) :
    ∃ d : C.testDualCore, ∀ᶠ z in 𝓝 z₀, ‖T z (emb z y)-emb z d‖ < ε :=
  exists_eventually_norm_sub_lt (F := fun z => D z) (fun z => T z (emb z y)) (fun z d => emb z d) z₀
    (C.testDualGraphEmb_dense_all (s := t z₀) (p := P z₀) (q := Q₀ z₀)
      (hP z₀) ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
    (fun d z => C.localDualGraphDistance t p q T y d z)
    (fun d z => C.localDualGraph_norm_sub t p q T y d z)
    (fun d => C.localDualGraphDistance_continuous t p q ht hq hq1 T y d (A y) (H y) (hA y) (hH y) z₀) ε hε

omit [CompactSpace Z] in
include ht hq hp1 hq1 in
theorem localKDualGraph_core_approx (y : C.testDualCore) (z₀ : Z) (ε : ℝ) (hε : 0 < ε) :
    ∃ d : C.testDualCore, ∀ᶠ z in 𝓝 z₀, ‖K z (emb z y)-emb z d‖ < ε :=
  C.localDualGraph_core_approx t p q ht hq hp1 hq1 K
    (fun y => C.localKRawSection t p q hp1 hq1 y.val.1) (C.localKRawSecond t p q ht hq hp1 hq1)
    (C.localKDualGraph_raw_first t p q hp1 hq1) (C.localKDualGraph_raw_second t p q ht hq hp1 hq1) y z₀ ε hε

omit [CompactSpace Z] in
include ht hq hp1 hq1 in
theorem localWedgeDualGraph_core_approx (y : C.testDualCore) (z₀ : Z) (ε : ℝ) (hε : 0 < ε) :
    ∃ d : C.testDualCore, ∀ᶠ z in 𝓝 z₀, ‖W z (emb z y)-emb z d‖ < ε :=
  C.localDualGraph_core_approx t p q ht hq hp1 hq1 W
    (fun y => C.localWedgeRawFirst t q ht hq hq1 y.val.1) (C.localWedgeRawSecond t q ht hq hq1)
    (C.localWedgeDualGraph_raw_first t p q ht hq hp1 hq1) (C.localWedgeDualGraph_raw_second t p q ht hq hp1 hq1) y z₀ ε hε

include ht hp1 in
theorem localKDualGraph_uniform : ∃ M : ℝ, 0 ≤ M ∧ ∀ z, ‖K z‖ ≤ M := by
  obtain ⟨A,hA⟩ := (isCompact_univ : IsCompact (univ : Set Z)).exists_bound_of_continuousOn ht.continuousOn
  obtain ⟨M,N,hM,hN,hB⟩ := C.uniformLocalRawOpBounds A
  refine ⟨1+N+2*M,by positivity,fun z => ?_⟩
  have h := hB (t z) (P z) inferInstance ENNReal.ofReal_ne_top
    (by rw [← Real.norm_eq_abs]; exact hA z (mem_univ z))
  exact (C.localKDualGraph_norm (hP z) ENNReal.ofReal_ne_top).trans
    (add_le_add (add_le_add_right h.2 1) (mul_le_mul_of_nonneg_left h.1 (by norm_num)))

omit [TopologicalSpace Z] [CompactSpace Z] in
include hp1 in
theorem localWedgeDualGraph_uniform (z : Z) : ‖W z‖ ≤ C.rhoWedgeBound*(1+C.rhoWedgeBound) :=
  C.wedgeDualGraph_norm (hP z) ENNReal.ofReal_ne_top

end Bost.Lafforgue.Chart
