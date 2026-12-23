module

public import Bost.Almost.DeRhamLeftGraphRaw
public import Bost.Almost.DeRhamFieldDensity
public import Bost.Almost.DeRhamDualField
public import Bost.Almost.FieldSections

@[expose] public noncomputable section

open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace Bost.Lafforgue.Chart

set_option backward.isDefEq.respectTransparency false

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]
    (C : Chart V Q)


variable {Z : Type*} [TopologicalSpace Z] [CompactSpace Z]
    (t a p q : Z → ℝ) (ht : Continuous t) (ha : Continuous a) (hp : Continuous p) (hq : Continuous q)
    (hp1 : ∀ z, 1 < p z) (hq1 : ∀ z, 1 < q z)
    [∀ z, Fact (1 ≤ ENNReal.ofReal (p z))] [∀ z, Fact (1 ≤ ENNReal.ofReal (q z))]
    [∀ z, (ENNReal.ofReal (p z)).HolderConjugate (ENNReal.ofReal (q z))]
    (hz : ∀ z, C.regionA (t z) (a z) (ENNReal.ofReal (p z)))

local notation "P" => fun z => ENNReal.ofReal (p z)
local notation "Q₀" => fun z => ENNReal.ofReal (q z)
local notation "σ" => leftJWeight t q hq1
local notation "hσ" => continuous_leftJWeight t q ht hq hq1
local notation "hQ" => fun z => le_of_lt (hq1 z)
local notation "Y" => fun z => C.wLp (-(t z)) (Q₀ z)
local notation "D" => fun z => C.EdomDual (s := t z) (p := P z) (q := Q₀ z)
local notation "emb" => fun z => C.testDualGraphEmb (s := t z) (p := P z) (q := Q₀ z)
local notation "T" => fun z => C.thetaLeftContraction (q := Q₀ z) (hz z)


def thetaLeftCoreDistance (y d : C.testDualCore) (z : Z) : ℝ :=
  let u := (T z (emb z y)).val
  let v := (emb z d).val
  max ‖u.1-v.1‖ ‖u.2-v.2‖

omit [CompactSpace Z] in
private theorem weightedSection_distance_tendsto_aux (ρ : Z → ℝ × Ioi (0:ℝ)) (hρ : Continuous ρ)
    (hp : ∀ z, 1 ≤ (ρ z).2.val) (U W : C.WeightedRawSection ρ) (n : Z → ℝ)
    (he : ∀ z, n z = max (C.testWeightedNorm (U.raw z) (ρ z)) (C.testWeightedNorm (W.raw z) (ρ z))) (z₀ : Z) :
    Tendsto n (𝓝 z₀) (𝓝 (n z₀)) := by
  have hlim := (U.norm_tendsto hρ hp z₀).max (W.norm_tendsto hρ hp z₀)
  have hlim' := hlim.congr' (Eventually.of_forall fun z => (he z).symm)
  exact (he z₀).symm ▸ hlim'

include ht ha hp hq hp1 hz in
private theorem thetaLeftContraction_norm_core_pair (y d : C.testDualCore) (z : Z) :
    C.thetaLeftCoreDistance t a p q hz y d z = max
      (C.testWeightedNorm ((C.leftRawJTest t a p q ht ha hp hq hp1 hq1 hz y.val.1).raw z-C.frmT d.val.1.val) (σ z))
      (C.testWeightedNorm ((C.leftRawGraphSnd t a p q ht ha hp hq hp1 hq1 hz y).raw z-C.frmT d.val.2.val) (σ z)) := by
  let F := C.leftRawJTest t a p q ht ha hp hq hp1 hq1 hz y.val.1
  let G := C.leftRawGraphSnd t a p q ht ha hp hq hp1 hq1 hz y
  let F' := C.rawTestConstant t q hq1 d.val.1
  let G' := C.rawTestConstant t q hq1 d.val.2
  let u := (T z (emb z y)).val
  let v := (emb z d).val
  change max ‖u.1-v.1‖ ‖u.2-v.2‖ = _
  have hF : ((u.1 : C.Amb) : V → Lam V) =ᵐ[C.vol] F.raw z := by
    have h := congrArg Prod.fst (C.thetaLeftContraction_val (hz z) (emb z y))
    have he := congrArg (fun v : Y z => ((v : C.Amb) : V → Lam V)) h
    exact (EventuallyEq.of_eq he).trans (C.leftRawJTest_rep t a p q ht ha hp hq hp1 hq1 hz y.val.1 z)
  have hG : ((u.2 : C.Amb) : V → Lam V) =ᵐ[C.vol] G.raw z :=
    C.leftRawGraphSnd_rep t a p q ht ha hp hq hp1 hq1 hz y z
  have hF' : ((v.1 : C.Amb) : V → Lam V) =ᵐ[C.vol] F'.raw z :=
    C.pt_coe_ambOf (C.pt_isTest_continuous d.val.1.val d.val.1.property).aestronglyMeasurable
  have hG' : ((v.2 : C.Amb) : V → Lam V) =ᵐ[C.vol] G'.raw z :=
    C.pt_coe_ambOf (C.pt_isTest_continuous d.val.2.val d.val.2.property).aestronglyMeasurable
  exact congrArg₂ max (C.weightedRaw_norm (C.weightedRaw_sub_ae hF hF')) (C.weightedRaw_norm (C.weightedRaw_sub_ae hG hG'))

set_option backward.isDefEq.respectTransparency true in
include ht ha hp hq hp1 hq1 hz in
theorem thetaLeftContraction_core_continuous (y d : C.testDualCore) (z₀ : Z) :
    Tendsto (C.thetaLeftCoreDistance t a p q hz y d) (𝓝 z₀) (𝓝 (C.thetaLeftCoreDistance t a p q hz y d z₀)) := by
  let F := C.leftRawJTest t a p q ht ha hp hq hp1 hq1 hz y.val.1
  let G := C.leftRawGraphSnd t a p q ht ha hp hq hp1 hq1 hz y
  let F' := C.rawTestConstant t q hq1 d.val.1
  let G' := C.rawTestConstant t q hq1 d.val.2
  let U := F.sub F' hσ hQ
  let W := G.sub G' hσ hQ
  have heq (z : Z) : C.thetaLeftCoreDistance t a p q hz y d z = max (C.testWeightedNorm (U.raw z) (σ z)) (C.testWeightedNorm (W.raw z) (σ z)) :=
    (C.thetaLeftContraction_norm_core_pair t a p q ht ha hp hq hp1 hq1 hz y d z).trans (congrArg₂ max (congrArg (fun f => C.testWeightedNorm f (σ z)) (C.raw_sub_eq_aux F F' hσ hQ z).symm)
      (congrArg (fun f => C.testWeightedNorm f (σ z)) (C.raw_sub_eq_aux G G' hσ hQ z).symm))
  exact C.weightedSection_distance_tendsto_aux σ hσ hQ U W (C.thetaLeftCoreDistance t a p q hz y d) heq z₀

private theorem dense_norm_approx_aux {E U : Type*} [NormedAddCommGroup E] (e : U → E) (h : DenseRange e)
    (x : E) (n : U → ℝ) (hn : ∀ y, n y = ‖x-e y‖) (ε : ℝ) (hε : 0 < ε) : ∃ y, n y < ε := by
  obtain ⟨y,hy⟩ := h.exists_dist_lt x hε
  exact ⟨y,by rw [hn,← dist_eq_norm]; exact hy⟩

set_option backward.isDefEq.respectTransparency true in
include ht ha hp hq hp1 hq1 hz in
theorem thetaLeftContraction_core (y : C.testDualCore) (z₀ : Z) (ε : ℝ) (hε : 0 < ε) :
    ∃ d : C.testDualCore, ∀ᶠ z in 𝓝 z₀, C.thetaLeftCoreDistance t a p q hz y d z < ε := by
  have hD : DenseRange (emb z₀) := C.testDualGraphEmb_dense_all (s := t z₀) (p := P z₀) (q := Q₀ z₀) (ENNReal.one_lt_ofReal.mpr (hp1 z₀)) ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  obtain ⟨d,hd'⟩ := dense_norm_approx_aux (emb z₀) hD (T z₀ (emb z₀ y))
    (fun d => C.thetaLeftCoreDistance t a p q hz y d z₀) (fun _ => rfl) ε hε
  exact ⟨d,(C.thetaLeftContraction_core_continuous t a p q ht ha hp hq hp1 hq1 hz y d z₀).eventually_lt_const hd'⟩


end Bost.Lafforgue.Chart
