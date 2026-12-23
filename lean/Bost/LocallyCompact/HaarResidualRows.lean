module

public import Bost.LocallyCompact.HaarPathKernel
public import Bost.LocallyCompact.HaarTaggedWordRows
public import Bost.LocallyCompact.HaarWeightedEntry

@[expose] public section

noncomputable section
open Set MeasureTheory MeasureTheory.Measure MeasureTheory.VectorMeasure WithLp Bost.Analytic
open scoped NNReal ENNReal

namespace Bost.LocallyCompact.HaarWords

open Bost.An Bost.An.Ops Bost.An.Kernel

theorem abs_weightedResidualWordCoefficient_le {G : Type*} [Group G] {m : ℕ}
    (k : ResidualKind) (C : Conn G) (x : History G) (v : ℤ → ℝ)
    (u : Fin (m+1) → HaarLabel G) (t : Fin m → NNReal) (I J : Finset ℤ)
    (hm : 0 < m) (hi : ∀ i ∈ I, i < 0) (hj : J ⊆ Finset.Ioo 0 (m:ℤ))
    {n ζ κ V V' gain B L : ℝ} (hn : 1 ≤ n) (hζ : 0 < ζ) (hκ : 0 < κ) (hB : 0 ≤ B)
    {a : ℝ} (hκa : 2*κ ≤ a) (hL : 0 ≤ L)
    (d : ℤ → ℝ) (hd : ∀ i, i ∈ I ∪ future m → 0 ≤ d i)
    (hpath : ∑ i ∈ I ∪ future m, d i ≤ V+L) (hfinal : V' ≤ L)
    (hq : C.logZ (kernelLabels x u) 0 m (kernelTimes v t) ≤ (κ/2)*(V+L)+gain)
    (hcoef : ∀ H, H ⊆ I ∪ future m →
      |residualWordForm k C x v u t H| ≤
        B*(ζ*n)^H.card*(1+(H.card:ℝ)/n)^((H.card:ℝ)/4)*(∏ i ∈ H, (1+d i))) :
    let D := 1+2/κ
    let B' := B*8*D^3*Real.exp gain
    |residualWordCoefficient k C x v I J u t * ((ζ*n)^J.card/(ζ*n)^I.card)*Real.exp (κ*(V'-V))| ≤
      B'*((16*D*ζ)*n*(1+(m:ℝ)/n)^(1/4:ℝ))^m*Real.exp (a*L) := by
  dsimp only
  let D := 1+2/κ
  let B' := B*8*D^3*Real.exp gain
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hW : 0 ≤ (ζ*n)^J.card/(ζ*n)^I.card := by positivity
  have hJ : ((J.card+1:ℕ):ℝ) ≤ 2^m := by
    have hc := Finset.card_le_card hj
    rw [Int.card_Ioo] at hc
    exact_mod_cast (show J.card+1 ≤ 2^m by have := Nat.lt_two_pow_self (n := m); omega)
  have h := degreeWeighted_entry_le (residualWordForm k C x v u t) m I J hm hi hj hn hζ hκ hB
    d hd hpath hfinal hq (atMost_residualWordForm k C x v u t) hcoef
  rw [residualWordCoefficient,abs_mul,abs_mul,abs_mul,abs_of_nonneg hW,
    abs_of_nonneg (Real.exp_nonneg _),abs_of_nonneg (Real.exp_nonneg _)]
  refine (le_of_eq (by ring)).trans (h.trans ?_)
  have hexp : Real.exp ((2*κ)*L) ≤ Real.exp (a*L) := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hκa hL)
  calc
    _ ≤ (2:ℝ)^m*(B*8*D^3)*((8*D*ζ)*n*(1+(m:ℝ)/n)^(1/4:ℝ))^m*Real.exp (a*L)*Real.exp gain := by gcongr
    _ = _ := by
      simp only [mul_pow]
      rw [show (16:ℝ) = 2*8 by norm_num,mul_pow]
      ring

variable {G X : Type*} {𝕜 A Y : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [T2Space G]
  [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [NormedSpace ℝ A] [IsScalarTower ℝ 𝕜 A]
  [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A]
  [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
  [MulAction G X] [TopologicalSpace X] [ContinuousSMul G X] [DiscreteTopology X] [MeasurableSpace Y]
  (α : IsometricAction 𝕜 G A) [α.StronglyContinuous] {μ : Measure G} [SigmaFinite μ] [IsMulLeftInvariant μ]

theorem exists_weightedResidualDegreeRow (p : BanachUnitization 𝕜 (HaarCrossedProduct α μ))
    (k : ResidualKind) {C : Conn G} {o : X} (hC : C.RespectsCosetLabels o) (x : History G) (v : ℤ → ℝ)
    (m : ℕ) (hm : 0 < m) (I J : Finset ℤ) (hi : ∀ i ∈ I, i < 0) (hj : J ⊆ Finset.Ioo 0 (m:ℤ))
    {n ζ κ V gain B : ℝ} (hn : 1 ≤ n) (hζ : 0 < ζ) (hκ : 0 < κ) (hB : 0 ≤ B)
    (ell : G → ℝ) (hell : Measurable ell) (hell₀ : ell 1 = 0) (hell' : ∀ g, 0 ≤ ell g)
    {a M : ℝ} (hκa : 2*κ ≤ a) (hM : 0 ≤ M)
    (hp : Integrable (fun g => Real.exp (a*ell g)*‖(ofLp p).snd g‖) μ)
    (hM' : ‖scalarQuotient 𝕜 p‖+(∫ g, Real.exp (a*ell g)*‖(ofLp p).snd g‖ ∂μ) ≤ M)
    (V' : (Fin (m+1) → HaarLabel G) × (Fin m → NNReal) → ℝ) (hV' : Measurable V')
    (d : ((Fin (m+1) → HaarLabel G) × (Fin m → NNReal)) → ℤ → ℝ)
    (hd : ∀ z i, i ∈ I ∪ future m → 0 ≤ d z i)
    (hpath : ∀ z, (∑ j, (z.2 j:ℝ)) ≤ 9 → ∑ i ∈ I ∪ future m, d z i ≤ V+totalLength ell (m+1) z.1)
    (hfinal : ∀ z, (∑ j, (z.2 j:ℝ)) ≤ 9 → V' z ≤ totalLength ell (m+1) z.1)
    (hq : ∀ z : (Fin (m+1) → HaarLabel G) × (Fin m → NNReal), (∑ j, (z.2 j:ℝ)) ≤ 9 →
      C.logZ (kernelLabels x z.1) 0 m (kernelTimes v z.2) ≤ (κ/2)*(V+totalLength ell (m+1) z.1)+gain)
    (hcoef : ∀ (z : (Fin (m+1) → HaarLabel G) × (Fin m → NNReal)), (∑ j, (z.2 j:ℝ)) ≤ 9 →
      ∀ H, H ⊆ I ∪ future m →
      |residualWordForm k C x v z.1 z.2 H| ≤
        B*(ζ*n)^H.card*(1+(H.card:ℝ)/n)^((H.card:ℝ)/4)*(∏ i ∈ H, (1+d z i)))
    (read : (Fin (m+1) → HaarLabel G) × (Fin m → NNReal) → Y) (hread : Measurable read) :
    let F := fun z => residualWordCoefficient k C x v I J z.1 z.2 *
      ((ζ*n)^J.card/(ζ*n)^I.card)*Real.exp (κ*(V' z-V))
    let D := 1+2/κ
    let B' := B*8*D^3*Real.exp gain
    let K := fun z => F z • wordCoeff (unitizationAction α) (taggedCoefficient α p) (m+1) z.1
    let ξ := wordMeasure (HaarLabel.measure μ) (m+1)
    let u₀ : Fin (m+1) → HaarLabel G := fun _ => HaarLabel.star
    ∃ Q : VectorMeasure Y (BanachUnitization 𝕜 (HaarCrossedProduct α μ)),
      Q.variation univ ≤ ENNReal.ofReal ((B'*M)*rowRate (Real.exp 1*((16*D*ζ)*9*M)) n m) ∧
      ∀ E : Set Y, MeasurableSet E →
        scalarQuotient 𝕜 (Q E) =
          ∫ t in (fun t => read (u₀,t)) ⁻¹' E, F (u₀,t) • (scalarQuotient 𝕜 p)^(m+1) ∂durationMeasure m 9 ∧
        ∀ P : Set (HaarLabel G), MeasurableSet P →
          (∫ h in HaarLabel.ofGroup ⁻¹' P, (ofLp (Q E)).snd h ∂μ) =
            ∫ z in read ⁻¹' E ∩ (fun z => taggedEndpoint (m+1) z.1) ⁻¹' P,
              (ofLp (K z)).snd ∂ξ.prod (durationMeasure m 9) := by
  dsimp only
  let F := fun z : (Fin (m+1) → HaarLabel G) × (Fin m → NNReal) => residualWordCoefficient k C x v I J z.1 z.2 *
    ((ζ*n)^J.card/(ζ*n)^I.card)*Real.exp (κ*(V' z-V))
  let D := 1+2/κ
  let B' := B*8*D^3*Real.exp gain
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hB' : 0 ≤ B' := by dsimp only [B']; positivity
  have hn' := zero_lt_one.trans_le hn
  have hF : Measurable F := by
    unfold F
    exact ((continuous_residualWordCoefficient k hC x v I J).measurable.mul_const _).mul
      (Real.continuous_exp.measurable.comp ((hV'.sub measurable_const).const_mul κ))
  have hbound (z : (Fin (m+1) → HaarLabel G) × (Fin m → NNReal)) (hz : (∑ j, (z.2 j:ℝ)) ≤ 9) :
      |F z| ≤ B'*((16*D*ζ)*n*(1+(m:ℝ)/n)^(1/4:ℝ))^m*Real.exp (a*totalLength ell (m+1) z.1) := by
    exact abs_weightedResidualWordCoefficient_le k C x v z.1 z.2 I J hm hi hj hn hζ hκ hB hκa
      (Finset.sum_nonneg fun _ _ => hell' _) (d z) (hd z) (hpath z hz) (hfinal z hz) (hq z hz) (hcoef z hz)
  exact exists_taggedDegreeRow α p hell hell₀ a hp hM hn' (by positivity : 0 ≤ 16*D*ζ) hB'
    (by norm_num : (0:ℝ) ≤ 9) hM' m F hF.aestronglyMeasurable
    ((quasiMeasurePreserving_snd.ae (ae_durationMeasure_sum_le m (by norm_num : (0:ℝ) ≤ 9))).mono hbound)
    read hread

end Bost.LocallyCompact.HaarWords
