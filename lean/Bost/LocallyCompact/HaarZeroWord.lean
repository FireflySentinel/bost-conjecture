module

public import Bost.LocallyCompact.HaarTransportComposition
public import Mathlib.Analysis.Calculus.SmoothSeries

@[expose] public section

noncomputable section
open Set MeasureTheory MeasureTheory.Measure Bost.Analytic

namespace Bost.LocallyCompact.HaarCrossedProduct

variable {𝕜 G A X : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [NormedSpace ℝ A] [IsScalarTower ℝ 𝕜 A]
  [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A]
  [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
  {α : IsometricAction 𝕜 G A} [α.StronglyContinuous] {μ : Measure G} [SigmaFinite μ]
  [IsMulLeftInvariant μ] [MulAction G X] [TopologicalSpace X] [DiscreteTopology X]
  [ContinuousSMul G X] [Countable X]

local notation "B" => BanachUnitization 𝕜 (HaarCrossedProduct α μ)

def zeroWord (a : B) (f : X → B) (x : X) : B :=
  ∑' y, unitizedTransportCoefficient a x y * f y

theorem zeroWord_summable (a : B) (f : X → B) {K : ℝ} (hK : ∀ y, ‖f y‖ ≤ K) (x : X) :
    Summable fun y => ‖unitizedTransportCoefficient a x y * f y‖ :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun y =>
    (_root_.norm_mul_le (unitizedTransportCoefficient a x y) (f y)).trans
      (mul_le_mul_of_nonneg_left (hK y) (norm_nonneg _)))
    ((hasSum_norm_unitizedTransportCoefficient a x).summable.mul_right K)

theorem norm_zeroWord_le (a : B) (f : X → B) {K : ℝ} (hK : ∀ y, ‖f y‖ ≤ K) (x : X) :
    ‖zeroWord a f x‖ ≤ ‖a‖*K := by
  have h := zeroWord_summable a f hK x
  have ha := (hasSum_norm_unitizedTransportCoefficient a x).mul_right K
  refine (norm_tsum_le_tsum_norm h).trans ?_
  rw [← ha.tsum_eq]
  exact h.tsum_le_tsum (fun y => (_root_.norm_mul_le (unitizedTransportCoefficient a x y) (f y)).trans
    (mul_le_mul_of_nonneg_left (hK y) (norm_nonneg _))) ha.summable

theorem zeroWord_const (a b : B) (x : X) : zeroWord a (fun _ => b) x = a*b :=
  ((hasSum_unitizedTransportCoefficient a x).mul_right b).tsum_eq

theorem zeroWord_mul (a b : B) (f : X → B) {K : ℝ}
    (hf : ∀ y, ‖f y‖ ≤ K) (x : X) : zeroWord a (zeroWord b f) x = zeroWord (a*b) f x := by
  let A₀ := fun y => unitizedTransportCoefficient a x y
  let B₀ := fun y z : X => unitizedTransportCoefficient b y z
  let W := fun y z : X => A₀ y * B₀ y z * f z
  have hrow (y : X) : Summable (fun z => ‖W y z‖) := by
    simp only [W,mul_assoc]
    exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun _ => _root_.norm_mul_le _ _)
      ((zeroWord_summable b f hf y).mul_left ‖A₀ y‖)
  have hmass (y : X) : (∑' z, ‖W y z‖) ≤ ‖A₀ y‖*(‖b‖*K) := by
    have hz := zeroWord_summable b f hf y
    have he : (∑' z, ‖B₀ y z*f z‖) ≤ ‖b‖*K := by
      have hb := (hasSum_norm_unitizedTransportCoefficient b y).mul_right K
      rw [← hb.tsum_eq]
      exact hz.tsum_le_tsum (fun z => (_root_.norm_mul_le (B₀ y z) (f z)).trans
        (mul_le_mul_of_nonneg_left (hf z) (norm_nonneg _))) hb.summable
    calc
      _ ≤ ∑' z, ‖A₀ y‖*‖B₀ y z*f z‖ := (hrow y).tsum_le_tsum
        (fun z => by simp only [W,mul_assoc]; exact _root_.norm_mul_le _ _) (hz.mul_left _)
      _ = ‖A₀ y‖*(∑' z, ‖B₀ y z*f z‖) := (hz.tsum_mul_left _)
      _ ≤ _ := mul_le_mul_of_nonneg_left he (norm_nonneg _)
  have ha := (hasSum_norm_unitizedTransportCoefficient a x).summable.mul_right (‖b‖*K)
  have hn : Summable (fun q : X × X => ‖W q.1 q.2‖) :=
    (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr
      ⟨hrow,Summable.of_nonneg_of_le (fun y => tsum_nonneg fun _ => norm_nonneg _) hmass ha⟩
  calc
    _ = ∑' y, ∑' z, W y z := by
      apply tsum_congr
      intro y
      exact (((zeroWord_summable b f hf y).of_norm.hasSum.mul_left (A₀ y)).congr_fun
        (fun z => mul_assoc _ _ _)).tsum_eq.symm
    _ = ∑' z, ∑' y, W y z := (Summable.tsum_comm (f := W) hn.of_norm).symm
    _ = _ := by
      apply tsum_congr
      intro z
      exact ((hasSum_unitizedTransport_mul a b x z).mul_right (f z)).tsum_eq

theorem zeroWord_idempotent (p : B) (hp : p*p=p) (f : X → B) {K : ℝ}
    (hf : ∀ y, ‖f y‖ ≤ K) : zeroWord p (zeroWord p f) = zeroWord p f := by
  funext x
  rw [zeroWord_mul p p f hf, hp]

local instance : NormedAlgebra ℝ B := NormedAlgebra.restrictScalars ℝ 𝕜 B

theorem hasDerivAt_zeroWord (a : B) (f f' : ℝ → X → B) (x : X) {K D : ℝ}
    (hf : ∀ y t, HasDerivAt (fun s => f s y) (f' t y) t)
    (hK : ∀ y, ‖f 0 y‖ ≤ K) (hD : ∀ t y, ‖f' t y‖ ≤ D) (t : ℝ) :
    HasDerivAt (fun s => zeroWord a (f s) x) (zeroWord a (f' t) x) t := by
  let T : X → B := unitizedTransportCoefficient a x
  have hsum : Summable fun y => ‖T y‖*D := (hasSum_norm_unitizedTransportCoefficient a x).summable.mul_right D
  have hg (y : X) (s : ℝ) : HasDerivAt (fun u => T y*f u y) (T y*f' s y) s := by
    let F : B →L[ℝ] B := ContinuousLinearMap.mul ℝ B (T y)
    exact F.hasFDerivAt.comp_hasDerivAt s (hf y s)
  have hnorm (y : X) (s : ℝ) : ‖T y*f' s y‖ ≤ ‖T y‖*D :=
    (_root_.norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (hD s y) (norm_nonneg _))
  exact hasDerivAt_tsum (y₀ := 0) hsum hg hnorm (zeroWord_summable a (f 0) hK x).of_norm t

private theorem unitizedTransportCoefficient_eq_zero_of_no_smul (a : B) (x y : X)
    (h : ∀ g : G, g • y ≠ x) : unitizedTransportCoefficient a x y = 0 := by
  classical
  have hxy : x ≠ y := fun e => h 1 ((one_smul G y).trans e.symm)
  apply WithLp.ofLp_injective 1
  apply Unitization.ext
  · simp [unitizedTransportCoefficient,hxy]
  · change transporterCoefficient (WithLp.ofLp a).snd x y = 0
    unfold transporterCoefficient
    apply HaarCrossedProduct.ext
    filter_upwards [coe_restrictSupport (measurableSet_transporterSet (G := G) x y) (WithLp.ofLp a).snd,
      coe_zero (α := α) (μ := μ)] with g hg h₀
    rw [hg,h₀]
    simp only [Pi.zero_apply,Set.indicator_of_notMem (show g ∉ transporterSet x y from h g)]

theorem zeroWord_invariant_smul (a : B) (f : X → B) {K : ℝ} (hf : ∀ y, ‖f y‖ ≤ K)
    (c : X → ℝ) (hc : ∀ (g : G) y, c (g • y) = c y) (x : X) :
    zeroWord a (fun y => c y • f y) x = c x • zeroWord a f x := by
  classical
  unfold zeroWord
  have he (y : X) : unitizedTransportCoefficient a x y * (c y • f y) =
      c x • (unitizedTransportCoefficient a x y * f y) := by
    by_cases h : ∃ g : G, g • y = x
    · obtain ⟨g,rfl⟩ := h
      rw [hc,mul_smul_comm]
    · push Not at h
      rw [unitizedTransportCoefficient_eq_zero_of_no_smul a x y h,zero_mul,zero_mul,smul_zero]
  simp_rw [he]
  exact (((zeroWord_summable a f hf x).of_norm.hasSum).const_smul (c x)).tsum_eq

theorem zeroWord_covariant_derivative (a : B) (f f' : ℝ → X → B) (x : X) {K D : ℝ}
    (hf : ∀ y t, HasDerivAt (fun s => f s y) (f' t y) t)
    (hK : ∀ t y, ‖f t y‖ ≤ K) (hD : ∀ t y, ‖f' t y‖ ≤ D)
    (c : X → ℝ) (hc : ∀ (g : G) y, c (g • y) = c y) (t : ℝ) :
    deriv (fun s => zeroWord a (f s) x) t + c x • zeroWord a (f t) x =
      zeroWord a (fun y => f' t y + c y • f t y) x := by
  rw [(hasDerivAt_zeroWord a f f' x hf (hK 0) hD t).deriv]
  let T := fun y => unitizedTransportCoefficient a x y
  have he (y : X) : T y * (f' t y + c y • f t y) = T y*f' t y+c x • (T y*f t y) := by
    rw [mul_add]
    by_cases h : ∃ g : G, g • y = x
    · obtain ⟨g,rfl⟩ := h
      rw [hc,mul_smul_comm]
    · push Not at h
      simp only [T,unitizedTransportCoefficient_eq_zero_of_no_smul a x y h,zero_mul,smul_zero,add_zero]
  unfold zeroWord
  change (∑' y, T y*f' t y)+c x • (∑' y, T y*f t y) = ∑' y, T y*(f' t y+c y • f t y)
  simp_rw [he]
  rw [((zeroWord_summable a (f' t) (hD t) x).of_norm).tsum_add
    (((zeroWord_summable a (f t) (hK t) x).of_norm).const_smul (c x))]
  rw [((zeroWord_summable a (f t) (hK t) x).of_norm.hasSum.const_smul (c x)).tsum_eq]

end Bost.LocallyCompact.HaarCrossedProduct
