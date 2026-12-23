module

public import Bost.Almost.DeRhamContractionPolynomial
public import Bost.Almost.DeRhamContractionUniform

@[expose] public noncomputable section

open Set Filter Topology MeasureTheory ContinuousLinearMap
open scoped ENNReal

namespace Bost.Lafforgue.Chart

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]
    (C : Chart V Q) {Z : Type} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
    (t a p q : Z → ℝ) (ht : Continuous t) (ha : Continuous a) (hp : Continuous p) (hq : Continuous q)
    (hp1 : ∀ z, 1 < p z) (hq1 : ∀ z, 1 < q z)
    [∀ z, Fact (1 ≤ ENNReal.ofReal (p z))] [∀ z, Fact (1 ≤ ENNReal.ofReal (q z))]
    [∀ z, (ENNReal.ofReal (p z)).HolderConjugate (ENNReal.ofReal (q z))]
    (hz : ∀ z, C.regionA (t z) (a z) (ENNReal.ofReal (p z)))
    {M : ℝ} (hM : 0 ≤ M) (ht₂ : ∀ z, t z ≤ M)

local notation "P" z => ENNReal.ofReal (p z)
local notation "n" => C.deRhamCorrectionCount t a p q ht ha hp hq hp1 hq1
local notation "r" => C.deRhamCorrectionBound t a p q ht ha hp hq hp1 hq1
local notation "hA" z => C.deRhamFieldAmbientBound t a p q ht ha hp hq hp1 hq1 z

include hM ht₂ in
theorem deRhamFieldContractionDefect_polynomial_approx (g₀ : Q) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∃ U ∈ 𝓝 g₀, ∀ g ∈ U, ∀ z,
      ‖C.deRhamContractionGroupFirst ENNReal.ofReal_ne_top (a z) n (hA z) g-
        C.contractionGroupFirstNative (hz z) n N g‖ ≤ ε ∧
      ‖C.deRhamContractionGroupSecond ENNReal.ofReal_ne_top (a z) n (hA z) (hz z) g-
        C.contractionGroupSecondNative (hz z) n N g‖ ≤ ε := by
  obtain ⟨hr0,hr,hrz⟩ := C.deRhamFieldAmbientUniform t a p q ht ha hp hq hp1 hq1
  let J := 1+(1-r)⁻¹
  let K := 2*J+1
  have hI : 0 ≤ J := by dsimp [J]; positivity [show r < 1 from hr]
  obtain ⟨M₀,hM₀,hM₀z⟩ := C.deRhamFieldThetaJP_uniform t a p ht ha hp hp1 hz
  obtain ⟨M₁,hM₁,hM₁z⟩ := C.deRhamFieldCorrectedJP_uniform t a p q ht ha hp hq hp1 hq1 hz
  obtain ⟨A₀,hA₀⟩ := (isCompact_univ : IsCompact (univ : Set Z)).exists_bound_of_continuousOn ha.continuousOn
  have ha' (z : Z) : |a z| ≤ |A₀| := by
    rw [← Real.norm_eq_abs (a z)]
    exact (hA₀ z (mem_univ z)).trans (le_abs_self _)
  have hn := C.deRhamFieldCorrectionCount_ne_zero t a p q ht ha hp hq hp1 hq1
  obtain ⟨R,hR,hRz⟩ := C.exists_correctionRemainderPolynomial_bound M |A₀| (abs_nonneg A₀) n hn
  have ht₁ (z : Z) := (hz z).1
  have hRem (z : Z) := hRz (t z) (a z) (P z) ENNReal.ofReal_ne_top
    ((abs_of_nonneg (ht₁ z)).trans_le (ht₂ z)) (ha' z) (hA z)
  let T₀ := M₁+J^n*R+1
  have hT₀ : 0 < T₀ := by dsimp [T₀]; positivity
  let L := C.orbitLength g₀+1
  let G := {g : Q | C.orbitLength g < L}
  let lam₀ := Real.exp (2*M*L)+1
  let η := min 1 (ε/(lam₀*(4*T₀+1)))
  have hG : G ∈ 𝓝 g₀ := (C.orbitLength.continuous_toFun.continuousAt).eventually_lt_const (lt_add_one _)
  have hη : 0 < η := lt_min one_pos (div_pos hε (by dsimp [lam₀]; positivity))
  let E (N : ℕ) := ((n:ℝ)*K^n*J*(R+M₀*2^n))*r^N
  have hlim : Tendsto E atTop (𝓝 0) := by
    simpa only [mul_zero,E] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (show 0 ≤ r from hr0) (show r < 1 from hr)).const_mul ((n:ℝ)*K^n*J*(R+M₀*2^n))
  obtain ⟨N,hN,hN₀⟩ := ((hlim.eventually_lt_const hη).and (eventually_ge_atTop (1:ℕ))).exists
  refine ⟨N,G,hG,?_⟩
  intro g hg z
  let h₀ := hA z
  let I₀ := C.deRhamCorrectionAmbient (t := t z) ENNReal.ofReal_ne_top (a z) n h₀
  let j := C.deRhamThetaJForm (t := t z) (p := P z) (a z)
  let p₀ := scalarRankMap (C.deRhamThetaAugCoeff (a z)) (C.deRhamThetaOne (a z) (hz z))
  let J' := C.correctedContractionFormPolynomial ENNReal.ofReal_ne_top (a z) n N j
  let P' := C.correctedContractionFormPolynomial ENNReal.ofReal_ne_top (a z) n N p₀
  let B' := (C.correctedTPolynomial C.allWeightWedge C.allWeightK C.allWeightE (a z) n N).op
    (t z) (P z) ENNReal.ofReal_ne_top
  have herr (T : C.wLp (t z) (P z) →L[ℂ] C.wLp (t z) (P z)) (hT : ‖T‖ ≤ M₀) :
      ‖I₀⁻¹.val*T*I₀.val-C.correctedContractionFormPolynomial ENNReal.ofReal_ne_top (a z) n N T‖ ≤ η := by
    refine ((C.correctedContractionFormPolynomial_error ENNReal.ofReal_ne_top (a z) n T hr
      (hrz z) (Nat.ne_of_gt hN₀)).trans ?_).trans hN.le
    change (n:ℝ)*K^n*J*‖T‖*2^n*r^N ≤ E N
    rw [show (n:ℝ)*K^n*J*‖T‖*2^n*r^N = (n:ℝ)*K^n*J*(‖T‖*2^n)*r^N by ring]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hT (by positivity)).trans
        (le_add_of_nonneg_left hR)) (by dsimp [K]; positivity)) (by positivity [show 0 ≤ r from hr0])
  have hj := herr j (hM₀z z).1
  have hp' := herr p₀ (hM₀z z).2
  have hB := (C.correctedTPolynomial_error ENNReal.ofReal_ne_top (a z) n hr
    (hrz z) (hRem z) (Nat.ne_of_gt hN₀)).trans (show (n:ℝ)*K^n*J*R*r^N ≤ E N by
      dsimp [E]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (mul_nonneg hM₀ (by positivity)))
          (by dsimp [K]; positivity)) (pow_nonneg hr0 N)) |>.trans hN.le
  have hJ₁ := (hM₁z z).1
  have hB₁ := C.correctedT_norm_bound ENNReal.ofReal_ne_top (a z) n hr (hrz z) (hRem z) hn
  have hJ₂ : ‖J'‖ ≤ T₀ := by
    rw [show J' = (I₀⁻¹.val*j*I₀.val)-((I₀⁻¹.val*j*I₀.val)-J') by abel]
    exact ((norm_sub_le _ _).trans (add_le_add hJ₁ (hj.trans (min_le_left _ _)))).trans
      (by dsimp [T₀]; linarith [mul_nonneg (pow_nonneg hI n) hR])
  have hB₂ : ‖B'‖ ≤ T₀ := by
    let B₀ := C.deRhamCorrectedT ENNReal.ofReal_ne_top (a z) n h₀
    rw [show B' = B₀-(B₀-B') by abel]
    exact ((norm_sub_le _ _).trans (add_le_add hB₁ (hB.trans (min_le_left _ _)))).trans
      (by dsimp [T₀]; linarith)
  have herr' := C.contractionGroupNative_error (hz z) n N g h₀ hj hB hp'
    (hJ₁.trans (by dsimp [T₀]; linarith [mul_nonneg (pow_nonneg hI n) hR]))
    (hB₁.trans (by dsimp [T₀]; linarith)) hJ₂ hB₂
  have hC : Real.exp (2*|t z| * C.orbitLength g)+1 ≤ lam₀ := by
    dsimp [lam₀]
    apply add_le_add_left
    apply Real.exp_le_exp.mpr
    exact mul_le_mul (mul_le_mul_of_nonneg_left ((abs_of_nonneg (ht₁ z)).trans_le (ht₂ z)) (by norm_num))
      (show C.orbitLength g < L from hg).le (C.orbitLength.nonneg g) (by positivity)
  have hlam : 0 ≤ lam₀ := by dsimp [lam₀]; positivity
  have hηb : lam₀*(4*T₀+1)*η ≤ ε := by
    rw [mul_comm]
    exact (le_div_iff₀ (by dsimp [lam₀]; positivity)).mp (min_le_right _ _)
  refine ⟨herr'.1.trans ((mul_le_mul_of_nonneg_right hC hη.le).trans ?_),
    herr'.2.trans ((mul_le_mul_of_nonneg_right hC (by positivity)).trans ?_)⟩
  · refine (mul_le_mul_of_nonneg_right ?_ hη.le).trans hηb
    exact le_mul_of_one_le_right hlam (by linarith)
  · rw [← mul_assoc]
    exact hηb

end Bost.Lafforgue.Chart
