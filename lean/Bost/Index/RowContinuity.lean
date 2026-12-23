module

public import Bost.Index.KernelFactory
public import Bost.An.Rows.Joint

@[expose] public section

noncomputable section
open Set Filter Topology MeasureTheory MeasureTheory.Measure MeasureTheory.VectorMeasure
open scoped ENNReal NNReal

namespace Bost.Index

open Bost.An Bost.An.Ops Bost.An.Rows Bost.An.Kernel Bost.LocallyCompact Bost.LocallyCompact.HaarWords

variable {G : Type*} [Group G]

theorem cosetTransportConnection_scale {l : ℕ} (C : Fin l → Conn G) (Cf : Conn G) (τ n N : ℝ) :
    cosetTransportConnection C Cf τ n N = (cosetTransportConnection C Cf 1 n N).scale τ := by
  have he : (cosetTransportConnection C Cf τ n N).a =
      ((cosetTransportConnection C Cf 1 n N).scale τ).a := by
    funext v b s i
    simp only [cosetTransportConnection, Conn.weighted, Conn.scale_a, one_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  generalize cosetTransportConnection C Cf τ n N = x at he ⊢
  generalize (cosetTransportConnection C Cf 1 n N).scale τ = y at he ⊢
  cases x
  cases y
  simp only at he
  cases he
  rfl

theorem transportForm_scale {X : Type*} [PseudoMetricSpace X] [MulAction G X] [IsIsometricSMul G X]
    {C₀ : ℝ} (hX : GrowthBound X C₀) (o : X) {L n ρ εstar : ℝ} (hL : 1 ≤ L) (hn : 0 < n)
    (l : ℕ) (hl : dyadicTimeScale L n l ≤ 1/32) (hρ : 0 < ρ) (hρ' : ρ < 1/32)
    (hεstar : 0 < εstar) (τ ν : ℝ) :
    transportForm (G := G) hX o hL hn l hl hρ hρ' hεstar τ ν =
      (transportForm (G := G) hX o hL hn l hl hρ hρ' hεstar 1 ν).scale τ := by
  unfold transportForm
  exact cosetTransportConnection_scale ..

theorem kernelTimes_patch {V : Type*} [TopologicalSpace V] {m : ℕ}
    (v : ℤ → ℝ) (U : Finset ℤ) {initial : V → U.erase 0 → ℝ} {duration : V → Fin m → NNReal}
    (hi : Continuous initial) (hd : Continuous duration) :
    Patch (fun z => kernelTimes (Function.updateFinset v (U.erase 0) (initial z)) (duration z)) := by
  let v' := fun z => Function.updateFinset v (U.erase 0) (initial z)
  have h0 (z : V) : v' z 0 = v 0 := by simp [v', Function.updateFinset]
  constructor
  · intro i
    by_cases h : i ≤ 0
    · simp only [kernelTimes, extendT, ite_eq_left h]
      change Continuous (fun z => v' z i - v' z 0)
      rw [show (fun z => v' z i - v' z 0) = fun z => v' z i-v 0 from funext fun z => by rw [h0]]
      refine Continuous.sub ?_ continuous_const
      by_cases hm : i ∈ U.erase 0
      · simpa [v', Function.updateFinset, hm, Function.comp_def] using (continuous_apply ⟨i,hm⟩).comp hi
      · have he : (fun z => v' z i) = fun _ => v i := funext fun z => by simp [v', Function.updateFinset, hm]
        rw [he]
        exact continuous_const
    · change Continuous fun z => kernelTimes (v' z) (duration z) i
      have he : (fun z => kernelTimes (v' z) (duration z) i) = fun z => kernelTimes v (duration z) i := by
        funext z
        simp [kernelTimes, extendT, h]
      rw [he]
      exact (continuous_kernelTimes v i).comp hd
  · refine ⟨U.erase 0 ∪ future m, kernelTimes v (fun _ : Fin m => 0), fun z i hi' => ?_⟩
    by_cases h : i ≤ 0
    · have hm : i ∉ U.erase 0 := fun h => hi' (Finset.mem_union_left _ h)
      simp [kernelTimes, extendT, h, Function.updateFinset, hm]
    · have hm : (m:ℤ) < i := by
        by_contra! hle
        exact hi' (Finset.mem_union_right _ (Finset.mem_Ioc.mpr ⟨by omega, hle⟩))
      simp [kernelTimes, extendT, h, not_le.mpr hm]

theorem continuous_residualWordCoefficient_deformed {V : Type*} [TopologicalSpace V] {m : ℕ}
    (kind : ResidualKind) (C : Conn G) (x : History G) (v : ℤ → ℝ) (I J U : Finset ℤ)
    (u : Fin (m+1) → HaarLabel G) {τ : V → ℝ} {initial : V → U.erase 0 → ℝ}
    {duration : V → Fin m → NNReal} (hτ : Continuous τ) (hi : Continuous initial) (hd : Continuous duration) :
    Continuous (fun z => residualWordCoefficient kind (C.scale (τ z)) x
      (Function.updateFinset v (U.erase 0) (initial z)) I J u (duration z)) := by
  let clock := fun z => kernelTimes (Function.updateFinset v (U.erase 0) (initial z)) (duration z)
  have hpatch : Patch clock := kernelTimes_patch v U hi hd
  let b := kernelLabels x u
  have hb : Tame b := tame_kernelLabels x u
  have hlog : Continuous (fun z => C.logZ b 0 m (clock z)) :=
    hpatch.comp fun s w => (C.cd_logZ hb 0 m s w).continuous
  have hExp : Continuous (fun z => Real.exp (τ z * C.logZ b 0 m (clock z))) :=
    Real.continuous_exp.comp (hτ.mul hlog)
  cases kind with
  | even =>
    have he : Continuous (fun z => entry (R (C.scale (τ z)) b (clock z) m 0) m I J) :=
      hpatch.family ((family_R C hb m 0).matrix m I J) hτ
    simp only [residualWordCoefficient, residualWordForm, Conn.scale_logZ]
    exact hExp.mul he
  | odd =>
    have he : Continuous (fun z => entry (S (C.scale (τ z)) b (clock z) m 0) m I J) :=
      hpatch.family ((family_S C hb m 0).matrix m I J) hτ
    simp only [residualWordCoefficient, residualWordForm, Conn.scale_logZ]
    exact hExp.mul he

section Rows

variable {X : Type*} [TopologicalSpace G] [T2Space G] [IsTopologicalGroup G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [MeasurableSingletonClass X] [Countable X] [DecidableEq X] [DiscreteTopology X]
  [MulAction G X] [ContinuousSMul G X] [IsIsometricSMul G X] {o : X}

omit [IsIsometricSMul G X] in
omit [T2Space G] [MeasurableSingletonClass X] in
theorem rowCoefficient_continuous_scale (σ : X → G) (C : Conn G) (kind : ResidualKind)
    (n ζ κ b : ℝ) (m : ℕ) (J : WordMark m) (y : RowIndex o) (z : WordLayerDomain G m) :
    Continuous (fun τ : ℝ => rowCoefficient σ (C.scale τ) kind n ζ κ b m J (y,z)) := by
  classical
  by_cases h : z ∈ LongSet m ∧ (readRow o m J.val z).val.2.card = J.val.card
  · simp only [rowCoefficient, h]
    apply continuous_const.mul
    have hc := continuous_residualWordCoefficient_deformed kind C (rowHistory σ y) (rowTimes y)
      (rowMarks y) J.val ∅ z.1 (τ := fun τ : ℝ => τ) (initial := fun _ _ => 0)
      (duration := fun _ => z.2) continuous_id' continuous_const continuous_const
    have he : Function.updateFinset (rowTimes y) ((∅ : Finset ℤ).erase 0) (fun _ => 0) = rowTimes y := by
      funext i; simp [Function.updateFinset]
    simpa only [he] using hc
  · simp only [rowCoefficient, h, ite_false]
    exact continuous_const

open Bost.LocallyCompact.VectorKernelSampling

variable {D : Type*} [NormedRing D] [NormedAlgebra ℝ D] [CompleteSpace D]
  {T : Type*} [TopologicalSpace T] [FirstCountableTopology T]

omit [IsIsometricSMul G X] in
omit [MeasurableSingletonClass X] in
omit [T2Space G] in
theorem continuous_rows_family (Λ : ∀ m, VectorMeasure (WordLayerDomain G m) D)
    (k : T → (m : ℕ) → WordMark m → RowIndex o × WordLayerDomain G m → ℝ) {M : ℝ≥0}
    (A : ∀ t : T, Admissible o Λ (k t) M)
    (K : ℕ → ℝ) (_ : ∀ m, 0 ≤ K m) (hK : ∀ (t : T) (m : ℕ) (J : WordMark m) (y : RowIndex o) (z : WordLayerDomain G m),
      |k t m J (y,z)| ≤ K m)
    (y : RowIndex o) (c : ℕ → ℝ) (hc0 : ∀ m, 0 ≤ c m)
    (hc : ∀ m, ENNReal.ofReal (K m)*(Λ m).variation univ ≤ ENNReal.ofReal (c m))
    (hs : Summable fun m => (2:ℝ)^m*c m)
    (hcont : ∀ m J z, Continuous (fun t => k t m J (y,z))) :
    Continuous (fun t => (A t).rows.toFiniteVariation y) := by
  apply continuous_toFiniteVariation
  intro t₀
  have hdeg (t : T) (m : ℕ) : (termRow o Λ (k t) m y).variation univ ≤ ENNReal.ofReal ((2:ℝ)^m*c m) := by
    have hterm : ∀ J : WordMark m, (layer (Λ m) (k t m J) (fun p => readRow o m J.val p.2) y).variation univ ≤
        ENNReal.ofReal (c m) := fun J => by
      refine (variation_layer_le ((measurable_readRow o m J.val).comp measurable_snd) y).trans ?_
      calc _ ≤ ∫⁻ _ : WordLayerDomain G m, ENNReal.ofReal (K m) ∂(Λ m).variation :=
            lintegral_mono fun z => by rw [Real.enorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal (hK t m J y z)
        _ ≤ ENNReal.ofReal (c m) := by rw [lintegral_const]; exact hc m
    have hcard : (Fintype.card (WordMark m):ℝ) ≤ (2:ℝ)^m := by
      simpa only [WordMark, Fintype.card_coe] using card_wordMarks_le m
    refine (variation_finsetSum_le Finset.univ _).trans ?_
    calc _ ≤ ∑ _ : WordMark m, ENNReal.ofReal (c m) := Finset.sum_le_sum fun J _ => hterm J
      _ = ENNReal.ofReal ((Fintype.card (WordMark m):ℝ)*c m) := by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => hc0 m)]
        simp
      _ ≤ ENNReal.ofReal ((2:ℝ)^m*c m) := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hcard (hc0 m))
  refine tendsto_variation_tsum (fun t => (A t).rows.rows y) (fun t m => termRow o Λ (k t) m y)
    (fun t E => by simpa only [termRow, FunLike.coe_sum, Finset.sum_apply] using (A t).rows_apply y E)
    (fun m => (2:ℝ)^m*c m) (fun m => mul_nonneg (by positivity) (hc0 m)) hdeg hs t₀ ?_
  intro m
  refine tendsto_variation_finsetSum Finset.univ (fun t J => layer (Λ m) (k t m J)
      (fun p => readRow o m J.val p.2) y) t₀ ?_
  intro J _
  have : IsFiniteMeasure (Λ m).variation := (A t₀).finite m
  refine tendsto_variation_layer_sub (k := fun t => k t m J)
    ((measurable_readRow o m J.val).comp measurable_snd) (fun t => (A t).measurable m J) y
    (fun _ => ENNReal.ofReal (K m)) ?_ ?_ ?_
  · rw [lintegral_const]
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hc m)
  · intro t z
    rw [Real.enorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (hK t m J y z)
  · intro z
    exact (hcont m J z).continuousAt


omit [IsIsometricSMul G X] in
omit [MeasurableSingletonClass X] in
omit [T2Space G] in
theorem continuous_residualRows_scale (Λ : ∀ m, VectorMeasure (WordLayerDomain G m) D)
    (σ : X → G) (C : Conn G) (kind : ResidualKind) (n ζ κ b : ℝ)
    (τ : T → ℝ) (hτ : Continuous τ) {M : ℝ≥0}
    (A : ∀ t : T, Admissible o Λ (rowCoefficient σ (C.scale (τ t)) kind n ζ κ b) M)
    (K : ℕ → ℝ) (hK0 : ∀ m, 0 ≤ K m) (hK : ∀ (t : T) (m : ℕ) (J : WordMark m) (y : RowIndex o) (z : WordLayerDomain G m),
      |rowCoefficient σ (C.scale (τ t)) kind n ζ κ b m J (y,z)| ≤ K m)
    (y : RowIndex o) (c : ℕ → ℝ) (hc0 : ∀ m, 0 ≤ c m)
    (hc : ∀ m, ENNReal.ofReal (K m)*(Λ m).variation univ ≤ ENNReal.ofReal (c m))
    (hs : Summable fun m => (2:ℝ)^m*c m) :
    Continuous (fun t => (A t).rows.toFiniteVariation y) := by
  exact continuous_rows_family Λ (fun t => rowCoefficient σ (C.scale (τ t)) kind n ζ κ b) A K hK0 hK y c hc0 hc hs
    (fun m J z => (rowCoefficient_continuous_scale σ C kind n ζ κ b m J y z).comp hτ)

end Rows

end Bost.Index
