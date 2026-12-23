module

public import Bost.An.Rows.Param

@[expose] public section

noncomputable section
open scoped ContDiff
open MeasureTheory Filter Topology BoundedContinuousFunction
namespace Bost.An.Rows
variable {ι κ P : Type} {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [SecondCountableTopology P]
  [MeasurableSpace P] [BorelSpace P] {μ : Measure P} [IsLocallyFiniteMeasure μ]
  {K : Set P}

def mask (s : ι → Prop) [DecidablePred s] : A →L[ℝ] BFamily ι A :=
  LinearMap.mkContinuous {
    toFun := fun a => bf (fun i => if s i then a else 0) ‖a‖
      (fun i => by split <;> simp)
    map_add' := by
      intro x y
      ext i
      change (if s i.ofTopology then x+y else 0) =
        (if s i.ofTopology then x else 0) + (if s i.ofTopology then y else 0)
      split <;> simp
    map_smul' := by
      intro c x
      ext i
      change (if s i.ofTopology then c • x else 0) = c • (if s i.ofTopology then x else 0)
      split <;> simp
  } 1 (fun x => by
    rw [one_mul]
    refine (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr ?_
    intro i
    change ‖if s i.ofTopology then x else 0‖ ≤ _
    split <;> simp)

theorem mask_le (s : ι → Prop) [DecidablePred s] (x : A) : ‖mask s x‖ ≤ ‖x‖ := by
  refine (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr ?_
  intro i
  change ‖if s i.ofTopology then x else 0‖ ≤ _
  split <;> simp

variable [CompleteSpace A] [Countable κ]
  {a : κ → P → A} {w : κ → ℝ} {φ : (ℤ → ℝ) → P → ℝ}

def KernelSmooth (φ : (ℤ → ℝ) → P → ℝ) : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (v : E → ℤ → ℝ), (∀ i, ContDiff ℝ ∞ fun x => v x i) →
    ContDiff ℝ ∞ (fun z : E × P => φ (v z.1) z.2)

theorem KernelSmooth.avg (hs : KernelSmooth φ) (hK : IsCompact K)
    {g : P → BFamily ι A} (hg : ContinuousOn g K) :
    SmoothFamily fun i v => ∫ u in K, φ v u • atLabel i (g u) ∂μ := by
  constructor
  intro E _ _ _ v hv
  let := FiniteDimensional.proper ℝ E
  let T : P → ℝ →L[ℝ] BFamily ι A := fun u => (1 : ℝ →L[ℝ] ℝ).smulRight (g u)
  have ht : ContinuousOn T K := (ContinuousLinearMap.smulRightL ℝ ℝ (BFamily ι A) 1).continuous.comp_continuousOn hg
  refine ⟨fun x => ∫ u in K, T u (φ (v x) u) ∂μ,
    contDiff_infty.mpr (fun n => param_cd n (hs v hv) ht hK),fun x i => ?_⟩
  have hc : Continuous (fun u => φ (v x) u) :=
    (hs v hv).continuous.comp (continuous_const.prodMk continuous_id)
  have hi : IntegrableOn (fun u => T u (φ (v x) u)) K μ :=
    (ht.clm_apply hc.continuousOn).integrableOn_compact hK
  rw [← ContinuousLinearMap.integral_comp_comm (atLabel i) hi]
  simp only [T,ContinuousLinearMap.smulRight_apply,_root_.one_apply_eq_self,map_smul]

theorem KernelSmooth.masked (hs : KernelSmooth φ) (hK : IsCompact K)
    (ha : ∀ q, ContinuousOn (a q) K) (hw : Summable w)
    (hb : ∀ q u, u ∈ K → ‖a q u‖ ≤ w q) (s : κ → ι → Prop) [∀ q, DecidablePred (s q)] :
    ∃ G : ι → (ℤ → ℝ) → A, SmoothFamily G ∧ ∀ i v,
      HasSum (fun q => ∫ u in K, φ v u • (if s q i then a q u else 0) ∂μ) (G i v) := by
  let g := fun u => ∑' q, mask (s q) (a q u)
  have he (q : κ) (u : P) (hu : u ∈ K) : ‖mask (s q) (a q u)‖ ≤ w q :=
    (mask_le _ _).trans (hb q u hu)
  have hg : ContinuousOn g K := continuousOn_tsum
    (fun q => (mask (s q)).continuous.comp_continuousOn (ha q)) hw he
  refine ⟨_,hs.avg (μ := μ) hK hg,fun i v => ?_⟩
  have hc : Continuous (fun u => φ v u) :=
    (hs (fun _ : ℝ => v) (fun _ => contDiff_const)).continuous.comp
      ((continuous_const (y := (0:ℝ))).prodMk continuous_id)
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
  apply hasSum_integral_of_dominated_convergence (fun q _ => C * w q)
  · intro q
    apply ContinuousOn.aestronglyMeasurable _ hK.measurableSet
    split
    · exact hc.continuousOn.smul (ha q)
    · exact hc.continuousOn.smul continuousOn_const
  · intro q
    filter_upwards [ae_restrict_mem hK.measurableSet] with u hu
    rw [norm_smul]
    refine mul_le_mul (hC u hu) ?_ (norm_nonneg _) ((norm_nonneg _).trans (hC u hu))
    split
    · exact hb q u hu
    · rw [norm_zero]; exact (norm_nonneg _).trans (hb q u hu)
  · exact Eventually.of_forall fun _ => hw.mul_left C
  · exact continuousOn_const.integrableOn_compact hK
  · filter_upwards [ae_restrict_mem hK.measurableSet] with u hu
    have h : Summable fun q => mask (s q) (a q u) :=
      .of_norm_bounded hw fun q => he q u hu
    exact (h.hasSum.mapL (atLabel i)).const_smul _

theorem smooth_average {f : ι × κ → (ℤ → ℝ) → P → ℝ}
    (hf : Pattern f) (hs : ∀ i, KernelSmooth (f i)) (hK : IsCompact K)
    (ha : ∀ q, ContinuousOn (a q) K) (hw : Summable w)
    (hb : ∀ q u, u ∈ K → ‖a q u‖ ≤ w q) :
    SmoothFamily (fun i v => ∑' q, ∫ u in K, f (i,q) v u • a q u ∂μ) ∧
    ∀ i v, Summable (fun q => ∫ u in K, f (i,q) v u • a q u ∂μ) := by
  classical
  let : Fintype (Set.range f) := Set.Finite.fintype hf
  let r : ι → κ → Set.range f := fun i q => ⟨f (i,q),_,rfl⟩
  have hs' (j : Set.range f) : KernelSmooth j.val := by
    obtain ⟨t,ht⟩ := j.property
    rw [← ht]
    exact hs t
  choose G hG h using fun j => KernelSmooth.masked (hs' j) (μ:=μ) hK ha hw hb (fun q i => r i q = j)
  have hsum (i : ι) (v : ℤ → ℝ) :
      HasSum (fun q => ∫ u in K, f (i,q) v u • a q u ∂μ) (∑ j, G j i v) := by
    convert hasSum_sum (s:=Finset.univ) (fun j _ => h j i v) using 1
    funext q
    rw [Finset.sum_eq_single (r i q)]
    · simp [r]
    · intro j _ hj
      simp [Ne.symm hj]
    · simp
  refine ⟨?_,fun i v => (hsum i v).summable⟩
  simp_rw [fun i v => (hsum i v).tsum_eq]
  exact SmoothFamily.sum _ (fun j _ => hG j)

end Bost.An.Rows
