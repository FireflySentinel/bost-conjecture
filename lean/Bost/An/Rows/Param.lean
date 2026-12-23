module

public import Bost.An.Rows.Uniform

@[expose] public section

noncomputable section
open scoped ContDiff
open Set MeasureTheory Filter Topology Metric
namespace Bost.An.Rows
variable {E P : Type} {G B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [SecondCountableTopology P]
  [MeasurableSpace P] [BorelSpace P] [NormedAddCommGroup G] [NormedSpace ℝ G]
  [CompleteSpace G] [NormedAddCommGroup B] [NormedSpace ℝ B]
  {μ : Measure P} [IsLocallyFiniteMeasure μ] {K : Set P}

omit [NormedSpace ℝ P] [CompleteSpace G] in
theorem param_deriv {F : E × P → G} {D : E × P → E →L[ℝ] G}
    (hF : ContinuousOn F (univ ×ˢ K)) (hD : ContinuousOn D (univ ×ˢ K))
    (hderiv : ∀ x p, HasFDerivAt (fun y => F (y,p)) (D (x,p)) x)
    (hK : IsCompact K) (x : E) :
    HasFDerivAt (fun y => ∫ p in K, F (y,p) ∂μ) (∫ p in K, D (x,p) ∂μ) x := by
  obtain ⟨C,hC⟩ := ((isCompact_closedBall x 1).prod hK).exists_bound_of_continuousOn
    (hD.mono (prod_mono (subset_univ _) Subset.rfl))
  have hFd (y : E) : ContinuousOn (fun p => F (y,p)) K :=
    hF.comp (continuous_const.prodMk continuous_id).continuousOn (fun p hp => ⟨trivial,hp⟩)
  have hDd (y : E) : ContinuousOn (fun p => D (y,p)) K :=
    hD.comp (continuous_const.prodMk continuous_id).continuousOn (fun p hp => ⟨trivial,hp⟩)
  have hi : Integrable (fun _ : P => C) (μ.restrict K) :=
    ContinuousOn.integrableOn_compact hK continuous_const.continuousOn
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le
    (μ := μ.restrict K) (s := closedBall x 1) (bound := fun _ => C)
    (closedBall_mem_nhds x (by norm_num))
    (Filter.Eventually.of_forall fun y => (hFd y).aestronglyMeasurable hK.measurableSet)
    (ContinuousOn.integrableOn_compact hK (hFd x))
    ((hDd x).aestronglyMeasurable hK.measurableSet) _ hi
  · exact Filter.Eventually.of_forall (fun p y _ => hderiv y p)
  · filter_upwards [ae_restrict_mem hK.measurableSet] with p hp
    intro y hy
    exact hC (y,p) ⟨hy,hp⟩

theorem param_cd (n : ℕ) {F : E × P → B} {T : P → B →L[ℝ] G}
    (hF : ContDiff ℝ ∞ F) (hT : ContinuousOn T K) (hK : IsCompact K) :
    ContDiff ℝ n (fun x => ∫ p in K, T p (F (x,p)) ∂μ) := by
  induction n generalizing G B with
  | _ =>
    let D : E × P → E →L[ℝ] B := fun z =>
      (fderiv ℝ F z).comp (ContinuousLinearMap.inl ℝ E P)
    have hD : ContDiff ℝ ∞ D :=
      (hF.fderiv_right (by simp)).clm_comp contDiff_const
    let U : P → (E →L[ℝ] B) →L[ℝ] E →L[ℝ] G :=
      fun p => ContinuousLinearMap.compL ℝ E B G (T p)
    have hU : ContinuousOn U K :=
      (ContinuousLinearMap.compL ℝ E B G).continuous.comp_continuousOn hT
    have hd : ∀ x, HasFDerivAt (fun y => ∫ p in K, T p (F (y,p)) ∂μ)
        (∫ p in K, U p (D (x,p)) ∂μ) x := by
      apply param_deriv (F := fun z => T z.2 (F z)) (D := fun z => U z.2 (D z)) _ _ _ hK
      · exact (hT.comp continuous_snd.continuousOn fun _ h => h.2).clm_apply hF.continuous.continuousOn
      · exact (hU.comp continuous_snd.continuousOn fun _ h => h.2).clm_apply hD.continuous.continuousOn
      · intro x p
        have hf := (hF.differentiable (by simp)).differentiableAt.hasFDerivAt (x := (x,p))
        exact (T p).hasFDerivAt.comp x (hf.comp x
          ((hasFDerivAt_id x).prodMk (hasFDerivAt_const p x)))
    first
    | exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt)
    | rename_i n ih _ _ _ _ _
      rw [Nat.cast_add, Nat.cast_one]
      exact contDiff_succ_iff_hasFDerivAt.mpr ⟨_,ih hD hU,hd⟩

end Bost.An.Rows
