module

public import Bost.Lafforgue.Poincare.EquivariantWeightedSteps

@[expose] public section

open Set Filter Topology MeasureTheory ContinuousLinearMap
open scoped ENNReal

namespace Bost.Lafforgue

set_option backward.isDefEq.respectTransparency false

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
theorem finite_cell_partition (K : Set V) (hK : IsCompact K) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (N : ℕ) (c : Fin N → V) (A : Fin N → Set V),
      (∀ i,c i ∈ K ∧ MeasurableSet (A i) ∧ A i ⊆ K ∧ A i ⊆ Metric.ball (c i) δ) ∧
      Pairwise (fun i j => Disjoint (A i) (A j)) ∧ ∀ x ∈ K, ∃ i,x ∈ A i := by
  classical
  obtain ⟨t,ht,hfin,hcov⟩ := hK.finite_cover_balls hδ
  let : Fintype t := hfin.fintype
  let N := Fintype.card t
  let e := Fintype.equivFin t
  let c := fun i : Fin N => ((e.symm i : t) : V)
  let A := fun i : Fin N => (K ∩ Metric.ball (c i) δ) \ (⋃ j ∈ {j : Fin N | j < i}, Metric.ball (c j) δ)
  refine ⟨N,c,A,fun i => ⟨ht (e.symm i).2,?_ ,fun x hx => hx.1.1,fun x hx => hx.1.2⟩,?_ ,?_⟩
  · exact (hK.isClosed.measurableSet.inter measurableSet_ball).diff (MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ => measurableSet_ball)
  · intro i j hij
    rw [Set.disjoint_left]
    intro x hx hy
    rcases lt_or_gt_of_ne hij with h | h
    · exact hy.2 (mem_iUnion₂.2 ⟨i,h,hx.1.2⟩)
    · exact hx.2 (mem_iUnion₂.2 ⟨j,h,hy.1.2⟩)
  · intro x hx
    obtain ⟨v,hv,hxv⟩ := mem_iUnion₂.1 (hcov hx)
    let i : Fin N := e ⟨v,hv⟩
    have hi : x ∈ Metric.ball (c i) δ := by simpa [c,i] using hxv
    let S := Finset.univ.filter (fun i : Fin N => x ∈ Metric.ball (c i) δ)
    have hS : S.Nonempty := ⟨i,Finset.mem_filter.2 ⟨Finset.mem_univ _,hi⟩⟩
    let j := S.min' hS
    have hj := Finset.min'_mem S hS
    refine ⟨j,⟨⟨hx,(Finset.mem_filter.1 hj).2⟩,?_⟩⟩
    intro h
    obtain ⟨k,hk,hkx⟩ := mem_iUnion₂.1 h
    exact (not_lt_of_ge (Finset.min'_le S k (Finset.mem_filter.2 ⟨Finset.mem_univ _,hkx⟩))) hk

namespace Chart

variable (C : Chart V Q)

theorem shellStep_approx_continuous {f : V → Lam V} (hf : Continuous f) (hfc : HasCompactSupport f)
    (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (_hpt : p ≠ ∞) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (H : C.ShellSteps (Fin N)) (c : Fin N → ℂ),
      (eLpNorm (fun x => wt s x • (f x-stepForm H.cell H.direction c x)) p C.vol).toReal < ε := by
  classical
  by_cases hf₀ : f = 0
  · refine ⟨0,⟨Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i,fun i => Fin.elim0 i,Fin.elim0,fun i => Fin.elim0 i,Fin.elim0,fun i => Fin.elim0 i⟩,Fin.elim0,?_⟩
    simp [hf₀,stepForm,hε]
  · have hf₁ : ∃ x,f x ≠ 0 := by
      by_contra h
      push Not at h
      exact hf₀ (funext h)
    obtain ⟨x₀,hx₀⟩ := hf₁
    let v₀ := ((‖f x₀‖)⁻¹ : ℝ) • f x₀
    have hv₀ : ‖v₀‖ = 1 := by rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg _)),inv_mul_cancel₀ (norm_ne_zero_iff.2 hx₀)]
    let K := tsupport f
    have hK := hfc.isCompact
    obtain ⟨R,hR⟩ := hK.isBounded.subset_closedBall (0:V)
    let B := Real.exp (|s| * |R|)
    let D : ℝ≥0∞ := eLpNorm (K.indicator (fun _ => (1:ℝ))) p C.vol
    have hD : D ≠ ∞ := (memLp_indicator_const p hK.isClosed.measurableSet.nullMeasurableSet (1:ℝ) (Or.inr hK.measure_lt_top.ne)).eLpNorm_ne_top
    let η := ε/(2*(B*D.toReal+1))
    have hη : 0 < η := by dsimp [η,B]; positivity
    obtain ⟨δ,hδ,hδf⟩ := Metric.uniformContinuousOn_iff.1 (hK.uniformContinuousOn_of_continuous hf.continuousOn) η hη
    let δ' := min δ 1
    have hδ' : 0 < δ' := lt_min hδ zero_lt_one
    obtain ⟨N,c,A,hA,hAd,hAc⟩ := finite_cell_partition K hK hδ'
    let u := fun i => if h : f (c i) = 0 then v₀ else ((‖f (c i)‖)⁻¹:ℝ) • f (c i)
    let d := fun i => ((‖f (c i)‖:ℝ):ℂ)
    have hu (i : Fin N) : ‖u i‖ = 1 := by
      unfold u
      split
      · exact hv₀
      · rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg _)),inv_mul_cancel₀ (norm_ne_zero_iff.2 ‹f (c i) ≠ 0›)]
    have hud (i : Fin N) : d i • u i = f (c i) := by
      unfold d u
      split
      · simp [‹f (c i) = 0›]
      · rw [← Complex.coe_smul,smul_smul,← Complex.ofReal_mul,mul_inv_cancel₀ (norm_ne_zero_iff.2 ‹f (c i) ≠ 0›),Complex.ofReal_one,one_smul]
    have hRad (i : Fin N) (x : V) (hx : x ∈ A i) : |‖x‖-‖c i‖| ≤ 1 := by
      have h := abs_norm_sub_norm_le x (c i)
      have hd := Metric.mem_ball.1 ((hA i).2.2.2 hx)
      rw [dist_eq_norm] at hd
      exact (h.trans hd.le).trans (min_le_right _ _)
    let H : C.ShellSteps (Fin N) := ⟨A,fun i => (hA i).2.1,hAd,
      fun i => (lt_of_le_of_lt (measure_mono (hA i).2.2.1) hK.measure_lt_top).ne,u,hu,fun i => ‖c i‖,hRad⟩
    refine ⟨N,H,d,?_⟩
    have hme : AEStronglyMeasurable (fun x => wt s x • (f x-stepForm A u d x)) C.vol :=
      (sch_continuous_wt s).aestronglyMeasurable.smul (hf.aestronglyMeasurable.sub (stepForm_aesm C.vol A (fun i => (hA i).2.1) u d))
    have hnorm (x : V) : ‖wt s x • (f x-stepForm A u d x)‖ ≤ (B*η) * ‖K.indicator (fun _ => (1:ℝ)) x‖ := by
      by_cases hx : x ∈ K
      · obtain ⟨i,hi⟩ := hAc x hx
        rw [stepForm_at A hAd u d hi,hud,indicator_of_mem hx,norm_one,mul_one,norm_smul,Real.norm_of_nonneg (show 0 ≤ wt s x from (Real.exp_pos _).le)]
        have hw : wt s x ≤ B := by
          apply Real.exp_le_exp.2
          calc _ ≤ |s| * ‖x‖ := by rw [← neg_mul,← abs_neg s]; exact mul_le_mul_of_nonneg_right (le_abs_self (-s)) (norm_nonneg x)
            _ ≤ _ := mul_le_mul_of_nonneg_left ((mem_closedBall_zero_iff.1 (hR hx)).trans (le_abs_self _)) (abs_nonneg _)
        have hd := Metric.mem_ball.1 ((hA i).2.2.2 hi)
        have hdist := hδf x hx (c i) (hA i).1 (hd.trans_le (min_le_left _ _))
        rw [dist_eq_norm] at hdist
        exact mul_le_mul hw hdist.le (norm_nonneg _) (Real.exp_pos _).le
      · rw [image_eq_zero_of_notMem_tsupport hx,stepForm_outside A u d (fun i hi => hx ((hA i).2.2.1 hi)),sub_self,smul_zero,norm_zero,indicator_of_notMem hx,norm_zero,mul_zero]
    have hb := eLpNorm_le_mul_eLpNorm_of_ae_le_mul hme (.of_forall hnorm) p
    have hb' : (eLpNorm (fun x => wt s x • (f x-stepForm A u d x)) p C.vol).toReal ≤ B*η*D.toReal := by
      refine (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hD) hb).trans_eq ?_
      rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)]
    refine hb'.trans_lt ?_
    dsimp [η]
    rw [mul_comm B,mul_assoc,div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
    nlinarith [mul_nonneg hε.le (mul_nonneg (show 0 ≤ B from (Real.exp_pos _).le) (ENNReal.toReal_nonneg (a := D)))]

theorem dense_shellSteps (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hpt : p ≠ ∞) :
    Dense {f : C.wLp s p | ∃ (N : ℕ) (H : C.ShellSteps (Fin N)) (c : Fin N → ℂ), f = H.wLp s p c} := by
  let A := {f : C.wLp s p | ∃ (N : ℕ) (H : C.ShellSteps (Fin N)) (c : Fin N → ℂ), f = H.wLp s p c}
  have hD (f : C.wLp s p) (hf : ∃ ω : TForm V,ω.IsTest ∧ (f : C.Amb) = C.ambOf (C.frmT ω)) : f ∈ closure A := by
    obtain ⟨ω,hω,he⟩ := hf
    apply Metric.mem_closure_iff.2
    intro ε hε
    obtain ⟨N,H,c,hb⟩ := C.shellStep_approx_continuous (C.pt_isTest_continuous ω hω)
      (C.pt_isTest_hasCompactSupport ω hω) s p hpt hε
    refine ⟨H.wLp s p c,⟨N,H,c,rfl⟩,?_⟩
    rw [dist_eq_norm,C.norm_wLp,Submodule.coe_sub]
    have h1 : ((f : C.Amb) : V → Lam V) =ᵐ[C.vol] C.frmT ω := by rw [he]; exact C.pt_coe_ambOf (C.pt_isTest_continuous ω hω).aestronglyMeasurable
    have h2 := H.wLp_ae s p c
    have h3 := AEEqFun.coeFn_sub (f : C.Amb) (H.wLp s p c : C.Amb)
    have he' : (fun x => wt s x • ((f : C.Amb)-(H.wLp s p c : C.Amb)) x) =ᵐ[C.vol]
        fun x => wt s x • (C.frmT ω x-stepForm H.cell H.direction c x) := by
      filter_upwards [h1,h2,h3] with x h1 h2 h3
      rw [h3,Pi.sub_apply,h1,h2]
    rwa [eLpNorm_congr_ae he']
  intro f
  exact closure_minimal hD isClosed_closure (C.dense_test hpt f)

end Chart

end Bost.Lafforgue
