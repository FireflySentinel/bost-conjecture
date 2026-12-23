module

public import Bost.LocallyCompact.HaarModerateAverage

@[expose] public section

noncomputable section
open Set Filter ContinuousLinearMap MeasureTheory MeasureTheory.Measure TopologicalSpace
open scoped Topology CStarAlgebra

namespace Bost.LocallyCompact.HaarModerateWeight

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (α : IsometricAction ℂ G A) [α.StronglyContinuous] [α.PreservesStar]
    {μ : Measure G} {K : Set G} (w : HaarModerateWeight μ K)

omit [PartialOrder A] [StarOrderedRing A] in
private theorem tendsto_zero_of_dense_tests (L : ℕ → A →L[ℝ] A) (hL : ∀ n, ‖L n‖ ≤ 2)
    (z : ℕ → A) (x : A) (hx : x ∈ closure (range z))
    (hz : ∀ i, Tendsto (fun n => L n (z i)) atTop (𝓝 0)) :
    Tendsto (fun n => L n x) atTop (𝓝 0) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨_,⟨j,rfl⟩,hj⟩ := Metric.mem_closure_iff.mp hx (ε/4) (by positivity)
  have hApprox : ‖x-z j‖ < ε/4 := by simpa only [dist_eq_norm] using hj
  obtain ⟨n,hn⟩ := Metric.tendsto_atTop.mp (hz j) (ε/2) (by positivity)
  refine ⟨n,fun k hk => ?_⟩
  have hErr : ‖L k (x-z j)‖ ≤ 2*‖x-z j‖ := ((L k).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (hL k) (norm_nonneg _))
  have hSum : ‖L k x‖ ≤ ‖L k (x-z j)‖+‖L k (z j)‖ := by
    calc
      _ = ‖L k (x-z j+z j)‖ := congrArg (fun y => ‖L k y‖) (sub_add_cancel x (z j)).symm
      _ ≤ _ := by rw [map_add]; exact norm_add_le _ _
  have hn' : ‖L k (z j)‖ < ε/2 := by simpa only [dist_zero_right] using hn k hk
  rw [dist_zero_right]
  linarith

omit [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [PartialOrder A] [StarOrderedRing A] [α.PreservesStar] in
private theorem mem_closure_denseOrbit (a : A) (g : G) :
    α g a ∈ closure (range fun i => α (denseSeq G i) a) := by
  have h := mem_closure_image (IsometricAction.StronglyContinuous.continuous_orbit (α := α) a).continuousAt
    (denseRange_denseSeq G g)
  simpa only [← Set.range_comp,Function.comp_def] using h

omit [IsTopologicalGroup G] [α.PreservesStar] in
theorem exists_quasicentralAverageSequence (J : OAI.Pureness.ClosedStarIdeal A)
    (hJ : ∀ g a, a ∈ J.ideal → α g a ∈ J.ideal)
    (F W : Finset A) (hW : ∀ x ∈ W, x ∈ J.ideal) :
    ∃ e : ℕ → A, (∀ n, e n ∈ J.ideal ∧ 0 ≤ e n ∧ ‖e n‖ ≤ 1) ∧
      (∀ a ∈ F, Tendsto (fun n => a*w.averageAction α (e n)-w.averageAction α (e n)*a) atTop (𝓝 0)) ∧
      (∀ x ∈ W, Tendsto (fun n => w.averageAction α (e n)*x) atTop (𝓝 x)) := by
  classical
  let g := denseSeq G
  let F' (n : ℕ) := (Finset.range (n+1)).biUnion fun i => F.image (α (g i))
  let W' (n : ℕ) := (Finset.range (n+1)).biUnion fun i => W.image (α (g i))
  let δ (n : ℕ) : ℝ := 1/(n+1)
  have hδ (n : ℕ) : 0 < δ n := by unfold δ; positivity
  have hW' (n : ℕ) (x : A) (hx : x ∈ W' n) : x ∈ J.ideal := by
    obtain ⟨i,hi,hy⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨y,hy',rfl⟩ := Finset.mem_image.mp hy
    exact hJ (g i) y (hW y hy')
  choose e heJ he he₁ hE hF using fun n =>
    OAI.Quasicentral.exists_quasicentral_contraction J (F' n) (W' n) (hW' n) (hδ n)
  have hNorm (n : ℕ) : ‖e n‖ ≤ 1 := (CStarAlgebra.norm_le_one_iff_of_nonneg _ (he n)).mpr (he₁ n)
  let L (n : ℕ) : A →L[ℝ] A := (ContinuousLinearMap.mul ℝ A).flip (e n)-ContinuousLinearMap.mul ℝ A (e n)
  let R (n : ℕ) : A →L[ℝ] A := 1-ContinuousLinearMap.mul ℝ A (e n)
  have hL (n : ℕ) : ‖L n‖ ≤ 2 := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro x
    change ‖x*e n-e n*x‖ ≤ 2*‖x‖
    calc
      _ ≤ ‖x*e n‖+‖e n*x‖ := norm_sub_le _ _
      _ ≤ ‖x‖+‖x‖ := add_le_add
        ((norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_left (hNorm n) (norm_nonneg _)).trans_eq (mul_one _)))
        ((norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_right (hNorm n) (norm_nonneg _)).trans_eq (one_mul _)))
      _ = _ := by ring
  have hR (n : ℕ) : ‖R n‖ ≤ 2 := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro x
    change ‖x-e n*x‖ ≤ 2*‖x‖
    calc
      _ ≤ ‖x‖+‖e n*x‖ := norm_sub_le _ _
      _ ≤ ‖x‖+‖x‖ := add_le_add le_rfl
        ((norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_right (hNorm n) (norm_nonneg _)).trans_eq (one_mul _)))
      _ = _ := by ring
  have hδLim : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hLF (a : A) (ha : a ∈ F) (i : ℕ) : Tendsto (fun n => L n (α (g i) a)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hδLim
    filter_upwards [eventually_ge_atTop i] with n hn
    exact (hF n _ (Finset.mem_biUnion.mpr ⟨i,Finset.mem_range.mpr (Nat.lt_succ_of_le hn),
      Finset.mem_image_of_mem _ ha⟩)).le
  have hRW (x : A) (hx : x ∈ W) (i : ℕ) : Tendsto (fun n => R n (α (g i) x)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hδLim
    filter_upwards [eventually_ge_atTop i] with n hn
    exact hE n _ (Finset.mem_biUnion.mpr ⟨i,Finset.mem_range.mpr (Nat.lt_succ_of_le hn),
      Finset.mem_image_of_mem _ hx⟩)
  refine ⟨e,fun n => ⟨heJ n,he n,hNorm n⟩,?_,?_⟩
  · intro a ha
    let C := ContinuousLinearMap.mul ℝ A a-(ContinuousLinearMap.mul ℝ A).flip a
    change Tendsto (fun n => C (w.averageAction α (e n))) atTop (𝓝 0)
    apply w.tendsto_averageAction_apply α C e hNorm 0
    intro s
    have h := tendsto_zero_of_dense_tests L hL _ _ (mem_closure_denseOrbit α a s⁻¹) (hLF a ha)
    have h' := (α.continuous s).continuousAt.tendsto.comp h
    have ha' : α s (α s⁻¹ a)=a := by rw [← α.mul_apply,mul_inv_cancel,α.one_apply]
    simpa only [Function.comp_def,map_zero,L,C,_root_.sub_apply,
      ContinuousLinearMap.flip_apply,ContinuousLinearMap.mul_apply',map_sub,map_mul,ha'] using h'
  · intro x hx
    let C := (ContinuousLinearMap.mul ℝ A).flip x
    change Tendsto (fun n => C (w.averageAction α (e n))) atTop (𝓝 x)
    apply w.tendsto_averageAction_apply α C e hNorm x
    intro s
    have h := tendsto_zero_of_dense_tests R hR _ _ (mem_closure_denseOrbit α x s⁻¹) (hRW x hx)
    have h' := (α.continuous s).continuousAt.tendsto.comp h
    have hx' : α s (α s⁻¹ x)=x := by rw [← α.mul_apply,mul_inv_cancel,α.one_apply]
    have h₀ : Tendsto (fun n => x-α s (e n)*x) atTop (𝓝 0) := by
      simpa only [Function.comp_def,map_zero,R,_root_.sub_apply,one_apply_eq_self,
        ContinuousLinearMap.mul_apply',map_sub,map_mul,hx'] using h'
    simpa only [C,ContinuousLinearMap.flip_apply,ContinuousLinearMap.mul_apply',sub_sub_cancel,sub_zero] using
      (tendsto_const_nhds (x := x)).sub h₀

end Bost.LocallyCompact.HaarModerateWeight
