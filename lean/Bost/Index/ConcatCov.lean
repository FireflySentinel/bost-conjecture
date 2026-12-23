module

public import Bost.Index.ConcatExpand
public import Bost.An.Ops.Locality

@[expose] public section

noncomputable section
open Function Set MeasureTheory MeasureTheory.VectorMeasure Filter Topology

namespace Bost.Index.Concat

open Bost.An Bost.An.Gr Bost.Index Bost.LocallyCompact Bost.LocallyCompact.VectorKernelSampling

theorem form_congr {H : Type*} [Group H] (C : Conn H) {b b' : ℤ → H} {v : ℤ → ℝ}
    (h : ∀ s i, C.a v b s i = C.a v b' s i) (l : ℤ) : C.form b l v = C.form b' l v := by
  unfold Conn.form
  congr 1
  funext i
  simp only [Conn.endpoint, Conn.theta, h]

theorem adm_of_openCuts {v : ℤ → ℝ} (hv : Ops.OpenCuts v) : Adm v :=
  ⟨fun _ _ hij _ => hv.strict.monotone hij, by
    obtain ⟨j, hj⟩ := hv.past
    refine ⟨j, ?_, hj.le⟩
    by_contra h
    have := hv.strict (not_le.1 h)
    linarith⟩

theorem hasSum_mul_gr {𝒟 : Type*} [NormedRing 𝒟] {ι : Type*} (X0 : Gr 𝒟)
    (hX : ∀ J (x : 𝒟), X0 J * x = x * X0 J) {c : ι → 𝒟} {F : ι → Gr 𝒟} {F' : Gr 𝒟}
    (h : ∀ K, HasSum (fun i => c i * F i K) (F' K)) (I : Finset ℤ) :
    HasSum (fun i => c i * (X0 * F i) I) ((X0 * F') I) := by
  simp only [mul_apply, Finset.mul_sum, mul_smul_comm]
  refine hasSum_sum fun J _ => HasSum.const_smul _ ?_
  have e : (fun i => c i * (X0 J * F i (I \ J))) = fun i => X0 J * (c i * F i (I \ J)) :=
    funext fun i => by rw [← mul_assoc, ← mul_assoc, hX]
  rw [e]
  exact (h (I \ J)).mul_left (X0 J)

variable {G : Type*} [Group G] {X : Type*} {Gh 𝒟 : Type*} [MulAction G X] [Monoid Gh]
  [MeasurableSpace Gh] [NormedRing 𝒟] [NormedAlgebra ℝ 𝒟] [CompleteSpace 𝒟]
  (S : Setting G X Gh 𝒟)

theorem form_col (hC : S.C.RespectsCosetLabels S.o) {b : ℤ → X} (hb : FiniteJumps b)
    {v : ℤ → ℝ} (hv : Ops.OpenCuts v) (g : Fin 1 → Gh) :
    S.C.form (S.lift (S.col b g)) 0 v = S.C.form (S.lift b) 0 v := by
  have h1 : Tame (S.lift fun j => (S.W.total g)⁻¹ • b j) :=
    tame_lift S (L := fun j => (S.W.total g)⁻¹ • b j) (hb.comp _)
  have h2 : Tame fun j => (S.W.total g)⁻¹ * S.σ (b j) := hb.comp fun x => (S.W.total g)⁻¹ * S.σ x
  rw [hv.form S.C (tame_lift S (jumps_col S hb g)) h1 (m := 0) (fun i hi => by
      simp only [Setting.lift, comp_apply, col_apply, Nat.cast_zero, add_zero,
        ext_nonpos S b g hi]) le_rfl le_rfl,
    form_congr S.C (b' := fun j => (S.W.total g)⁻¹ * S.σ (b j)) (fun s i => hC _ _ h1 h2
      (fun j => by simp only [Setting.lift, comp_apply, mul_smul, S.hσ]) v s i) 0]
  exact form_congr S.C (fun s i => S.C.left v (S.lift b) s i (S.W.total g)⁻¹) 0

theorem P_apply (f : Setting.Form X 𝒟) (b : ℤ → X) (w : ℤ → ℝ) (K : Finset ℤ) :
    S.P f b w K = ∫ᵛ g, f (S.col b g) w K ∂[rowMul; S.W.P 1] := by
  show ∫ᵛ g, simplex (w 0 + 0) 0 (S.integrand 0 1 f b g) w K ∂[rowMul; S.W.P 1] = _
  congr 1
  funext g
  simp only [simplex, simplexRaw, Gr.mk_apply, zero_mul, pow_zero, one_smul, Setting.integrand,
    Setting.transport, Conn.z, Conn.logZ, Nat.cast_zero, intervalIntegral.integral_same,
    Real.exp_zero, Pi.one_apply, map_one, one_mul, pull_shift_zero]

variable [Countable X]

theorem hasSum_P_gen (hS : Good S) {b : ℤ → X} (hb : FiniteJumps b) (Φ : (ℤ → X) → 𝒟) {M : ℝ}
    (hM : ∀ g : Fin 1 → Gh, ‖Φ (S.col b g)‖ ≤ M) :
    HasSum (fun y : range (lab S b (n := 0)) =>
      S.W.P 1 (lab S b (n := 0) ⁻¹' {(y : (ℤ → X) × (ℤ → X))}) * Φ (y : (ℤ → X) × (ℤ → X)).2)
      (∫ᵛ g, Φ (S.col b g) ∂[rowMul; S.W.P 1]) := by
  have h := hasSum_vint_label (S.W.P 1) (lab S b (n := 0)) (countable_range_lab S hb 0)
    (fun z => meas_lab S hS.meas b id (fun j => ⟨j, fun _ => rfl⟩) z) (fun y => Φ y.2) hM
  refine (hasSum_subtype_iff_of_support_subset (s := range (lab S b (n := 0))) (fun y hy => ?_)).2 h
  by_contra hn
  apply hy
  have he : lab S b (n := 0) ⁻¹' {y} = ∅ := by
    ext g'
    simp only [mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false]
    exact fun h => hn ⟨g', h⟩
  simp only [he, VectorMeasure.empty, zero_mul]

theorem hasSum_P (hS : Good S) {f : Setting.Form X 𝒟} (hf : Inp f) {b : ℤ → X}
    (hb : FiniteJumps b) {w : ℤ → ℝ} (hw : MonoTo 0 w) (K : Finset ℤ) :
    HasSum (fun y : range (lab S b (n := 0)) =>
      S.W.P 1 (lab S b (n := 0) ⁻¹' {(y : (ℤ → X) × (ℤ → X))}) *
        f (y : (ℤ → X) × (ℤ → X)).2 w K) (S.P f b w K) := by
  obtain ⟨M, hM⟩ := hf.bdd K
  rw [P_apply]
  exact hasSum_P_gen S hS hb (fun c => f c w K) fun g => hM _ _ (jumps_col S hb g) hw

theorem summable_mu (hS : Good S) {b : ℤ → X} (hb : FiniteJumps b) :
    Summable fun y : range (lab S b (n := 0)) =>
      ‖S.W.P 1 (lab S b (n := 0) ⁻¹' {(y : (ℤ → X) × (ℤ → X))})‖ := by
  have : Countable (range (lab S b (n := 0))) := (countable_range_lab S hb 0).to_subtype
  exact summable_norm_part (S.W.P 1) _
    (fun y => meas_lab S hS.meas b id (fun j => ⟨j, fun _ => rfl⟩) _)
    (fun y y' hyy' => Set.disjoint_left.2 fun g h1 h2 =>
      hyy' (Subtype.ext ((mem_singleton_iff.1 h1).symm.trans (mem_singleton_iff.1 h2))))

omit [Countable X] in
theorem jumps_mem {b : ℤ → X} (hb : FiniteJumps b) (y : range (lab S b (n := 0))) :
    FiniteJumps (y : (ℤ → X) × (ℤ → X)).2 := by
  obtain ⟨_, g, rfl⟩ := y
  exact jumps_col S hb g

theorem hasSum_pd_P (hS : Good S) {f : Setting.Form X 𝒟} (hf : Inp f)
    (hf1 : ∀ L, FiniteJumps L → GCD 1 (f L))
    (hdf : ∀ K i, ∃ M, ∀ L w, FiniteJumps L → MonoTo 0 w → ‖pd i (fun w => f L w K) w‖ ≤ M)
    {b : ℤ → X} (hb : FiniteJumps b) {v : ℤ → ℝ} (hv : Ops.OpenCuts v) (i : ℤ) (K : Finset ℤ) :
    HasSum (fun y : range (lab S b (n := 0)) =>
      S.W.P 1 (lab S b (n := 0) ⁻¹' {(y : (ℤ → X) × (ℤ → X))}) *
        pd i (fun w => f (y : (ℤ → X) × (ℤ → X)).2 w K) v) (pd i (fun w => S.P f b w K) v) := by
  obtain ⟨M, hM⟩ := hdf K i
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hv.perturb i)
  have hmono : ∀ t ∈ Metric.ball (v i) ε, MonoTo 0 (update v i t) :=
    fun t ht => (adm_of_openCuts (hball t ht)).1
  have h0 := Metric.mem_ball_self hε (x := v i)
  have hbd : ∀ (y : range (lab S b (n := 0))) t, t ∈ Metric.ball (v i) ε →
      ‖S.W.P 1 (lab S b (n := 0) ⁻¹' {(y : (ℤ → X) × (ℤ → X))}) *
        pd i (fun w => f (y : (ℤ → X) × (ℤ → X)).2 w K) (update v i t)‖ ≤
      ‖S.W.P 1 (lab S b (n := 0) ⁻¹' {(y : (ℤ → X) × (ℤ → X))})‖ * M :=
    fun y t ht => (norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_left (hM _ _ (jumps_mem S hb y) (hmono t ht)) (norm_nonneg _))
  have hd := hasDerivAt_tsum_of_isPreconnected
    (g := fun (y : range (lab S b (n := 0))) t =>
      S.W.P 1 (lab S b (n := 0) ⁻¹' {(y : (ℤ → X) × (ℤ → X))}) *
        f (y : (ℤ → X) × (ℤ → X)).2 (update v i t) K)
    (g' := fun (y : range (lab S b (n := 0))) t =>
      S.W.P 1 (lab S b (n := 0) ⁻¹' {(y : (ℤ → X) × (ℤ → X))}) *
        pd i (fun w => f (y : (ℤ → X) × (ℤ → X)).2 w K) (update v i t))
    ((summable_mu S hS hb).mul_right M) Metric.isOpen_ball (convex_ball _ _).isPreconnected
    (fun y t _ => ((hf1 _ (jumps_mem S hb y) K).hasDerivAt_update le_rfl i v t).const_mul _)
    hbd h0 (hasSum_P S hS hf hb (hmono _ h0) K).summable h0
  have heq : (fun t => S.P f b (update v i t) K) =ᶠ[𝓝 (v i)] fun t =>
      ∑' y : range (lab S b (n := 0)), S.W.P 1 (lab S b (n := 0) ⁻¹' {(y : (ℤ → X) × (ℤ → X))}) *
        f (y : (ℤ → X) × (ℤ → X)).2 (update v i t) K := by
    filter_upwards [Metric.ball_mem_nhds _ hε] with t ht
    exact (hasSum_P S hS hf hb (hmono t ht) K).tsum_eq.symm
  rw [show pd i (fun w => S.P f b w K) v = deriv (fun t => S.P f b (update v i t) K) (v i) from rfl,
    (hd.congr_of_eventuallyEq heq).deriv]
  simp only [update_eq_self]
  refine (Summable.of_norm_bounded ((summable_mu S hS hb).mul_right M) fun y => ?_).hasSum
  simpa only [update_eq_self] using hbd y (v i) h0

theorem cov_P (hS : Good S) {f : Setting.Form X 𝒟} (hf : Inp f)
    (hf1 : ∀ L, FiniteJumps L → GCD 1 (f L))
    (hdf : ∀ K i, ∃ M, ∀ L w, FiniteJumps L → MonoTo 0 w → ‖pd i (fun w => f L w K) w‖ ≤ M)
    {b : ℤ → X} (hb : FiniteJumps b) {v : ℤ → ℝ} (hv : Ops.OpenCuts v) (I : Finset ℤ) :
    Ops.cov (S.C.liftForm 𝒟 (S.lift b) 0) (S.P f b) v I = S.D f b v I := by
  have hform : ∀ c : ℤ → X, c ∈ range (fun g : Fin 1 → Gh => S.col b g) →
      S.C.liftForm 𝒟 (S.lift c) 0 v = S.C.liftForm 𝒟 (S.lift b) 0 v := by
    rintro _ ⟨g, rfl⟩
    simp only [Conn.liftForm, form_col S hS.coset hb hv g]
  choose Md hMd using hdf
  choose Mf hMf using hf.bdd
  have hL : HasSum (fun y : range (lab S b (n := 0)) =>
      S.W.P 1 (lab S b (n := 0) ⁻¹' {(y : (ℤ → X) × (ℤ → X))}) *
        Ops.cov (S.C.liftForm 𝒟 (S.lift b) 0) (f (y : (ℤ → X) × (ℤ → X)).2) v I)
      (Ops.cov (S.C.liftForm 𝒟 (S.lift b) 0) (S.P f b) v I) := by
    simp only [Ops.cov, Gr.add_apply, mul_add]
    have hX : ∀ J (x : 𝒟), S.C.liftForm 𝒟 (S.lift b) 0 v J * x =
        x * S.C.liftForm 𝒟 (S.lift b) 0 v J := fun J x => mapHom_commute _ J x
    refine HasSum.add ?_ (hasSum_mul_gr _ hX (hasSum_P S hS hf hb (adm_of_openCuts hv).1) I)
    simp only [d_apply, Finset.mul_sum, mul_smul_comm]
    exact hasSum_sum fun i _ =>
      (hasSum_pd_P S hS hf hf1 (fun K i => ⟨Md K i, hMd K i⟩) hb hv i (I.erase i)).const_smul _
  have hR := hasSum_P_gen S hS hb
    (fun c => Ops.cov (S.C.liftForm 𝒟 (S.lift c) 0) (f c) v I)
    (M := ∑ i ∈ I, Md (I.erase i) i +
      ∑ J ∈ I.powerset, ‖S.C.liftForm 𝒟 (S.lift b) 0 v J‖ * Mf (I \ J)) fun g => by
      simp only [Ops.cov, hform _ ⟨g, rfl⟩, Gr.add_apply]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [d_apply]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        rw [norm_zsmul_neg_one_pow]
        exact hMd _ _ _ _ (jumps_col S hb g) (adm_of_openCuts hv).1
      · refine (norm_mul_apply_le _ _ I).trans (Finset.sum_le_sum fun J _ => ?_)
        exact mul_le_mul_of_nonneg_left (hMf _ _ _ (jumps_col S hb g) (adm_of_openCuts hv).1)
          (norm_nonneg _)
  have e : (fun y : range (lab S b (n := 0)) =>
      S.W.P 1 (lab S b (n := 0) ⁻¹' {(y : (ℤ → X) × (ℤ → X))}) *
        Ops.cov (S.C.liftForm 𝒟 (S.lift (y : (ℤ → X) × (ℤ → X)).2) 0)
          (f (y : (ℤ → X) × (ℤ → X)).2) v I) = fun y : range (lab S b (n := 0)) =>
      S.W.P 1 (lab S b (n := 0) ⁻¹' {(y : (ℤ → X) × (ℤ → X))}) *
        Ops.cov (S.C.liftForm 𝒟 (S.lift b) 0) (f (y : (ℤ → X) × (ℤ → X)).2) v I := by
    funext y
    obtain ⟨_, g, rfl⟩ := y
    simp only [Ops.cov, lab, hform _ ⟨g, rfl⟩]
  rw [show S.D f b v I = S.P (fun c => Ops.cov (S.C.liftForm 𝒟 (S.lift c) 0) (f c)) b v I by
    rw [Setting.D,P_apply,P_apply]
    apply VectorMeasure.integral_congr_ae
    refine ae_of_all _ fun g => ?_
    have hl := jumps_col S hb g
    have he := hv.form S.C (tame_lift S (jumps_trunc hl 0)) (tame_lift S hl) (m := 0)
      (fun i hi => by simp only [Setting.lift,Function.comp_apply,trunc,Nat.cast_zero,min_eq_left hi]) le_rfl le_rfl
    simp only [Ops.cov,Conn.liftForm,show (fun i => S.col b g (min i 0)) = trunc 0 (S.col b g) from rfl,he]]
  rw [P_apply]
  refine hL.unique ?_
  rw [← e]
  exact hR

end Bost.Index.Concat
