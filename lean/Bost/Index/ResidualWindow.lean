module

public import Bost.Index.ResidualSupport
public import Bost.Index.OldCoefficient

@[expose] public section

noncomputable section
open Function
open scoped Classical

namespace Bost.Index

open Bost.An Bost.An.Ops Bost.An.Gr Bost.An.Kernel Bost.LocallyCompact.HaarWords

variable {G : Type*} [Group G] (C : Conn G) (kind : ResidualKind) {b : ℤ → G} {k : ℤ}

def residualCore (v : ℤ → ℝ) (n : ℕ) : Gr ℝ :=
  match kind with
  | .even => R C b v n 0
  | .odd => S C b v n 0

theorem residualCore_based (hb : Tame b) (n : ℕ) :
    Based (hb.toFinset ∪ Finset.Icc 0 (n:ℤ)) (fun v => residualCore C kind (b:=b) v n) := by
  have hj (i : ℤ) (hi : b i ≠ b (i+1)) : i ∈ hb.toFinset ∪ Finset.Icc 0 (n:ℤ) :=
    Finset.mem_union_left _ (hb.mem_toFinset.mpr hi)
  have ht (i : ℤ) (hi : 0 ≤ i) (hm : i ≤ 0+(n:ℤ)) : i ∈ hb.toFinset ∪ Finset.Icc 0 (n:ℤ) :=
    Finset.mem_union_right _ (Finset.mem_Icc.mpr ⟨hi,by simpa only [zero_add] using hm⟩)
  cases kind
  · exact Based.kernelR C hj hb n 0 ht
  · exact Based.kernelS C hj hb n 0 ht

end Bost.Index

namespace Bost.Index.Setting

open Bost.An Bost.An.Gr Bost.An.Ops Bost.An.Kernel Bost.LocallyCompact.HaarWords
  Bost.LocallyCompact.VectorKernelSampling Bost.LocallyCompact Bost.Index.Concat
open MeasureTheory MeasureTheory.VectorMeasure

variable {G X Gh D : Type*} [Group G] [MulAction G X] [Monoid Gh] [MeasurableSpace Gh]
  [NormedRing D] [NormedAlgebra ℝ D] [CompleteSpace D] (S : Setting G X Gh D)

theorem residualCoeffForm_eq_core (kind : ResidualKind) (m : ℕ) {L : ℤ → X} {w : ℤ → ℝ}
    (hL : FiniteJumps L) (hw : OpenCuts w) :
    residualCoeffForm S kind m L w = residualCore S.C kind (b:=S.lift L) w m := by
  cases kind
  · change -(S.coeffC Kernel.cut m L w) = _
    rw [S.coeffC_eq m L hw (Concat.tame_lift S hL),neg_neg]
    rfl
  · rfl

theorem residualCoeffForm_recent (kind : ResidualKind) (m : ℕ) {L : ℤ → X} {w : ℤ → ℝ}
    (hL : FiniteJumps L) (hw : OpenCuts w) {I : Finset ℤ} {i : ℤ} (hi : i ∈ I) (hOld : w i ≤ w 0-1) :
    residualCoeffForm S kind m L w I = 0 := by
  have hneg := hw.strict.lt_iff_lt.mp (show w i < w 0 by linarith)
  have hCut : w (i+1-1) < w 0-7/8 := by rw [add_sub_cancel_right]; linarith
  have h := trimHistory_residual S.C (Concat.tame_lift S hL) hw hCut m I
  rw [S.residualCoeffForm_eq_core kind m hL hw]
  have hh : ∃ j ∈ I, j < i+1 ∧ j < 0 := ⟨i,hi,by omega,hneg⟩
  cases kind
  · exact h.1.trans (ite_eq_left hh)
  · exact h.2.trans (ite_eq_left hh)

theorem openCuts_shift {v : ℤ → ℝ} (hv : OpenCuts v) (k : ℤ) (hk : 0 ≤ k) :
    OpenCuts (v ∘ Reidx.shift k) := by
  refine ⟨fun _ _ hij => hv.strict (by simp only [Reidx.shift_apply]; omega),?_⟩
  obtain ⟨j,hj⟩ := hv.past
  refine ⟨j-k,?_⟩
  change v (j-k+k) < v (0+k)-1
  rw [sub_add_cancel,zero_add]
  linarith [hv.strict.monotone hk]

theorem residual_integrand_recent (kind : ResidualKind) (m : ℕ) {b : ℤ → X}
    (hb : FiniteJumps b) {g : Fin (m+1) → Gh} {f : Form X D} (hf : RecentOnOpenCuts f)
    {w : ℤ → ℝ} (hw : OpenCuts w) {I : Finset ℤ} {i : ℤ} (hi : i ∈ I) (hOld : w i ≤ w 0-1) :
    S.integrand m (residualCoeffForm S kind m) f b g w I = 0 := by
  unfold integrand
  rw [Gr.mul_apply]
  refine Finset.sum_eq_zero fun J _ => ?_
  by_cases hJ : i ∈ J
  · rw [Gr.mapHom_apply,Gr.smul_apply,S.residualCoeffForm_recent kind m (Concat.jumps_ext S hb g) hw hJ hOld,
      smul_zero,_root_.map_zero,zero_mul,smul_zero]
  · have hiJ : i-m ∈ (I\J).image (·-(m:ℤ)) :=
      Finset.mem_image_of_mem _ (Finset.mem_sdiff.mpr ⟨hi,hJ⟩)
    have hC : (w ∘ Reidx.shift (m:ℤ)) (i-m) ≤ (w ∘ Reidx.shift (m:ℤ)) 0-1 := by
      change w (i-m+m) ≤ w (0+m)-1
      rw [sub_add_cancel,zero_add]
      linarith [hw.strict.monotone (show (0:ℤ) ≤ m by omega)]
    rw [pull,push_shift_apply,hf _ _ _ (Concat.jumps_col S hb g) (openCuts_shift hw m (by omega)) _ hiJ hC,
      mul_zero,smul_zero]

theorem residual_integrand_low (kind : ResidualKind) (m : ℕ) {b : ℤ → X} (hb : FiniteJumps b)
    (g : Fin (m+1) → Gh) {f : Form X D}
    (hf : ∀ L v w, (∀ i ≤ (0:ℤ), v i = w i) → f L v = f L w) :
    LowEq (m:ℤ) (S.integrand m (residualCoeffForm S kind m) f b g) := by
  intro v w hvw
  have ha : residualCoeffForm S kind m (S.ext b g) v = residualCoeffForm S kind m (S.ext b g) w := by
    cases kind
    · exact (S.Rpart_past m).past _ (jumps_ext S hb g) _ _ hvw
    · let hL := tame_lift S (jumps_ext S hb g)
      refine (residualCore_based S.C .odd hL m).eq _ _ fun i hi => ?_
      rcases Finset.mem_union.mp hi with hi|hi
      · exact hvw i (ext_jump_le S b g (hL.mem_toFinset.mp hi))
      · exact hvw i (Finset.mem_Icc.mp hi).2
  have hp : f (S.col b g) (v ∘ Reidx.shift m) = f (S.col b g) (w ∘ Reidx.shift m) :=
    hf _ _ _ fun i hi => hvw (i+m) (by omega)
  simp only [Setting.integrand,Setting.transport,z_past S b g hvw,ha,pull,hp]

private theorem simplexRaw_mark_zero {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (B : ℝ) (i : ℤ) (m : ℕ) (F : (ℤ → ℝ) → Gr A) (hF : ∀ w K, i ∈ K → F w K = 0)
    (v : ℤ → ℝ) (I : Finset ℤ) (hi : i ∈ I) : simplexRaw B m F v I = 0 := by
  induction m generalizing F with
  | zero => exact hF v I hi
  | succ m ih =>
    rw [simplexRaw]
    refine ih _ (fun w K hK => ?_)
    simp only [hF _ _ (Finset.mem_insert_of_mem hK),intervalIntegral.integral_zero]

theorem residual_term_recent (kind : ResidualKind) (m : ℕ) {f : Form X D} (hf : RecentOnOpenCuts f)
    (hfPast : ∀ L v w, (∀ i ≤ (0:ℤ), v i = w i) → f L v = f L w) :
    RecentOnOpenCuts (oldPart (S.T m 9 (residualCoeffForm S kind m) f)) := by
  intro b v I hb hv i hi hOld
  by_cases hI : ∀ j ∈ I, j ≤ 0
  · rw [oldPart_eq _ _ _ _ hI]
    change (∫ᵛ g, simplex (v 0+9) m (S.integrand m (residualCoeffForm S kind m) f b g) v I
      ∂[rowMul; S.W.P (m+1)]) = 0
    rw [← (VectorMeasure.integral_zero (μ := S.W.P (m+1)) (B := rowMul) : _ = (0:D))]
    apply VectorMeasure.integral_congr_ae
    refine ae_of_all _ fun g => ?_
    let F := S.integrand m (residualCoeffForm S kind m) f b g
    let F' : (ℤ → ℝ) → Gr D := fun w => ⟨fun J => if i ∈ J then 0 else F w J⟩
    change (-1:ℤ)^(m*I.card) • simplexRaw (v 0+9) m F v I = 0
    have he : simplexRaw (v 0+9) m F v I = simplexRaw (v 0+9) m F' v I := by
      refine simplexRaw_congr_strict (by linarith) hI m _ _ fun w J hw hs _ _ => ?_
      by_cases hJ : i ∈ J
      · change F w J = (if i ∈ J then 0 else F w J)
        rw [ite_eq_left hJ]
        have htail {j : ℤ} (hj : j ≤ m) : tailFix m w j = w j := ite_eq_left hj
        have hfix := S.residual_integrand_low kind m hb g hfPast w (tailFix m w) (fun j hj => (htail hj).symm)
        have hvw : tailFix m w i ≤ tailFix m w 0-1 := by
          rw [htail (by have := hI i hi; omega),htail (by omega),hw.1 i (Or.inl (hI i hi)),hw.1 0 (Or.inl le_rfl)]
          exact hOld
        rw [show F w J = F (tailFix m w) J from congrArg (fun a : Gr D => a J) hfix]
        exact S.residual_integrand_recent kind m hb hf (openCuts_tailFix_chain hv hw hs) hJ hvw
      · exact (ite_eq_right hJ).symm
    rw [he,simplexRaw_mark_zero (v 0+9) i m F' (fun w J hJ => ite_eq_left hJ) v I hi,smul_zero]
  · exact ite_eq_right hI

theorem residual_term_past (kind : ResidualKind) (m : ℕ) {f : Form X D}
    (hf : ∀ L v w, (∀ i ≤ (0:ℤ), v i = w i) → f L v = f L w)
    {b : ℤ → X} (hb : FiniteJumps b) {v w : ℤ → ℝ} (h : ∀ i ≤ (0:ℤ), v i = w i) :
    oldPart (S.T m 9 (residualCoeffForm S kind m) f) b v =
      oldPart (S.T m 9 (residualCoeffForm S kind m) f) b w := by
  ext I
  by_cases hI : ∀ j ∈ I, j ≤ 0
  · rw [oldPart_eq _ _ _ _ hI,oldPart_eq _ _ _ _ hI]
    change (∫ᵛ g, simplex (v 0+9) m (S.integrand m (residualCoeffForm S kind m) f b g) v I
      ∂[rowMul; S.W.P (m+1)]) = ∫ᵛ g, simplex (w 0+9) m (S.integrand m (residualCoeffForm S kind m) f b g) w I
      ∂[rowMul; S.W.P (m+1)]
    apply VectorMeasure.integral_congr_ae
    refine ae_of_all _ fun g => ?_
    let F := S.integrand m (residualCoeffForm S kind m) f b g
    change (-1:ℤ)^(m*I.card) • simplexRaw (v 0+9) m F v I =
      (-1:ℤ)^(m*I.card) • simplexRaw (w 0+9) m F w I
    rw [← h 0 le_rfl]
    congr 1
    have he := simplexRaw_translate (A:=D) (v:=v) (v':=w) (B:=v 0+9) (c:=0)
      (by linarith) (by simp [h 0 le_rfl]) I m F F (fun v' w' hv' hw' _ h' => ?_)
    · simpa only [add_zero] using he
    · have H (i : ℤ) (hi : i ≤ m) : v' i = w' i := by
        by_cases h₀ : i ≤ 0
        · rw [hv'.1 i (Or.inl h₀),hw'.1 i (Or.inl h₀),h i h₀]
        · simpa only [add_zero] using (h' i (by omega) hi).symm
      exact congrArg (fun a : Gr D => a _) (S.residual_integrand_low kind m hb g hf _ _ H)
  · exact (ite_eq_right hI).trans (ite_eq_right hI).symm

end Bost.Index.Setting
