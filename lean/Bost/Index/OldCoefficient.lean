module

public import Bost.Index.Operators
public import Bost.Index.CovPast

@[expose] public section

noncomputable section
open Set Function Filter MeasureTheory
open scoped Classical

namespace Bost.Index.Setting

open Bost.An Bost.An.Gr Bost.An.Ops Bost.Index.Concat Bost.LocallyCompact Bost.LocallyCompact.VectorKernelSampling

variable {G X Gh D : Type*} [Group G] [MulAction G X] [Monoid Gh] [MeasurableSpace Gh]
  [NormedRing D] [NormedAlgebra ℝ D] [CompleteSpace D] (S : Setting G X Gh D)

def OldEq (f g : Form X D) : Prop := ∀ b v I, (∀ i ∈ I, i ≤ (0:ℤ)) → f b v I = g b v I

def oldPart (f : Form X D) : Form X D := fun b v => ⟨fun I => if ∀ i ∈ I, i ≤ (0:ℤ) then f b v I else 0⟩

omit [NormedAlgebra ℝ D] [CompleteSpace D] in
theorem oldPart_eq (f : Form X D) : OldEq (oldPart f) f := fun _ _ _ hI => ite_eq_left hI

theorem OldEq.T {f g : Form X D} (h : OldEq f g) (m : ℕ) (B : ℝ) (a : Form X ℝ) :
    OldEq (S.T m B a f) (S.T m B a g) := by
  intro b v I hI
  change (∫ᵛ g, simplex (v 0+B) m (S.integrand m a f b g) v I ∂[rowMul; S.W.P (m+1)]) =
    ∫ᵛ g', simplex (v 0+B) m (S.integrand m a g b g') v I ∂[rowMul; S.W.P (m+1)]
  apply MeasureTheory.VectorMeasure.integral_congr_ae
  refine ae_of_all _ fun z => ?_
  simp only [simplex,Gr.mk_apply]
  congr 1
  refine simplexRaw_congr_low hI m _ _ fun w J hJ => ?_
  simp only [Setting.integrand,Gr.mul_apply,pull,push_shift_apply]
  refine Finset.sum_congr rfl fun H _ => ?_
  rw [h _ _ _ (fun i hi => ?_)]
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
  have he := hJ j (Finset.mem_sdiff.mp hj).1
  omega

theorem OldEq.P {f g : Form X D} (h : OldEq f g) : OldEq (S.P f) (S.P g) := h.T S 0 0 1

theorem OldEq.covPast {f g : Form X D} (h : OldEq f g) : OldEq (S.covPast f) (S.covPast g) := by
  intro b v I hI
  simp only [Setting.covPast,cov,Gr.add_apply]
  congr 1
  · simp only [d_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    have he : (fun w => f b w (I.erase i)) = fun w => g b w (I.erase i) :=
      funext fun w => h b w _ (fun j hj => hI _ (Finset.mem_of_mem_erase hj))
    rw [he]
  · simp only [Gr.mul_apply]
    exact Finset.sum_congr rfl fun J _ => by rw [h _ _ _ (fun j hj => hI _ (Finset.mem_sdiff.mp hj).1)]

theorem OldEq.derivative {f g : Form X D} (h : OldEq f g) : OldEq (S.D f) (S.D g) := (h.covPast S).P S

theorem OldEq.series {f g : Form X D} (h : OldEq f g) (B : ℝ) (a : ℕ → Form X ℝ) : OldEq (S.series B a f) (S.series B a g) :=
  fun b v I hI => tsum_congr fun m => h.T S m B (a m) b v I hI

theorem OldEq.Q {f g : Form X D} (h : OldEq f g) : OldEq (S.Q f) (S.Q g) := by
  intro b v I hI
  exact congrArg₂ (· + ·) (h.derivative S b v I hI) (h.series S 9 _ b v I hI)

theorem OldEq.R {f g : Form X D} (h : OldEq f g) : OldEq (S.R f) (S.R g) := by
  intro b v I hI
  exact congrArg Neg.neg (h.series S 9 _ b v I hI)

end Bost.Index.Setting
