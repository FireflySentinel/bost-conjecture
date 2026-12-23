module

public import Bost.An.Rows.Projection

@[expose] public section

noncomputable section
open Function Filter Topology MeasureTheory
namespace Bost.An.Ops
open Gr
variable {H : Type*} [Group H] {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
  [CompleteSpace A] {F : State H A} {L : ℝ} {p : H → A}

def TopCut (F : State H A) (L : ℝ) := ∀ x c v, L ≤ v 0 → F x c v = 0

omit [CompleteSpace A] in
theorem SmoothState.integrable (hf : SmoothState F) (C : Conn H) (x : History H) (g : H)
    (v : ℤ → ℝ) (I : Finset ℤ) (a b : ℝ) :
    IntervalIntegrable (fun t => F.transport C x g (update v 1 t) I) volume a b := by
  have h : GCD 1 (F.transport C x g) :=
    C.along_cd (x.tame_extend g) (((hf.gcd _ _).pull _).of_le (by simp))
  exact ((h I).differentiable_update le_rfl 1 v).continuous.intervalIntegrable _ _

namespace TopCut
variable (h : TopCut F L)
include h

omit [CompleteSpace A] in
theorem diff (C : Conn H) : TopCut (F.diff C) (L+1) := by
  intro x c v hv
  ext I
  simp only [State.diff,cov,h x c v (by linarith),mul_zero,add_zero,d_apply,Gr.zero_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hc : Continuous fun t => update v i t 0 := by
    by_cases hi : 0 = i <;> simp [hi] <;> fun_prop
  have hz : (fun t => F x c (update v i t) (I.erase i)) =ᶠ[𝓝 (v i)] fun _ => (0:A) := by
    filter_upwards [(isOpen_lt continuous_const hc).eventually_mem
      (show v i ∈ {t | L < update v i t 0} by simp; linarith)] with t ht
    exact congrArg (fun z : Gr A => z (I.erase i)) (h x c _ (le_of_lt ht))
  simp only [pd,hz.deriv_eq,deriv_const,smul_zero]

omit [CompleteSpace A] in
theorem vanish (C : Conn H) (x : History H) (g : H) (v : ℤ → ℝ) (t : ℝ) (ht : L ≤ t) :
    F.transport C x g (update v 1 t) = 0 := by
  simp only [State.transport,Conn.along,State.front,pull]
  rw [h _ _ _ (by simpa using ht),map_zero,smul_zero]

omit [CompleteSpace A] in
theorem segment_zero (C : Conn H) (x : History H) (g : H) (v : ℤ → ℝ) (hv : L ≤ v 0)
    (I : Finset ℤ) : F.segment C L x g v I = 0 := by
  simp only [State.segment,segInt,fiber,mk_apply]
  rw [intervalIntegral.integral_symm]
  have he : ∫ t in L..v 0, F.transport C x g (update v 1 t) (insert 1 I) = 0 := by
    rw [intervalIntegral.integral_of_le hv]
    refine setIntegral_eq_zero_of_forall_eq_zero fun t ht => ?_
    rw [h.vanish C x g v _ ht.1.le,Gr.zero_apply]
  rw [he,neg_zero,smul_zero]

omit [CompleteSpace A] in
theorem advance (C : Conn H) (p : H → A) : TopCut (F.advance C p L) L := by
  intro x c v hv
  ext I
  simp [State.advance,h.segment_zero C x _ v hv]

omit [CompleteSpace A] in
theorem segment_eq (hs : SmoothState F) (C : Conn H) (x : History H) (g : H)
    (v : ℤ → ℝ) (I : Finset ℤ) {B : ℝ} (hB : L ≤ B) :
    F.segment C B x g v I = F.segment C L x g v I := by
  simp only [State.segment,segInt,fiber,mk_apply]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hs.integrable C x g v _ _ L)
    (hs.integrable C x g v _ L B)]
  have he : ∫ t in L..B, F.transport C x g (update v 1 t) (insert 1 I) = 0 := by
    rw [intervalIntegral.integral_of_le hB]
    refine setIntegral_eq_zero_of_forall_eq_zero fun t ht => ?_
    rw [h.vanish C x g v _ ht.1.le,Gr.zero_apply]
  rw [he,add_zero]

theorem integral (hs : SmoothState F) {C : Conn H} (hc : C.FinitePatterns) (hp : Projector p)
    (j : Row H) {B : ℝ} (hB : L ≤ B) :
    HasSum (fun g => p (j.c⁻¹*g) * F.segment C B j.x g j.v j.I)
      ((F.advance C p L).read j) := by
  have hn : 1 ∉ j.I := fun e => (by decide : ¬(1:ℤ) ≤ 0) (j.old _ e)
  simp only [State.read,State.advance,mk_apply,ite_eq_right hn,h.segment_eq hs C _ _ _ _ hB]
  obtain ⟨D,hD⟩ := (hs.fixed_segment hc j.x L j.I).bound j.v
  exact (hp.bounded hD j.c).hasSum

end TopCut
end Bost.An.Ops
