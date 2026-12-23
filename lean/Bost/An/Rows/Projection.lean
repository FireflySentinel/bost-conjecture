module

public import Bost.An.Rows.SmoothState

@[expose] public section

noncomputable section
open scoped ContDiff ENNReal
open Function Filter Topology
namespace Bost.An.Ops
open Gr Rows
universe uState
variable {H : Type uState} [Group H] {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  {F : State H A} {C : Conn H} {p : H → A} {ι : Type uState}

structure Projector (p : H → A) : Prop where
  norm : Summable fun g => ‖p g‖
  idem : ∀ i, HasSum (fun g => p g * p (g⁻¹*i)) (p i)

namespace Projector
variable (hp : Projector p)
include hp

omit [NormedAlgebra ℝ A] [CompleteSpace A] in
theorem translate (c : H) : Summable fun g => ‖p (c⁻¹*g)‖ :=
  (Equiv.mulLeft c⁻¹).summable_iff.mpr hp.norm

omit [NormedAlgebra ℝ A] [CompleteSpace A] in
theorem weight (c : ι → H) : Weight (fun i g => p ((c i)⁻¹*g)) (∑' g, ‖p g‖) where
  nn := tsum_nonneg fun _ => norm_nonneg _
  sum i := hp.translate (c i)
  bound i := ((Equiv.mulLeft (c i)⁻¹).tsum_eq (fun g => ‖p g‖)).le

omit [NormedAlgebra ℝ A] [CompleteSpace A] in
theorem multiply (c k : H) : HasSum (fun g => p (c⁻¹*g) * p (g⁻¹*k)) (p (c⁻¹*k)) := by
  refine ((Equiv.mulLeft c⁻¹).hasSum_iff.mpr (hp.idem (c⁻¹*k))).congr_fun fun g => ?_
  simp [mul_assoc]

omit [NormedAlgebra ℝ A] in
theorem bounded {f : H → A} {D : ℝ} (hf : ∀ g, ‖f g‖ ≤ D) (c : H) :
    Summable fun g => p (c⁻¹*g) * f g :=
  Summable.of_norm_bounded ((hp.translate c).mul_right D) fun g =>
    (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (hf g) (norm_nonneg _))

omit [NormedAlgebra ℝ A] in
theorem project {f : H → A} {D : ℝ} (hf : ∀ g, ‖f g‖ ≤ D) (c : H) :
    HasSum (fun g => p (c⁻¹*g) * ∑' k, p (g⁻¹*k) * f k) (∑' k, p (c⁻¹*k) * f k) := by
  let F := fun z : H × H => p (c⁻¹*z.1) * p (z.1⁻¹*z.2) * f z.2
  have hs : Summable F := Summable.of_norm_bounded
    ((Ell1.summable_shear (hp.translate c) hp.norm (fun _ => norm_nonneg _)
      (fun _ => norm_nonneg _)).mul_right D) fun z =>
    (norm_mul_le _ _).trans (mul_le_mul (norm_mul_le _ _) (hf _) (norm_nonneg _) (by positivity))
  have he (g : H) : p (c⁻¹*g) * ∑' k, p (g⁻¹*k) * f k = ∑' k, F (g,k) := by
    simp only [F,mul_assoc]
    exact (((hp.bounded hf g).hasSum).mul_left (p (c⁻¹*g))).tsum_eq.symm
  simp_rw [he]
  have hm (k : H) : ∑' g, F (g,k) = p (c⁻¹*k) * f k :=
    ((hp.multiply c k).mul_right (f k)).tsum_eq
  simp_rw [← hm]
  rw [Summable.tsum_comm (f:=fun g k => F (g,k)) hs]
  exact hs.prod.hasSum

end Projector

namespace SmoothState
variable (h : SmoothState F) (hC : C.FinitePatterns) (hp : Projector p)
include h hC

theorem fixed_segment (x : History H) (B : ℝ) (I : Finset ℤ) :
    SmoothFamily fun g v => F.segment C B x g v I :=
  h.segment hC (x:=fun _ => x) (s:=x.tame.toFinset)
    (fun _ _ e => x.tame.mem_toFinset.mpr e) id B I

include hp

theorem advance (L : ℝ) : SmoothState (F.advance C p L) := by
  constructor
  intro ι x c s hx I
  by_cases e : 1 ∈ I
  · simp only [State.advance,mk_apply,ite_eq_left e]
    exact SmoothFamily.zero
  simp only [State.advance,mk_apply,ite_eq_right e]
  exact (hp.weight c).smooth (h.segment hC (x:=fun i : ι × H => x i.1) (s:=s)
    (fun i => hx i.1) Prod.snd L I)

theorem normal (x : History H) (c : H) (B : ℝ) (v : ℤ → ℝ) (i : ℤ) (I : Finset ℤ) :
    Normal (fun g => p (c⁻¹*g)) (F.segment C B x) v i I := by
  obtain ⟨K,hK⟩ := ((h.fixed_segment hC x B I).pd i).local_bound v i
  refine ⟨_,(hp.translate c).mul_right K,?_⟩
  filter_upwards [hK] with t ht g
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (ht g) (norm_nonneg _))

end SmoothState
end Bost.An.Ops
