import Bost.An.Rows.Deform

/-! # Continuity up to the closed faces of each simplex -/
noncomputable section
namespace Bost.An.Rows
open Kernel
variable {H : Type} [Group H] {m : ℕ} {T : Type*} [TopologicalSpace T]

structure Patch (V : T → ℤ → ℝ) : Prop where
  cont : ∀ i, Continuous fun z => V z i
  fixed : ∃ (s : Finset ℤ) (w : ℤ → ℝ), ∀ z, ∀ i ∉ s, V z i = w i

namespace Patch
variable {V : T → ℤ → ℝ} (hV : Patch V)
include hV

theorem comp {f : (ℤ → ℝ) → ℝ}
    (h : ∀ (s : Finset ℤ) w, Continuous fun y : s → ℝ => f (Function.updateFinset w s y)) :
    Continuous fun z => f (V z) := by
  obtain ⟨s,w,hs⟩ := hV.fixed
  convert (h s w).comp (continuous_pi (fun i : s => hV.cont i)) using 1
  funext z
  simp only [Function.comp_apply]
  congr 1
  funext i
  by_cases hi : i ∈ s <;> simp [Function.updateFinset,hi,hs]

theorem family {f : ℝ → (ℤ → ℝ) → ℝ} (hf : Family f) {τ : T → ℝ}
    (hc : Continuous τ) : Continuous fun z => f (τ z) (V z) := by
  obtain ⟨s,w,hs⟩ := hV.fixed
  convert (hf.joint s w).comp (hc.prodMk (continuous_pi (fun i : s => hV.cont i))) using 1
  funext z
  simp only [Function.comp_apply]
  congr 1
  funext i
  by_cases hi : i ∈ s <;> simp [Function.updateFinset,hi,hs]

theorem weight (L : WordLen H) (n ρ ζ : ℝ) (b : ℤ → H) (J : Finset ℤ) :
    Continuous fun z => Z L n ρ ζ (V z) b J := by
  refine continuous_const.mul (continuous_finsetProd _ fun i _ => continuous_const.mul
    (Continuous.rpow_const ?_ (fun _ => Or.inr (by norm_num))))
  have hv := hV.cont
  unfold nbr vth
  fun_prop

end Patch

theorem continuous_time {t : T → Fin m → ℝ} (ht : Continuous t) (i : ℤ) :
    Continuous fun z => time (t z) i := by
  unfold time
  split_ifs <;> fun_prop

namespace Chart

variable (x : Chart H) {t : T → Fin x.m → ℝ} {u : T → Fin m → ℝ}

omit [Group H] in
theorem patch_v (ht : Continuous t) : Patch (fun z => x.v (t z)) := by
  constructor
  · intro i
    unfold v
    split_ifs
    · exact continuous_const
    · exact continuous_const
    · exact (continuous_time ht _).sub (continuous_time ht _)
  · refine ⟨Finset.Icc (-(x.m:ℤ)) 0,x.v 0,fun z i hi => ?_⟩
    simp only [Finset.mem_Icc] at hi
    by_cases h : 0 ≤ i
    · rw [x.v_tail _ h,x.v_tail _ h]
    · rw [x.v_past _ (by omega) (by omega),x.v_past _ (by omega) (by omega)]

omit [Group H] in
theorem patch_clock (ht : Continuous t) (hu : Continuous u) :
    Patch (fun z => x.clock (t z) (u z)) := by
  constructor
  · intro i
    by_cases hi : i ≤ 0
    · simp only [clock,ite_eq_left hi]; exact (x.patch_v ht).cont _
    · simp only [clock,ite_eq_right hi]; exact continuous_time hu _
  · obtain ⟨s,w,hs⟩ := (x.patch_v ht).fixed
    refine ⟨s ∪ future m,fun i => if i ≤ 0 then w i else 9,fun z i hi => ?_⟩
    simp only [Finset.mem_union,future,Finset.mem_Ioc] at hi
    by_cases h : i ≤ 0
    · simp only [clock,ite_eq_left h]; exact hs z i (by tauto)
    · simp only [clock,time,ite_eq_right h,dite_eq_right (show ¬ (i-1).toNat < m by omega)]

end Chart

open scoped unitInterval
namespace Scale

variable {L : WordLen H} {a M ε : ℝ} {N : ℕ} (d : Scale L a M N ε)

theorem kernel_cont (p : Piece) (x : Chart H) (g : Fin (m+1) → H) (J : Finset ℤ)
    {τ : T → I} {t : T → Fin x.m → ℝ} {u : T → Fin m → ℝ} (hτ : Continuous τ)
    (ht : Continuous t) (hu : Continuous u) :
    Continuous fun z => d.kernel (τ z) p x (t z) g J (u z) := by
  have hv := x.patch_clock ht hu
  have ht' : Continuous fun z => (τ z : ℝ) := continuous_subtype_val.comp hτ
  have h₁ := hv.family ((p.family d.A.toConn (x.tame_path g) m).matrix m x.mark J) ht'
  have h₂ := hv.comp (f:=d.A.toConn.logZ (x.path g) 0 m)
    fun s w => (d.A.toConn.cd_logZ (x.tame_path g) 0 m s w).continuous
  unfold kernel Chart.entry coeff conn weighted
  simp only [Conn.scale_logZ]
  refine (Real.continuous_exp.comp (ht'.mul h₂)).mul ((h₁.mul (hv.weight L d.n d.ρ d.ζ (x.path g) J)).div
    (hv.weight L d.n d.ρ d.ζ (x.path g) x.mark) ?_)
  exact fun z => (Z_pos L _ (zero_lt_one.trans_le d.hn) d.hr d.hz).ne'

end Scale
end Bost.An.Rows
