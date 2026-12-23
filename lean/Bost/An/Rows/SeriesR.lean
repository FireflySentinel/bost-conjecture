module

public import Bost.An.Rows.TailR
public import Bost.An.Rows.FaceR
public import Bost.An.Rows.Strong
public import Bost.An.Ops.Interior

@[expose] public section

noncomputable section
open scoped ENNReal ContDiff
open MeasureTheory
namespace Bost.An.Rows
open Kernel Ops

variable {H : Type} [Group H] {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
  [CompleteSpace A] {m : ℕ} {L : WordLen H} {a M ε : ℝ} {N : ℕ} {p : H → A}

omit [NormedAlgebra ℝ A] [CompleteSpace A] in
theorem projector_of_moment (ha : 0 < a) (hp : Moment L a M (fun g => ‖p g‖ₑ))
    (hi : ∀ i, HasSum (fun g => p g * p (g⁻¹*i)) (p i)) : Projector p := by
  refine ⟨?_,hi⟩
  have hs := ENNReal.summable_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hp)
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ hs
  intro g
  rw [ENNReal.toReal_mul,toReal_enorm,ENNReal.toReal_ofReal (L.weight_pos a g).le]
  refine le_mul_of_one_le_right (norm_nonneg _) ?_
  exact one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by positivity))
    (one_le_pow₀ (le_add_of_nonneg_right (Nat.cast_nonneg _)))

theorem smooth_atom (C : Conn H) (x : History H) (k : H) (q : Fin m → H)
    (I J : Finset ℤ) : KernelSmooth (atomR C x k q I J) := by
  intro E _ _ _ V hV
  exact pureR_plot C m I J (extendB_tame x k q)
    (fun z : E × (Fin m → ℝ) => extendT (V z.1) z.2) (extendT_cd hV)

namespace Scale
variable (d : Scale L a M N ε) (τ : unitInterval) (p : H → A) (F : Sections H A)

def integralR (x : History H) (k : H) (I : Finset ℤ) (J : ↥(choices m))
    (v : ℤ → ℝ) (q : Fin m → H) : A :=
  ∫ u in simplex m, atomR (d.conn τ) x k q I J.val v u • d.tailValue p F J q u

private theorem atomR_continuous (C : Conn H) (x : History H) (k : H) (q : Fin m → H)
    (I J : Finset ℤ) (v : ℤ → ℝ) : Continuous (atomR C x k q I J v) := by
  have hclock (i : ℤ) : ContDiff ℝ ∞ (fun u : Fin m → ℝ => extendT v u i) := by
    unfold extendT time
    split_ifs
    all_goals fun_prop
  have hplot : SmoothFamily.Plot (pureR C m I J (extendB x k q)) :=
    pureR_plot C m I J (extendB_tame x k q)
  have hc : ContDiff ℝ ∞ (fun u : Fin m → ℝ => pureR C m I J (extendB x k q) (extendT v u)) :=
    hplot (extendT v) hclock
  exact hc.continuous

omit [CompleteSpace A] in
theorem integrableR (x : History H) (k : H) (I : Finset ℤ) (J : ↥(choices m))
    (v : ℤ → ℝ) (q : Fin m → H) :
    IntegrableOn (fun u => atomR (d.conn τ) x k q I J.val v u • d.tailValue p F J q u)
      (simplex m) := by
  have hc : ContinuousOn (atomR (d.conn τ) x k q I J.val v) (simplex m) :=
    (atomR_continuous (d.conn τ) x k q I J.val v).continuousOn
  have ht : ContinuousOn (d.tailValue p F J q) (simplex m) := d.tailValue_cont p F J q
  have h : ContinuousOn (fun u => atomR (d.conn τ) x k q I J.val v u • d.tailValue p F J q u)
      (simplex m) := hc.smul ht
  exact h.integrableOn_compact (compact_simplex m)

def blockR (m : ℕ) (x : History H) (k : H) (v : ℤ → ℝ) (I : Finset ℤ) :=
  ∑ J : ↥(choices m), ∑' q, d.integralR τ p F x k I J v q

def stateR (m : ℕ) : State H A :=
  fun x c v => ⟨fun I => if ∀ i ∈ I, i ≤ 0 then ∑' k, p (c⁻¹*k) * d.blockR τ p F m x k v I else 0⟩

variable {p} (hp : Moment L a M (fun g => ‖p g‖ₑ))
include hp

theorem integralR_family {ι : Type} (x : ι → History H) (k : ι → H) (s : Finset ℤ)
    (h : ∀ a i, (x a).b i ≠ (x a).b (i+1) → i ∈ s) (I : Finset ℤ) (J : ↥(choices m)) :
    SmoothFamily (fun i v => ∑' q, d.integralR τ p F (x i) (k i) I J v q) ∧
    ∀ i v, Summable (d.integralR τ p F (x i) (k i) I J v) := by
  have : Countable H := countable_of_wordLen L
  let b := fun z : ι × (Fin m → H) => extendB (x z.1) (k z.1) z.2
  have hb (z : ι × (Fin m → H)) (j : ℤ) (hj : b z j ≠ b z (j+1)) :
      j ∈ insert 0 s ∪ Finset.Icc 0 (m:ℤ) := by
    rcases Finset.mem_union.mp (extendB_jump hj) with hm|hm
    · apply Finset.mem_union_left
      rcases Finset.mem_insert.mp hm with rfl|hm
      · exact Finset.mem_insert_self _ _
      exact Finset.mem_insert_of_mem (h z.1 j ((x z.1).tame.mem_toFinset.mp hm))
    exact Finset.mem_union_right _ hm
  have hf := (pureR_pattern (d.strong τ) (fun _ => extendB_tame _ _ _) hb m I J.val).post
    (fun f v (u : Fin m → ℝ) => f (extendT v u))
  obtain ⟨w,hw,hb'⟩ := d.tailValue_bound p F hp J
  exact smooth_average (μ:=volume) hf (fun z => smooth_atom _ _ _ _ _ _)
    (compact_simplex m) (d.tailValue_cont p F J) hw hb'

theorem integralR_sum (x : History H) (k : H) (I : Finset ℤ) (J : ↥(choices m)) (v : ℤ → ℝ) :
    Summable (d.integralR τ p F x k I J v) :=
  (d.integralR_family τ F hp (fun _ : Unit => x) (fun _ => k) x.tame.toFinset
    (fun _ _ h => x.tame.mem_toFinset.mpr h) I J).2 () v

theorem blockR_family {ι : Type} (x : ι → History H) (k : ι → H) (s : Finset ℤ)
    (h : ∀ a i, (x a).b i ≠ (x a).b (i+1) → i ∈ s) (m : ℕ) (I : Finset ℤ) :
    SmoothFamily (fun i v => d.blockR τ p F m (x i) (k i) v I) :=
  SmoothFamily.sum _ (fun J _ => (d.integralR_family τ F hp x k s h I J).1)

theorem blockR_bound (x : History H) (m : ℕ) (v : ℤ → ℝ) (I : Finset ℤ) :
    ∃ D, ∀ k, ‖d.blockR τ p F m x k v I‖ ≤ D :=
  (d.blockR_family τ F hp (fun _ : H => x) id x.tame.toFinset
    (fun _ _ h => x.tame.mem_toFinset.mpr h) m I).bound v

theorem stateR_smooth (hi : Projector p) (m : ℕ) : SmoothState (d.stateR τ p F m) := by
  constructor
  intro ι x c s h I
  by_cases ho : ∀ i ∈ I, i ≤ 0
  swap; · simpa only [stateR,Gr.mk_apply,ite_eq_right ho] using (SmoothFamily.zero (ι:=ι) (A:=A))
  simp only [stateR,Gr.mk_apply,ite_eq_left ho]
  exact (hi.weight c).smooth (d.blockR_family τ F hp (fun z : ι × H => x z.1) Prod.snd s
    (fun z => h z.1) m I)

theorem stateR_corner (hi : Projector p) (m : ℕ) : Corner p (d.stateR τ p F m) := by
  intro x c v I
  by_cases ho : ∀ i ∈ I, i ≤ 0
  swap; · simp [stateR,ho,hasSum_zero]
  simp only [stateR,Gr.mk_apply,ite_eq_left ho]
  obtain ⟨D,hD⟩ := d.blockR_bound τ F hp x m v I
  exact hi.project hD c

end Scale
end Bost.An.Rows
