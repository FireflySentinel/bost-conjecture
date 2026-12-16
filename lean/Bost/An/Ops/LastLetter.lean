import Bost.An.Ops.CausalKernel
import Bost.An.Ops.ChartNode

/-! # Inserting the last factor of the idempotent -/
noncomputable section
namespace Bost.An.Ops.Node
open Gr space Kernel
variable {H : Type} [Group H] {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
variable {C : Conn H} {p : H → A} {x : Node H}

def letter (x : Node H) (g : H) := {x with c := x.c*g}

theorem read_corner (u : space C p) (I : Finset ℤ) (hi : ∀ i ∈ I, i ≤ x.l) :
    HasSum (fun g => p g * (x.letter g).read u I) (x.read u I) := by
  rw [read_eq x _ hi]
  refine ((Equiv.mulLeft x.c).hasSum_iff.mpr ((test u).corner (x.row I hi))).congr_fun fun g => ?_
  rw [read_eq (x.letter g) _ hi,← (test u).read ((x.letter g).row I hi)]
  simp only [Function.comp_apply,show Equiv.mulLeft x.c g = x.c * g from rfl,row,Row.atCut,State.read,letter,
    inv_mul_cancel_left]

theorem center_corner (u : relative C p) (I : Finset ℤ) (hi : ∀ i ∈ I, i ≤ x.l) :
    HasSum (fun g => p g * (x.letter g).center u I) (x.center u I) :=
  read_corner (x:=x.move (-x.v x.l)) u.val I hi

theorem factor_corner (u : relative C p) (a : Gr ℝ) (I : Finset ℤ)
    (hi : ∀ i ∈ I, i ≤ x.l) :
    HasSum (fun g => p g * (mapHom (algebraMap ℝ A) a * (x.letter g).center u) I)
      ((mapHom (algebraMap ℝ A) a * x.center u) I) := by
  simp only [Gr.mul_apply,Finset.mul_sum,mapHom_apply,← Algebra.smul_def]
  refine hasSum_sum fun J _ => ?_
  refine (((x.center_corner u (I \ J) (fun i h => hi _ (Finset.mem_sdiff.mp h).1)).const_smul
    (a J)).const_smul _).congr_fun fun g => ?_
  rw [mul_smul_comm,mul_smul_comm]

theorem center_eq (u : relative C p) (m : ℕ) (hl : x.l = m)
    {b : ℤ → H} (hb : Tame b) {v : ℤ → ℝ} (hv : Before v m)
    (ht : ∀ i ≤ (m:ℤ), x.v i = v i) (he : ∀ i ≤ (m:ℤ), x.b i = b i)
    (I : Finset ℤ) (hi : ∀ i ∈ I, i ≤ (m:ℤ)) :
    x.center u I = centered u b hb v m x.c I := by
  have hw : Before (Gr.translate x.v (-x.v m)) m := by
    rw [← hl]
    exact (x.move (-x.v x.l)).cuts.before x.hl
  rw [center,Node.read,centered]
  change (rep u.val).atCut x.b x.tame x.l x.c (Gr.translate x.v (-x.v x.l)) I = _
  rw [hl,State.atCut_apply _ _ _ _ _ hw _ _ hi,State.atCut_apply _ _ _ _ _
    (center_before hv) _ _ hi,(test u.val).read,(test u.val).read]
  obtain ⟨k,hk,hv'⟩ := hw.past
  have hm (i : ℤ) (hi : i ≤ 0) :
      Gr.translate x.v (-x.v m) (i+m) = v (i+m)-v m := by
    rw [Gr.translate,ht _ (by omega),ht _ le_rfl,sub_eq_add_neg]
  refine (test u.val).locality _ _ k ⟨rfl,hk,hv'.le,?_,fun i _ h => hm i h,?_⟩
  · simp only [Row.atCut,Function.comp_apply,Reidx.shift_apply] at hv' ⊢
    rw [hm k hk,hm 0 le_rfl] at hv'
    exact hv'.le
  intro i _ h
  simp only [Row.atCut,History.atCut,he _ (by omega : min i 0 + (m:ℤ) ≤ m)]

end Bost.An.Ops.Node
