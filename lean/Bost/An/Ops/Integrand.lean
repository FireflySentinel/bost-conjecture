import Bost.An.Ops.IntHorizontal

/-! # Integrands for relative operators -/
noncomputable section
namespace Bost.An.Ops.Node
open Gr Kernel space
variable {H : Type} [Group H] {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
variable {C : Conn H} {p : H → A} {x : Node H} {S : Finset ℤ} {n : ℕ}

omit [CompleteSpace A] in
theorem interior_map (S : Finset ℤ) (a : Gr ℝ) :
    interior S (mapHom (algebraMap ℝ A) a) = mapHom (algebraMap ℝ A) (interior S a) := by
  rw [interior_apply,interior_apply,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ext I
  simp only [ins_apply,mapHom_apply]
  split <;> simp

omit [CompleteSpace A] in
theorem interior_smul (S : Finset ℤ) (c : ℝ) (f : Gr A) :
    interior S (c • f) = c • interior S f := by
  rw [interior_apply,interior_apply,Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ext I
  simp only [ins_apply,Gr.smul_apply]
  split
  · rw [smul_zero]
  rw [smul_comm]

def integrand (C : Conn H) (l : ℤ) (n : ℕ) (u : relative C p) (a : Gr ℝ) (y : Node H) :=
  C.z y.b l (l+n) y.v • (mapHom (algebraMap ℝ A) a * y.center u)

theorem integrand_horizontal (u : relative C p) (l : ℤ) (n : ℕ) (a : Gr ℝ)
    (hs : x.Covers S) (ha : interior S a = 0)
    (I : Finset ℤ) (hi : ∀ i ∈ I, i ≤ x.l) : interior S (integrand C l n u a x) I = 0 := by
  rw [integrand,interior_smul,interior_mul,interior_map,ha,map_zero,zero_mul,zero_add,
    Gr.smul_apply,Gr.mul_apply]
  suffices (∑ J ∈ I.powerset, (-1:ℤ)^Gr.inv J (I \ J) •
      (bar (mapHom (algebraMap ℝ A) a) J * interior S (x.center u) (I \ J))) = 0 by rw [this,smul_zero]
  refine Finset.sum_eq_zero fun J _ => ?_
  rw [center_horizontal u hs _ (fun i h => hi _ (Finset.mem_sdiff.mp h).1),mul_zero,smul_zero]

theorem center_cut {T : AddMonoid.End (space C p)} (u : relative C p)
    (I : Finset ℤ) (hi : ∀ i ∈ I, i ≤ x.l) (hl : x.l ∉ I) :
    x.center ((space.ops C p).cut T u) I = (x.move (-x.v x.l)).read (T u.val) I := by
  rw [center,read_eq (x.move (-x.v x.l)) _ hi,read_eq (x.move (-x.v x.l)) _ hi]
  apply cut_apply
  · simp [row,Row.atCut,move,Gr.translate]
  simp [row,Row.atCut,move,sub_eq_zero,hl]

end Bost.An.Ops.Node
