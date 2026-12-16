import Bost.An.Ops.WordSample

/-! # Splitting the two pieces of S along an itinerary -/
noncomputable section
open MeasureTheory Filter Topology
open scoped unitInterval ENNReal ContDiff
namespace Bost.An.Rows.Scale
open Ops Ops.Node Ops.Fiber Gr Kernel
variable {H : Type} [Group H] {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  {L : WordLen H} {a M ε : ℝ} {N : ℕ} {m : ℕ} {i : ℤ}
  {d : Scale L a M N ε} {τ : I} {p : H → A} {P : Piece} {x : Chart H} {t : Fin x.m → ℝ}
  {F : Sections H A} {f : d.Tests τ p}

variable {u : Times m} {ht : Interior t} {w : Fin m → H} {y : Node H}

theorem run_endpoint (C : Conn H) (h : Run (x.node t ht) y w u) (g : H) (j : ℤ) :
    C.endpoint (x.path (Fin.snoc w g)) (x.clock t u) 0 j =
      C.endpoint x.b (x.node t ht).v 0 j := by
  let z := x.node t ht
  have he := (Chart.run_same h C g).form 0 le_rfl (by omega)
  have hp : z.Prefix y := (Node.reach h.reach).1
  have hd := agreement C (m:=0) y.cuts y.tame z.tame hp.labels hp.cuts (by
    intro i hi
    exact (x.node_tail t ht i hi.le).trans
      (x.node_tail t ht (i+1) (by change 0 ≤ i+1; omega)).symm)
  have he' := congrArg (fun a : Gr ℝ => a {j}) (he.symm.trans (hd.form 0 le_rfl le_rfl))
  simp only [Conn.form,oneForm_singleton] at he'
  exact he'

def remainder (d : Scale L a M N ε) (τ : I) (p : H → A) (x : Chart H) (t : Fin x.m → ℝ)
    (ht : Interior t) (F : Sections H A) (g : Letters H m) (u : Times m) :=
  d.layer τ p x t F (fun b v => S (d.conn τ) b v m 0) g u - d.drift τ p x t ht F g u

omit [CompleteSpace A] in
theorem run_remainder (h : Run (x.node t ht) y w u) (g : H) :
    d.remainder τ p x t ht F (Fin.snoc w g) u =
      d.layer τ p x t F (d.wrLayer τ m) (Fin.snoc w g) u := by
  let b := x.path (Fin.snoc w g)
  let v := x.clock t u
  let C := d.conn τ
  have he : d.layer τ p x t F (fun b v => dr C b v m) (Fin.snoc w g) u =
      d.drift τ p x t ht F (Fin.snoc w g) u := by
    unfold drift layer
    simp only [entry_dr C _ _ x.old,← Int.cast_smul_eq_zsmul ℝ,Int.cast_pow,Int.cast_neg,
      Int.cast_one,smul_eq_mul,Finset.mul_sum,Finset.sum_mul,Finset.sum_smul,Finset.smul_sum,
      Chart.mark_omit,← run_endpoint (d.conn τ) h g]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [← Finset.sum_add_distrib]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun J hJ => ?_
    simp only [smul_smul,← add_smul]
    congr 1
    rw [show (x.omitMark i).path (Fin.snoc w g) = x.path (Fin.snoc w g) from rfl,
      show (x.omitMark i).clock t u = x.clock t u from rfl]
    simp only [pLayer,rLayer,C]
    ring
  rw [remainder,← he,sub_eq_iff_eq_add]
  unfold layer
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [← add_smul]
  congr 1
  dsimp only
  rw [show S (d.conn τ) (x.path (Fin.snoc w g)) (x.clock t u) m 0 = dr C b v m + wr C b v m 0 from rfl]
  simp only [wrLayer,entry,add_mul,Gr.add_apply,mul_add,b,v,C]
  ring

end Bost.An.Rows.Scale
