import Bost.An.Ops.Apply

/-! # From the chart formula to exterior multiplication under the integral -/
noncomputable section
open MeasureTheory Filter
open scoped unitInterval
namespace Bost.An.Rows.Scale
open Ops Kernel
variable {H : Type} [Group H] {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  {L : WordLen H} {a M ε : ℝ} {N : ℕ} {m : ℕ}
  {d : Scale L a M N ε} {τ : I} {p : H → A}

variable (d τ p)
def term (P : Piece) (x : Chart H) (t : Fin x.m → ℝ) (g : Fin (m+1) → H)
    (u : Fin m → ℝ) (f : d.Tests τ p) :=
  let v := x.clock t u
  let b := x.path g
  let a := P.form (d.conn τ) b v m
  ((d.conn τ).z b 0 m v / Z L d.n d.ρ d.ζ v b x.mark) • ((-1 : ℝ)^(m*x.mark.card) •
    ((Gr.mapHom (algebraMap ℝ A) a * space.centered f b (x.tame_path g) v m
      (endPt g)) (x.mark ∪ future m)))

def action (P : Piece) (m : ℕ) (x : Chart H) (t : Fin x.m → ℝ) (f : d.Tests τ p) :=
  ∑' g : Fin (m+1) → H, ∫ u in simplex m, product p g * d.term τ p P x t g u f

variable {d τ p} {P : Piece} {x : Chart H} {t : Fin x.m → ℝ} {u : Fin m → ℝ}

theorem value_eq (f : d.Tests τ p) (ht : Interior t) :
    d.value τ p f x t = space.weightedRow L d.n d.ρ d.ζ f (x.toRow t ht) := by
  rw [value,dite_eq_left ht]

theorem term_eq (hP : P.Long) (ht : Interior t) (hu : Interior u)
    (g : Fin (m+1) → H) (f : d.Tests τ p) :
    (∑ J : ↥(choices m), d.kernel τ P x t g J.val u •
      (product p g * d.value τ p f (target g J) u)) =
      product p g * d.term τ p P x t g u f := by
  by_cases h : 1 ≤ time u m
  · have he := x.entry_apply t u g L d.n d.ρ d.ζ ht hu h f P
      (zero_lt_one.trans_le d.hn) d.hr d.hz
    unfold term
    rw [← he,Finset.mul_sum,← Finset.sum_coe_sort (choices m)]
    refine Finset.sum_congr rfl fun J _ => ?_
    have hh : Interior (m := (target g J).m) u := hu
    rw [mul_smul_comm,Chart.sample,dite_eq_left J.property,value_eq f hh]
    rfl
  have hn : len (x.clock t u) 0 m < 2 := by
    rw [len,zero_add,Chart.clock_zero,Chart.clock_nonneg _ _ _ (by omega : 0 ≤ (m:ℤ))]
    linarith
  have hz := Piece.off hP (d.conn τ) (x.path g) (x.track ht.1 hu.1 g).mono (Or.inl hn)
  simp [term,kernel,Chart.entry,Rows.coeff,weighted,entry,hz]

theorem act_eq_action (hP : P.Long) (ht : Interior t)
    {F : Sections H A} {f : d.Tests τ p} (hf : (d.data τ p).Matches F f)
    (hi : ∀ (g : Fin (m+1) → H) (J : ↥(choices m)), IntegrableOn (fun u =>
      d.kernel τ P x t g J.val u • (product p g * ev (target g J) u F)) (simplex m)) :
    d.act τ p P m x t F = d.action τ p P m x t f := by
  apply tsum_congr
  intro g
  rw [← integral_finsetSum _ (fun J _ => hi g J)]
  apply integral_congr_ae
  filter_upwards [ae_interior m] with u hu
  rw [← term_eq hP ht hu]
  refine Finset.sum_congr rfl fun J _ => ?_
  have hh : Interior (m := (target g J).m) u := hu
  rw [value_eq f hh]
  rw [show ev (target g J) u F =
    space.weightedRow L d.n d.ρ d.ζ f ((target g J).toRow u hh) from hf ⟨_,_,hh⟩]

end Bost.An.Rows.Scale
