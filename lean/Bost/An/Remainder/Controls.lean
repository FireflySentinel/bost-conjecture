module

public import Bost.An.Remainder.Envelope
public import Bost.An.Remainder.Series
public import Bost.An.Remainder.Tree
public import Bost.An.Remainder.Rate
public import Bost.An.Rows.Term

@[expose] public section

noncomputable section
open MeasureTheory
open scoped unitInterval ENNReal
namespace Bost.An.Rows.Scale
open Ops Kernel
variable {H : Type} [Group H] {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  {L : WordLen H} {a M ε : ℝ} {N : ℕ} {m : ℕ}
  {d : Scale L a M N ε} {τ : I} {p : H → A}
  {P : TailTerm} {x : Chart H} {t : Fin x.m → ℝ} {u : Fin m → ℝ}

open Ops.Fiber
variable {F : Sections H A} {f : d.Tests τ p} {B : ℝ}

theorem flat_bound (P : TailTerm) (ht : Interior t) (hf : (d.data τ p).BoundedBy f B)
    (g : Letters H m) (u : Times m) :
    ‖d.tailFlat τ p P x t f g u‖ₑ ≤ d.majorant (fun i => ‖p i‖ₑ)
      (ENNReal.ofReal (d.tailCost^(m+1)) * ENNReal.ofReal B) g u := by
  by_cases hu : Interior u
  swap
  · rw [tailFlat,Set.indicator_of_notMem (show u ∉ {u | Interior u} from hu),enorm_zero]
    exact zero_le
  rw [tailFlat,Set.indicator_of_mem (show u ∈ {u | Interior u} from hu),← tailTerm_eq P ht hu,
    majorant,Set.indicator_of_mem hu.1]
  refine (enorm_sum_le _ _).trans (Finset.sum_le_sum fun J _ => ?_)
  have hh : Interior (m:=(target g J).m) u := hu
  rw [value_eq f hh]
  have hv : ‖space.weightedRow L d.n d.ρ d.ζ f ((target g J).toRow u hh)‖ₑ ≤
      ENNReal.ofReal B := by
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hf ⟨_,_,hh⟩)
  refine (enorm_smul_prod p g _ _).trans ((mul_le_mul'
    (d.tailKernel_le τ P ht.1 hu.1 _ g J.property) hv).trans_eq ?_)
  ac_rfl

theorem tail_read_le (P : TailTerm) (hp : Moment L a M (fun i => ‖p i‖ₑ))
    (hf : (d.data τ p).BoundedBy f B) (hB : 0 ≤ B) (m : ℕ) :
    (d.data τ p).BoundedBy (PowerSeries.coeff m (P.series (d.conn τ) p) f)
      (d.tailCost^(m+1) * d.rate m * B) := by
  rintro ⟨x,t,ht⟩
  have h := read_bound_of_major P ht f (d.majorant_measurable _ _) (flat_bound P ht hf (m:=m))
  have hh := h.trans (d.majorant_sum hp
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) m)
  have hc := pow_nonneg (zero_le_one.trans d.tailCost_one) (m+1)
  rw [← toReal_enorm]
  refine (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)) hh).trans_eq ?_
  rw [ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal hB,
    ENNReal.toReal_ofReal hc,ENNReal.toReal_ofReal (d.rate_nonneg m)]
  ring

def tailRate (d : Scale L a M N ε) (m : ℕ) := d.tailCost^(m+1) * d.rate m

theorem controls (P : TailTerm) (hp : Moment L a M (fun i => ‖p i‖ₑ)) :
    (d.data τ p).Controls (P.series (d.conn τ) p) d.tailRate :=
  ⟨fun m => mul_nonneg (pow_nonneg (zero_le_one.trans d.tailCost_one) _) (d.rate_nonneg m),
   d.rate_weighted d.tailCost_one,fun m _ _ hB hf => tail_read_le P hp hf hB m⟩

theorem regular {S : ℕ → Sections H A →L[ℝ] Sections H A}
    (hp : Moment L a M (fun i => ‖p i‖ₑ))
    (hs : (d.data τ p).Acts (space.ops (d.conn τ) p).ss S)
    (hS : Summable fun n => ‖S n‖) (hf : (d.data τ p).Matches F f) :
    (d.data τ p).Regular (space.ops (d.conn τ) p) F :=
  Sampling.regular _ (controls (d:=d) (τ:=τ) .r hp) (controls .kr hp)
    (controls .cross hp) hs hS (fun i x => ev_norm i.x i.t x) hf

end Bost.An.Rows.Scale
