module

public import Bost.An.Ops.Remainder

@[expose] public section

noncomputable section
open MeasureTheory Filter Topology
open scoped unitInterval ENNReal ContDiff
namespace Bost.An.Rows.Scale
open Ops Ops.Node Ops.Fiber Gr Kernel
variable {H : Type} [Group H] {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  {L : WordLen H} {a M ε : ℝ} {N : ℕ} {m : ℕ} {i : ℤ}
  {d : Scale L a M N ε} {τ : I} {p : H → A} {P : Piece} {x : Chart H} {t : Fin x.m → ℝ}
  {F : Sections H A} {f : d.Tests τ p}

theorem total_remainder (ht : Interior t) (hf : (d.data τ p).Matches F f) {b : A}
    (ha : Total (m:=m) (d.remainder τ p x t ht F) b) :
    b = (x.node t ht).center (wrOp (d.conn τ) p m f) x.mark := by
  have : Countable H := countable_of_wordLen L
  have hw := relativeWord_iff.mp (relativeWR (d.conn τ) p m) (x.node t ht)
    (x.node_tail t ht) f x.mark (fun i hi => (x.old i hi).le)
  have hi : (tree p).Iter m (x.node t ht) (d.residue τ p x f m)
      ((x.node t ht).center (wrOp (d.conn τ) p m f) x.mark) := by
    unfold residue
    simpa only [Chart.node,extra,zero_add,future] using hw
  have h : Packed p (d.residue τ p x f m) m (x.node t ht) 1
      (fun g => {u | Interior u}.indicator (d.remainder τ p x t ht F g)) := by
    refine packed_of_run ?_ fun y a u hu => residue_sum hf hu
    intro g u hu
    have hn : ¬ Interior u := fun e => hu (by simpa [Chart.node,Fiber.strict] using e.2)
    simp [hn]
  have he := packed_eq h hi ha.absolute
  rw [one_mul] at he
  rw [← he,← ha.value]
  apply tsum_congr
  intro g
  rw [← integral_indicator (measurable_simplex m)]
  apply integral_congr_ae
  have he := ae_interior m
  rw [ae_restrict_iff' (measurable_simplex m)] at he
  filter_upwards [he] with u hu
  by_cases h : u ∈ simplex m
  · rw [Set.indicator_of_mem h,Set.indicator_of_mem (show u ∈ {u | Interior u} from hu h)]
  rw [Set.indicator_of_notMem h,Set.indicator_of_notMem
    (show u ∉ {u | Interior u} from fun e => h e.1)]

theorem act_S (ht : Interior t) (hp : Moment L a M (fun i => ‖p i‖ₑ))
    (hf : (d.data τ p).Matches F f) (m : ℕ) :
    d.act τ p .s m x t F =
      space.weightedRow L d.n d.ρ d.ζ (PowerSeries.coeff m (space.ops (d.conn τ) p).ss f)
        (x.toRow t ht) := by
  have h := total_remainder ht hf ((total_piece (d:=d) (τ:=τ) (.inr rfl) ht hp F m).sub
    (total_drift ht hp hf m))
  rw [sub_eq_iff_eq_add,Chart.node_value,Chart.node_value] at h
  rw [coeff_s,space.weightedRow]
  let c := space.ops (d.conn τ) p
  change _ = (d.scaleMark x t)⁻¹ • (((c.D * c.r m) f).val.val (x.toRow t ht) +
    (wrOp (d.conn τ) p m f).val.val (x.toRow t ht))
  rw [add_comm,← h,inv_smul_smul₀ (scale_pos (d:=d) (x:=x) (t:=t)).ne']

theorem Represents.actsS {S : ℕ → Sections H A →L[ℝ] Sections H A}
    (hs : d.Represents τ p .s S) (hp : Moment L a M (fun i => ‖p i‖ₑ)) :
    (d.data τ p).Acts (space.ops (d.conn τ) p).ss S := by
  intro m F f hf i
  rcases i with ⟨x,t,ht⟩
  change ev x t (S m F) = space.weightedRow L d.n d.ρ d.ζ _ (x.toRow t ht)
  rw [hs.formula m x t ht.1,act_S ht hp hf m]

end Bost.An.Rows.Scale
