import Bost.An.Finite.Paths

/-! # From the distinguished coordinate to the flat connection -/
noncomputable section
open scoped Classical Matrix.Norms.Operator unitInterval ENNReal
open MeasureTheory
namespace Bost.An.Rows.Scale

variable {H : Type} [Group H] {L : WordLen H} {a M ε : ℝ} {N : ℕ}
    (d : Scale L a M N ε) {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    {x : Chart H} {t : Fin x.m → ℝ} {P Q : Piece}

open Proj.Family

variable [CompleteSpace A] {p : Ell1 H A}

theorem at_flat (h1 : ‖(1:A)‖ ≤ 1) (he : p*p=p) (hp : Moment L a M (fun i => ‖p i‖ₑ)) :
    Proj.Start d.scale (d.evenPart (Ell1 H A)) (d.oddPart (Ell1 H A))
      (d.mat p .r 0) (d.mat p .s 0) (d.embed (Ell1 H A)) (d.corner p) where
  g := d.grading (ell_norm_one H h1)
  graded := d.raw_graded p 0
  sx := Proj.Scale.Size.first (d.mat_norm hp long_r 0 h1)
  sj := Proj.Scale.Size.unit (d.embed_norm (ell_norm_one H h1))
  sq := d.corner_bound hp
  qq := (d.corner_mul p p).trans (congrArg _ he)
  qj := d.corner_embed p
  jx := d.embed_r p
  fq := d.odd_corner p
  qf := d.corner_odd p
  fj := d.odd_embed _
  yx := d.mat_sr p
  xj := d.initial hp h1 he

def first : d.Path := (d.input + d.odds).segment (d.inclusion * d.input + d.odds)
def second : d.Path := (d.inclusion * d.input + d.odds).segment
  (d.inclusion * d.input * ((d.middle .r).freeze 0) + d.odds)
def third : d.Path := (d.inclusion * d.input * ((d.middle .r).freeze 0) + d.odds).segment
  ((d.project d.middle).freeze 0)

theorem first_valid : d.first.Valid d.scale := by
  intro A _ _ _ h1 p he hp t
  simp only [first,val_segment,val_add,val_mul,inclusion_val,input_val,odds_val]
  exact (d.at_flat h1 he hp).first t

theorem second_valid : d.second.Valid d.scale := by
  intro A _ _ _ h1 p he hp t
  simp only [second,val_segment,val_add,val_mul,inclusion_val,input_val,odds_val,val_freeze,middle_val]
  exact (d.at_flat h1 he hp).second t

theorem third_valid (hr : d.OnRange) : d.third.Valid d.scale := by
  intro A _ _ _ h1 p he hp t
  simp only [third,val_segment,val_add,val_mul,inclusion_val,input_val,odds_val,val_freeze,
    middle_val,project_val]
  exact (d.at_flat h1 he hp).third (d.compressed hr hp h1 he 0).pair
    (norm_one_matrix _ (ell_norm_one H h1)) t

theorem first_seam : d.first.ker 1 = d.second.ker 0 := by
  rw [first,second,segment_end,segment_start]
  rfl

theorem second_seam : d.second.ker 1 = d.third.ker 0 := by
  rw [second,third,segment_end,segment_start]
  rfl

theorem third_seam : d.third.ker 1 = (d.project d.middle).ker 0 := by
  rw [third,segment_end,ker_freeze]

def path : d.Path :=
  (((d.first.join d.second).join d.third).join (d.project d.middle)).join (d.project d.taper)

theorem path_valid (hr : d.OnRange) : d.path.Valid d.scale := by
  have a := d.first_valid.join d.second_valid d.first_seam
  have b := a.join (d.third_valid hr) ((join_end _ _).trans d.second_seam)
  have h := b.join (d.middle_valid hr) ((join_end _ _).trans d.third_seam)
  exact h.join (d.taper_valid hr) ((join_end _ _).trans d.project_seam)

theorem path_end : WordKer.Propagates d.label (8*(2*ε)) (d.path.ker 1) := by
  rw [path,join_end]
  exact d.project_end

theorem path_start : d.path.ker 0 = WordKer.letter H (d.corner (1:ℝ)) +
    WordKer.const H (d.oddPart ℝ) := by
  rw [path,join_start _ _ ((join_end _ _).trans d.project_seam),
    join_start _ _ ((join_end _ _).trans d.third_seam),
    join_start _ _ ((join_end _ _).trans d.second_seam),
    join_start _ _ d.first_seam,first,segment_start]
  rfl

end Bost.An.Rows.Scale
