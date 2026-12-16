import Bost.An.Finite.Parity
import Bost.Projection.Kernel

/-! # Paths of graded pairs before and after the cut -/
noncomputable section
open scoped Classical Matrix.Norms.Operator unitInterval ENNReal
open MeasureTheory
namespace Bost.An.Rows.Scale

variable {H : Type} [Group H] {L : WordLen H} {a M ε : ℝ} {N : ℕ}
    (d : Scale L a M N ε) {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    {x : Chart H} {t : Fin x.m → ℝ} {P Q : Piece}

open Proj.Family
abbrev Path := Proj.Family L a M d.Index

def evens : d.Path := const (d.evenPart ℝ)
def odds : d.Path := const (d.oddPart ℝ)
def inclusion : d.Path := const (d.embed ℝ)
def input : d.Path := letter d.ha (d.corner (1:ℝ))

def middle (P : Piece) : d.Path := ⟨d.raw P,d.raw_reg P⟩
def last (P : Piece) : d.Path := ⟨fun _ => d.cutKer P,d.cut_reg P⟩
def taper (P : Piece) : d.Path := ((d.middle P).freeze 1).segment (d.last P)

def project (T : Piece → d.Path) : d.Path := poly d.evens d.odds (T .r) (T .s)

theorem project_seam : (d.project d.middle).ker 1 = (d.project d.taper).ker 0 := by
  refine poly_congr rfl rfl ?_ ?_ <;> simp only [taper,segment_start,ker_freeze]

theorem project_end : WordKer.Propagates d.label (8*(2*ε)) ((d.project d.taper).ker 1) := by
  have h (P : Piece) : WordKer.Propagates d.label (2*ε) ((d.taper P).ker 1) := by
    rw [taper,segment_end]
    exact d.cut_prop P
  exact prop_poly (by linarith [d.epos]) (diag_prop _ _) (diag_prop _ _) (h .r) (h .s)

variable [CompleteSpace A] {p : Ell1 H A}
    (t : I) (hp : Moment L a M (fun i => ‖p i‖ₑ))

@[simp] theorem evens_val : d.evens.val t hp = d.evenPart (Ell1 H A) := val_diag _ _ _
@[simp] theorem odds_val : d.odds.val t hp = d.oddPart (Ell1 H A) := val_diag _ _ _

@[simp] theorem inclusion_val : d.inclusion.val t hp = d.embed (Ell1 H A) := by
  apply Matrix.ext; intro i j
  rw [inclusion,val_const,embed,embed,col_apply,col_apply]; split_ifs <;> simp

@[simp] theorem input_val : d.input.val t hp = d.corner p := by
  apply Matrix.ext; intro i j
  rw [input,val_letter,corner,corner,col_apply,col_apply]; split_ifs <;> simp

omit [CompleteSpace A] in
@[simp] theorem middle_val (P : Piece) : (d.middle P).val t hp = d.mat p P t := rfl
omit [CompleteSpace A] in
@[simp] theorem last_val (P : Piece) : (d.last P).val t hp = (d.cutKer P).eval p := rfl

theorem project_val (T : Piece → d.Path) :
    (d.project T).val t hp = Proj.polynomial (d.evenPart (Ell1 H A)) (d.oddPart (Ell1 H A))
      ((T .r).val t hp) ((T .s).val t hp) := by
  rw [project,val_poly,evens_val,odds_val]

theorem middle_valid (hr : d.OnRange) : (d.project d.middle).Valid d.scale := by
  intro A _ _ _ h1 p he hp t
  rw [d.project_val,d.middle_val,d.middle_val]
  have hb := ell_norm_one H h1
  exact (d.compressed hr hp h1 he t).pair.good (norm_one_matrix _ hb) (d.grading hb)
    (d.raw_graded p t)

theorem taper_valid (hr : d.OnRange) : (d.project d.taper).Valid d.scale := by
  intro A _ _ _ h1 p he hp t
  simp only [d.project_val,taper,val_segment,val_freeze,middle_val,last_val]
  have hb := ell_norm_one H h1
  have hh := (d.compressed hr hp h1 he 1).interpolate (d.cut_close hp h1 long_r)
    (d.cut_close hp h1 long_s) t
  exact hh.good (norm_one_matrix _ hb) (d.grading hb)
    ((d.raw_graded p 1).interpolate (d.cut_graded p) t)

end Bost.An.Rows.Scale
