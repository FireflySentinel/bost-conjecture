module

public import Bost.An.Finite.Initial
public import Bost.Projection.Diagonal

@[expose] public section

noncomputable section
open scoped Classical Matrix.Norms.Operator unitInterval ENNReal
open MeasureTheory
namespace Bost.An.Rows.Scale

variable {H : Type} [Group H] {L : WordLen H} {a M ε : ℝ} {N : ℕ}
    (d : Scale L a M N ε) {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    {x : Chart H} {t : Fin x.m → ℝ} {P Q : Piece}

open Kernel

def offset : Piece → ℕ
  | .r => 2
  | .s => 3
  | _ => 0

omit [Group H] in
theorem mark_card (x : Chart H) : x.mark.card = x.J.card :=
  Finset.card_image_of_injective _ (fun _ _ h => by simpa using h)

theorem parity (P : Piece) (hP : P.Long) (τ : I) (i j : d.Index) (h : d.entry τ P i j ≠ 0) :
    (d.chart i).J.card % 2 = ((d.chart j).J.card + offset P) % 2 := by
  by_contra hh
  apply h
  refine setIntegral_eq_zero_of_forall_eq_zero fun u _ => ?_
  let x := d.chart i
  let y := d.chart j
  let t := (d.atNode i).val
  have hd : Gr.Degree (y.m + offset P) (P.form (d.conn τ) (x.path y.g) (x.clock t u) y.m) := by
    rcases hP with rfl|rfl
    · exact degree_R _ (x.tame_path _) _ _ _
    · exact degree_S _ (x.tame_path _) _ _ _
  have hz : Kernel.entry (P.form (d.conn τ) (x.path y.g) (x.clock t u) y.m) y.m x.mark y.J = 0 := by
    by_contra hne
    have he := (entry_degree hd x.old hne).2
    rw [mark_card] at he
    exact hh he
  rw [density,kernel,Chart.entry,coeff,weighted,hz]
  simp

def odd (i : d.Index) := (d.chart i).J.card % 2 = 1

theorem even_blank {i : d.Index} (h : d.blank i) : ¬d.odd i := by
  change (d.chart i).J = ∅ at h
  simp [odd,h]

def evenPart (A : Type*) [NormedRing A] := Proj.diag (fun i => ¬ d.odd i) A
def oddPart (A : Type*) [NormedRing A] := Proj.diag d.odd A

omit [NormedAlgebra ℝ A] in
theorem grading (h1 : ‖(1:A)‖ ≤ 1) : Proj.Grading d.scale (d.evenPart A) (d.oddPart A) :=
  Proj.diag_grade _ _ h1

theorem raw_graded [CompleteSpace A] (p : H → A) (τ : I) :
    Proj.Graded (d.evenPart (Ell1 H A)) (d.oddPart (Ell1 H A))
      (d.mat p .r τ) (d.mat p .s τ) := by
  apply Proj.diag_graded
  · intro i j h
    have he : d.entry τ .r i j ≠ 0 := fun he => h (by rw [d.mat_apply,he,zero_smul])
    have hp := d.parity .r long_r τ i j he
    unfold odd; simp only [offset] at hp; omega
  · intro i j h
    have he : d.entry τ .s i j ≠ 0 := fun he => h (by rw [d.mat_apply,he,zero_smul])
    have hp := d.parity .s long_s τ i j he
    unfold odd; simp only [offset] at hp; omega

theorem cut_graded [CompleteSpace A] (p : H → A) :
    Proj.Graded (d.evenPart (Ell1 H A)) (d.oddPart (Ell1 H A))
      ((d.cutKer .r).eval p) ((d.cutKer .s).eval p) := by
  apply Proj.diag_graded
  · intro i j h
    have he : d.entry 1 .r i j ≠ 0 := fun he => h (by simp [d.cut_apply,d.mat_apply,he])
    have hp := d.parity .r long_r 1 i j he
    unfold odd; simp only [offset] at hp; omega
  · intro i j h
    have he : d.entry 1 .s i j ≠ 0 := fun he => h (by simp [d.cut_apply,d.mat_apply,he])
    have hp := d.parity .s long_s 1 i j he
    unfold odd; simp only [offset] at hp; omega

theorem odd_embed (A : Type*) [NormedRing A] : d.oddPart A * d.embed A = 0 := by
  apply Matrix.ext; intro i j
  rw [oddPart,Proj.diag_left,embed,col_apply]
  by_cases h : d.blank i
  · rw [ite_eq_right (d.even_blank h)]; rfl
  · simp [h]

theorem embed_odd (A : Type*) [NormedRing A] : d.embed A * d.oddPart A = 0 := by
  apply Matrix.ext; intro i j
  rw [oddPart,Proj.diag_right,embed,col_apply]
  by_cases h : j = d.baseIndex
  · subst j; simp [d.even_blank d.blank_base]
  · simp [h]

omit [NormedAlgebra ℝ A] in
theorem odd_corner (v : A) : d.oddPart A * d.corner v = 0 := by
  apply Matrix.ext; intro i j
  rw [oddPart,Proj.diag_left,corner,col_apply]
  by_cases h : i = d.baseIndex
  · subst i; simp [d.even_blank d.blank_base]
  · simp [h]

omit [NormedAlgebra ℝ A] in
theorem corner_odd (v : A) : d.corner v * d.oddPart A = 0 := by
  apply Matrix.ext; intro i j
  rw [oddPart,Proj.diag_right,corner,col_apply]
  by_cases h : j = d.baseIndex
  · subst j; simp [d.even_blank d.blank_base]
  · simp [h]

end Bost.An.Rows.Scale
