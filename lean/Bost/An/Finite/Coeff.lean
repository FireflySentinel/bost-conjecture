module

public import Bost.An.Finite.Insertion
public import Bost.Column

@[expose] public section

noncomputable section
open scoped Classical Matrix.Norms.Operator unitInterval ENNReal
open MeasureTheory
namespace Bost.An.Rows.Scale

variable {H : Type} [Group H] {L : WordLen H} {a M ε : ℝ} {N : ℕ}
    (d : Scale L a M N ε) {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    {x : Chart H} {t : Fin x.m → ℝ} {P Q : Piece}

def word (j : d.Index) : List H := List.ofFn (d.chart j).g

def density (τ : I) (P : Piece) (i j : d.Index) (u : Fin (d.chart j).m → ℝ) :=
  d.kernel τ P (d.chart i) (d.atNode i).val (d.chart j).g (d.chart j).J u * d.coeffFun j u

def entry (τ : I) (P : Piece) (i j : d.Index) :=
  ∫ u in simplex (d.chart j).m, d.density τ P i j u

theorem density_cont (τ : I) (P : Piece) (i j : d.Index) :
    ContinuousOn (d.density τ P i j) (simplex (d.chart j).m) :=
  (d.kernel_cont P _ _ _ continuous_const continuous_const continuous_id).continuousOn.mul
    (d.coeff_cont j)

theorem entry_cont (P : Piece) (i j : d.Index) :
    Continuous fun τ => d.entry τ P i j := by
  rw [← continuousOn_univ]
  refine integral_of_family (f:=fun τ => d.density τ P i j) isCompact_univ ?_
  exact (d.kernel_cont P _ _ _ continuous_fst continuous_const continuous_snd).continuousOn.mul
    ((d.coeff_cont j).comp continuous_snd.continuousOn fun _ h => h.2)

def raw (P : Piece) (τ : I) : WordKer H d.Index := WordKer.column d.word (d.entry τ P)

def closePair (i j : d.Index) :=
  dist1 (d.label i) ((d.word j).prod • d.label j) ≤ 2*ε

def cutEntry (P : Piece) (i j : d.Index) := if d.closePair i j then d.entry 1 P i j else 0

def cutKer (P : Piece) : WordKer H d.Index := WordKer.column d.word (d.cutEntry P)

theorem raw_reg (P : Piece) : WordKer.Regular L a M (d.raw P) :=
  WordKer.column_reg _ d.ha.le (d.entry_cont P)

theorem cut_reg (P : Piece) : WordKer.Regular L a M (fun _ => d.cutKer P) :=
  WordKer.column_reg _ d.ha.le (fun _ _ => continuous_const)

theorem cut_prop (P : Piece) : WordKer.Propagates d.label (2*ε) (d.cutKer P) := by
  intro l i j h
  by_cases he : l = d.word j
  · subst l
    by_contra hh
    have hf : ¬d.closePair i j := hh
    simp [cutKer,WordKer.column,cutEntry,hf] at h
  · simp [cutKer,WordKer.column,he] at h

def mat (p : H → A) (P : Piece) (τ : I) : d.Mat (Ell1 H A) := (d.raw P τ).eval p

theorem mat_apply (p : H → A) (P : Piece) (τ : I) (i j : d.Index) :
    d.mat p P τ i j = d.entry τ P i j • wordVal p (d.word j) :=
  WordKer.column_eval _ _ _ _ _

theorem cut_apply (p : H → A) (P : Piece) (i j : d.Index) :
    (d.cutKer P).eval p i j = if d.closePair i j then d.mat p P 1 i j else 0 := by
  rw [cutKer,WordKer.column_eval,cutEntry,d.mat_apply]
  simp [ite_smul]

end Bost.An.Rows.Scale
