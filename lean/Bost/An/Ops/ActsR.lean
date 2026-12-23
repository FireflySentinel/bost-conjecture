module

public import Bost.An.Ops.FlatBound
public import Bost.An.Ops.Transfer
public import Bost.An.Ops.WordR

@[expose] public section

noncomputable section
open MeasureTheory PowerSeries
open scoped unitInterval ENNReal
namespace Bost.An.Rows.Scale
open Ops Ops.Node Ops.Fiber Kernel
variable {H : Type} [Group H] {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  {L : WordLen H} {a M ε : ℝ} {N : ℕ} {m : ℕ}
  {d : Scale L a M N ε} {τ : I} {p : H → A} {P : Piece} {x : Chart H} {t : Fin x.m → ℝ}
  {F : Sections H A} {f : d.Tests τ p} {R : ℕ → Sections H A →L[ℝ] Sections H A}

theorem action_R (ht : Interior t) (f : d.Tests τ p)
    (ha : Absolute (m:=m) (d.flat τ p .r x t f)) :
    d.action τ p .r m x t f =
      d.value τ p ((space.ops (d.conn τ) p).r m f) x t := by
  have h := relativeWord_iff.mp (relativeR (d.conn τ) p m) (x.node t ht)
    (x.node_tail t ht) f x.mark (fun i hi => (x.old i hi).le)
  have hi : (tree p).Iter m (x.node t ht) (d.source τ p .r x f m)
      ((x.node t ht).center ((space.ops (d.conn τ) p).r m f) x.mark) := by
    unfold source
    simpa only [Piece.form,Chart.node,extra,zero_add,future,Rfield] using h
  rw [integrates_eq (.inl rfl) ht f ha hi,Chart.node_value,value_eq _ ht,
    baseWeight,smul_mul_assoc,one_mul]
  rfl

theorem Represents.actsR (hr : d.Represents τ p .r R)
    (hp : Moment L a M (fun i => ‖p i‖ₑ)) :
    (d.data τ p).Acts (space.ops (d.conn τ) p).rs R := by
  intro m F f hf i
  rcases i with ⟨x,t,ht⟩
  change ev x t (R m F) = space.weightedRow L d.n d.ρ d.ζ _ (x.toRow t ht)
  rw [hr.formula m x t ht.1,action_apply (.inl rfl) x t ht hf,
    action_R ht f (flat_absolute (.inl rfl) ht hf hp m),value_eq _ ht,
    Calculus.rs,coeff_mk]

end Bost.An.Rows.Scale
