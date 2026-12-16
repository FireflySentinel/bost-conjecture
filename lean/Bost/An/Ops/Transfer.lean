import Bost.An.Ops.Matrix
import Bost.An.Rows.Joint

/-! # Operator products on the disjoint union of time simplices -/
noncomputable section
open MeasureTheory PowerSeries
open scoped unitInterval
namespace Bost.An.Rows.Scale
open Ops
variable {H : Type} [Group H] {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  {L : WordLen H} {a M ε : ℝ} {N : ℕ} {m : ℕ}
  {d : Scale L a M N ε} {τ : I} {p : H → A}
  {R S T : ℕ → Sections H A →L[ℝ] Sections H A} {P : Piece}

theorem action_apply (hP : P.Long) (x : Chart H) (t : Fin x.m → ℝ) (ht : Interior t)
    {F : Sections H A} {f : d.Tests τ p} (hf : (d.data τ p).Matches F f) :
    d.act τ p P m x t F = d.action τ p P m x t f := by
  refine act_eq_action hP ht hf fun g J => ?_
  have hc : Continuous (fun u => d.kernel τ P x t g J.val u) :=
    d.kernel_cont P x g J.val continuous_const continuous_const continuous_id
  exact (hc.continuousOn.smul (continuousOn_const.mul (ev_cont (target g J) F))).integrableOn_compact
    (compact_simplex m)

def Expansion (d : Scale L a M N ε) (τ : I) (p : H → A) (P : Piece)
    (q : PowerSeries (AddMonoid.End (d.Tests τ p))) :=
  ∀ m (x : Chart H) t, Interior t → ∀ f, d.action τ p P m x t f =
    d.value τ p (PowerSeries.coeff m q f) x t

theorem Represents.action (h : d.Represents τ p P T) (hP : P.Long)
    {q : PowerSeries (AddMonoid.End (d.Tests τ p))} (hq : d.Expansion τ p P q) :
    (d.data τ p).Acts q T := by
  intro m F f hf i
  rcases i with ⟨x,t,ht⟩
  change ev x t (T m F) = space.weightedRow L d.n d.ρ d.ζ _ (x.toRow t ht)
  rw [h.formula m x t ht.1,action_apply hP x t ht hf,hq m x t ht,value_eq _ ht]

theorem product_on_range (hR : d.Represents τ p .r R) (hS : d.Represents τ p .s S)
    (hr : d.Expansion τ p .r (space.ops (d.conn τ) p).rs)
    (hs : d.Expansion τ p .s (space.ops (d.conn τ) p).ss)
    (h : ∀ m F, (d.data τ p).Regular (space.ops (d.conn τ) p) (R m F)) :
    let r := ∑' m, R m
    let s := ∑' m, S m
    (r*s-s*r)*r = 0 ∧ (s^2-r^2+r^3)*r = 0 :=
  Sampling.right _ (hR.action (.inl rfl) hr) (hS.action (.inr rfl) hs)
    hR.summable hS.summable h

end Bost.An.Rows.Scale
