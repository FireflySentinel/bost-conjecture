import Bost.An.Ops.PartCoeff
import Bost.An.Ops.ActsR
import Bost.An.Ops.Vary

/-! # Unweighted rows against bounded continuous columns -/
noncomputable section
open MeasureTheory Filter Topology
open scoped unitInterval ENNReal ContDiff
namespace Bost.An.Rows.Scale
open Ops Ops.Node Ops.Fiber Gr Kernel
variable {H : Type} [Group H] {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  {L : WordLen H} {a M ε : ℝ} {N : ℕ} {m : ℕ} {i : ℤ}
  {d : Scale L a M N ε} {τ : I} {p : H → A} {P : Piece} {x : Chart H} {t : Fin x.m → ℝ}
  {F : Sections H A} {f : d.Tests τ p}

abbrev Profile (H : Type) := (ℤ → H) → (ℤ → ℝ) → Gr ℝ

variable (d τ p x t F)
def layer (K : Profile H) (g : Letters H m) (u : Times m) :=
  let b := x.path g
  let v := x.clock t u
  ∑ J : ↥(choices m), ((d.conn τ).z b 0 m v * entry (K b v) m x.mark J.val *
    Z L d.n d.ρ d.ζ v b J.val) • (product p g * ev (target g J) u F)

def scaleMark := Z L d.n d.ρ d.ζ (x.v t) x.b x.mark

def rLayer (m : ℕ) : Profile H := fun b v => R (d.conn τ) b v m 0
def pLayer (m : ℕ) (i : ℤ) : Profile H := fun b v => part (d.conn τ) b v m i
variable {d τ p x t F} {K : Profile H}

theorem scale_pos : 0 < d.scaleMark x t :=
  Z_pos L _ (zero_lt_one.trans_le d.hn) d.hr d.hz

omit [CompleteSpace A] in
theorem layer_eq (K : Profile H) (g : Letters H m) (u : Times m) :
    d.layer τ p x t F K g u = d.scaleMark x t •
      ∑ J : ↥(choices m), rowValue (K (x.path g) (x.clock t u)) (d.conn τ)
        L d.n d.ρ d.ζ (x.clock t u) (x.path g) m x.mark J.val •
        (product p g * ev (target g J) u F) := by
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [rowValue,rowRatio,smul_smul,Chart.Z_mark,Conn.z]
  congr 1
  have hu := (scale_pos (d:=d) (x:=x) (t:=t)).ne'
  unfold scaleMark at *
  field_simp

omit [CompleteSpace A] in
theorem layer_cont (hc : ∀ b, Tame b → GCD ∞ (K b)) (g : Letters H m) :
    ContinuousOn (d.layer τ p x t F K g) (simplex m) := by
  have hv := x.patch_clock (continuous_const (y:=t)) (continuous_id (X:=Times m))
  have hb := x.tame_path g
  have hz := hv.comp (f:=(d.conn τ).logZ (x.path g) 0 m)
    (fun s w => ((d.conn τ).cd_logZ hb 0 m s w).continuous)
  refine continuousOn_finsetSum _ fun J _ => ContinuousOn.smul ?_
    (continuousOn_const.mul (ev_cont (target g J) F))
  have ha := hv.comp (f:=fun v => entry (K (x.path g) v) m x.mark J.val)
    (fun s w => (cd_entry (hc _ hb) m x.mark J.val s w).continuous)
  exact (((Real.continuous_exp.comp hz).mul ha).mul
    (hv.weight L d.n d.ρ d.ζ (x.path g) J.val)).continuousOn

theorem pLayer_cd (b : ℤ → H) (hb : Tame b) : GCD ∞ (d.pLayer τ m i b) := by
  have r := cd_R (d.conn τ) hb m 0
  exact GCD.add (fun J => (r J).pd (by simp) i)
    (GCD.smul (((d.conn τ).cd_logZ hb 0 m).pd (by simp) i) r)

omit [CompleteSpace A] in
theorem layer_piece (g : Letters H m) (u : Times m) :
    d.layer τ p x t F (fun b v => P.form (d.conn τ) b v m) g u =
      d.scaleMark x t • ∑ J : ↥(choices m), d.kernel τ P x t g J.val u •
        (product p g * ev (target g J) u F) := layer_eq _ _ _

end Bost.An.Rows.Scale
