import Bost.An.Ops.Layer

/-! # Differentiating a single transported entry -/
noncomputable section
open MeasureTheory Filter Topology
open scoped unitInterval ENNReal ContDiff
namespace Bost.An.Rows.Scale
open Ops Ops.Node Ops.Fiber Gr Kernel
variable {H : Type} [Group H] {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  {L : WordLen H} {a M ε : ℝ} {N : ℕ} {m : ℕ} {i : ℤ}
  {d : Scale L a M N ε} {τ : I} {p : H → A} {P : Piece} {x : Chart H} {t : Fin x.m → ℝ}
  {F : Sections H A} {f : d.Tests τ p}

theorem entry_part_deriv (C : Conn H) {b : ℤ → H} (hb : Tame b)
    (v : ℤ → ℝ) (i : ℤ) (m : ℕ) (U J : Finset ℤ) (r : ℝ) :
    HasDerivAt (fun s => C.z b 0 m (Function.update v i s) *
        entry (R C b (Function.update v i s) m 0) m U J)
      (C.z b 0 m (Function.update v i r) *
        entry (part C b (Function.update v i r) m i) m U J) r := by
  let w := Function.update v i r
  let f := fun w => R C b w m 0
  have h : GCD 1 f := (cd_R C hb m 0).of_le (by simp)
  have he := ((C.cd_logZ hb 0 m).hasDerivAt_update (by simp) i v r).exp
  have hd := ((h.mul (GCD.const (terminal m J)) (U ∪ future m)).hasDerivAt_update
    le_rfl i v r).const_mul ((-1:ℝ)^(m*U.card))
  have hp := congrArg (fun a : Gr ℝ => a (U ∪ future m))
    (gpd_mul h (GCD.const (terminal m J)) i w)
  have hz : gpd i (fun _ => terminal m J) w = 0 := by ext; simp [gpd_apply,pd_const]
  rw [hz,mul_zero,add_zero] at hp
  simp only [gpd_apply] at hp
  convert he.mul hd using 1
  · rfl
  simp only [f,Conn.z,entry,part,add_mul,smul_mul_assoc,Gr.add_apply,Gr.smul_apply,smul_eq_mul,
    show Function.update v i r = w from rfl]
  simp only [f] at hp
  rw [hp]
  ring

theorem Z_untouched (v : ℤ → ℝ) (b : ℤ → H) (n ρ ζ : ℝ) (J : Finset ℤ) (hi : i ∉ J)
    (r : ℝ) : Z L n ρ ζ (Function.update v i r) b J = Z L n ρ ζ v b J := by
  rw [Z,Z,Wt,Wt]
  congr 1
  refine Finset.prod_congr rfl fun k hk => ?_
  have he (j) (hj : j ∈ J) : Function.update v i r j = v j :=
    Function.update_of_ne (by rintro rfl; contradiction) _ _
  have hn : nbr n ρ (Function.update v i r) J k = nbr n ρ v J k :=
    Finset.sum_congr rfl fun j hj => by rw [he j hj,he k hk]
  rw [hn]

omit [CompleteSpace A] in
theorem layer_deriv (hi : i ∈ x.mark) (g : Letters H m) (u : Times m) (r : ℝ) :
    HasDerivAt (fun s => d.layer τ p (x.omitMark i) (x.vary t i s) F (d.rLayer τ m) g u)
      (d.layer τ p (x.omitMark i) (x.vary t i r) F (d.pLayer τ m i) g u) r := by
  let y := x.omitMark i
  let v := x.clock t u
  have he (s) : (x.omitMark i).clock (x.vary t i s) u = Function.update v i s := x.clock_vary t hi s u
  unfold layer
  dsimp only
  refine HasDerivAt.fun_sum fun J _ => ?_
  have hn : i ∉ J.val := fun h => lt_asymm (x.old i hi)
    (Finset.mem_Ioo.mp (mem_choices.mp J.property h)).1
  simp only [he,Z_untouched _ _ _ _ _ _ hn]
  exact ((entry_part_deriv (d.conn τ) (y.tame_path g) v i m y.mark J.val r).mul_const
    (Z L d.n d.ρ d.ζ v (y.path g) J.val)).smul_const (product p g * ev (target g J) u F)

end Bost.An.Rows.Scale
