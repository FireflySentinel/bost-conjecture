import Bost.Projection.Constant

/-! # The polynomial as a regular family, with propagation control -/
noncomputable section
open Filter Topology
open scoped Classical Matrix.Norms.Operator unitInterval ENNReal
namespace Bost.Proj
variable {H S : Type} [Group H] [Fintype S] {L : WordLen H} {a M : ℝ}
  {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] {p : Ell1 H A}

namespace Family
variable [DecidableEq S]

def poly (e f x y : Family L a M S) : Family L a M S :=
  let u : Family L a M S := const 1
  let x2 := x*x
  let x3 := x2*x
  let x4 := x3*x
  let x5 := x4*x
  let x6 := x5*x
  let w := y*x2
  e * (x6 + (u+x+x2+x3+x4+x5)*w) + f * (w+(u-x6))

theorem val_poly (e f x y : Family L a M S) (t : I)
    (hp : Moment L a M (fun i => ‖p i‖ₑ)) :
    (poly e f x y).val t hp = polynomial (e.val t hp) (f.val t hp) (x.val t hp) (y.val t hp) := by
  simp only [poly,val_add,val_sub,val_mul,val_one,polynomial,upper,geom,pow_succ,pow_zero,one_mul]

theorem poly_congr {e f x y e' f' x' y' : Family L a M S} {t s : I}
    (he : e.ker t = e'.ker s) (hf : f.ker t = f'.ker s)
    (hx : x.ker t = x'.ker s) (hy : y.ker t = y'.ker s) :
    (poly e f x y).ker t = (poly e' f' x' y').ker s := by
  simp only [poly,ker_add,ker_mul,ker_sub,ker_const,he,hf,hx,hy]

theorem prop_poly {e f x y : Family L a M S} {t : I} {z : S → EFin H} {δ : ℝ}
    (hd : 0 ≤ δ)
    (he : WordKer.Propagates z 0 (e.ker t)) (hf : WordKer.Propagates z 0 (f.ker t))
    (hx : WordKer.Propagates z δ (x.ker t)) (hy : WordKer.Propagates z δ (y.ker t)) :
    WordKer.Propagates z (8*δ) ((poly e f x y).ker t) := by
  have hu := one_prop z
  have h₂ := (hx.mul hx).mono (by linarith : δ+δ ≤ 2*δ)
  have h₃ := (h₂.mul hx).mono (by linarith : 2*δ+δ ≤ 3*δ)
  have h₄ := (h₃.mul hx).mono (by linarith : 3*δ+δ ≤ 4*δ)
  have h₅ := (h₄.mul hx).mono (by linarith : 4*δ+δ ≤ 5*δ)
  have h₆ := (h₅.mul hx).mono (by linarith : 5*δ+δ ≤ 6*δ)
  have hw := (hy.mul h₂).mono (by linarith : δ+2*δ ≤ 3*δ)
  have hg₃ := (((hu.mono (by linarith : 0 ≤ 3*δ)).add (hx.mono (by linarith))).add
    (h₂.mono (by linarith))).add h₃
  have hg := ((hg₃.mono (by linarith : 3*δ ≤ 5*δ)).add (h₄.mono (by linarith))).add h₅
  have ht := (hg.mul hw).mono (by linarith : 5*δ+3*δ ≤ 8*δ)
  have hb := (hw.mono (by linarith : 3*δ ≤ 6*δ)).add ((hu.mono (by linarith)).sub h₆)
  have h1 := (he.mul ((h₆.mono (by linarith)).add ht)).mono (by linarith : 0+8*δ ≤ 8*δ)
  have h2 := (hf.mul hb).mono (by linarith : 0+6*δ ≤ 8*δ)
  exact h1.add h2

end Family
end Bost.Proj
