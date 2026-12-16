import Bost.Projection.Bounds

/-! # Products of compressed operators -/
noncomputable section
namespace Bost.Proj

variable {E A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedRing A]
  {c : Scale} {x y : A} {U V : E →L[ℝ] E}

structure Compression (c : Scale) (E A : Type*) [NormedAddCommGroup E] [NormedRing A] where
  lift : A → E
  samp : E → A
  samp_sub : ∀ F G, samp (F-G) = samp F - samp G
  samp_le : ∀ F, ‖samp F‖ ≤ ‖F‖
  seed : c.Size 0 (lift 1)

namespace Compression

variable (b : Compression c E A)

structure Realizes (U : E →L[ℝ] E) (x : A) : Prop where
  mat : c.Size 1 x
  act : ∀ F, ‖U F‖ ≤ c.X * ‖F‖
  mul : ∀ w, x * w = b.samp (U (b.lift w))

def Inserts (U V : E →L[ℝ] E) : Prop :=
  ∀ F, ‖U (V F - b.lift (b.samp (V F)))‖ ≤ 5 * c.X * c.t * ‖F‖

variable {b} {F : E} {k n : ℕ}

theorem Realizes.size (h : b.Realizes U x) (hF : c.Size k F) : c.Size (k+1) (U F) := by
  rw [Scale.Size,pow_succ']
  exact (h.act _).trans (mul_le_mul_of_nonneg_left hF.le c.pos.le)

theorem Realizes.start (h : b.Realizes U x) : x = b.samp (U (b.lift 1)) :=
  (mul_one _).symm.trans (h.mul 1)

theorem Realizes.advance (h : b.Realizes U x) (hi : b.Inserts U V) (hF : c.Size k F) :
    c.Err (2+k) (x*b.samp (V F)) (b.samp (U (V F))) := by
  rw [Scale.Err,h.mul,norm_sub_rev,← b.samp_sub,← map_sub]
  refine (b.samp_le _).trans ((hi F).trans ?_)
  have hh : 5 * c.X ≤ c.X^2 := by
    rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith [c.eight]) c.pos.le
  rw [pow_add,mul_right_comm (c.X^2)]
  exact mul_le_mul (mul_le_mul_of_nonneg_right hh c.tp.le) hF.le (norm_nonneg _)
    (mul_nonneg (sq_nonneg _) c.tp.le)

theorem Realizes.prepend (h : b.Realizes U x) (hi : b.Inserts U V) (hF : c.Size k F)
    (he : c.Err n y (b.samp (V F))) :
    c.Err (max (1+n) (2+k)+1) (x*y) (b.samp (U (V F))) :=
  (he.lmul h.mat).trans (h.advance hi hF)

theorem Realizes.two (h : b.Realizes U x) (g : b.Realizes V y) (hi : b.Inserts U V) :
    c.Err 2 (x*y) (b.samp (U (V (b.lift 1)))) := by
  rw [g.start]
  exact h.advance hi b.seed

theorem right_identities (h : b.Realizes U x) (g : b.Realizes V y)
    (h11 : b.Inserts U U) (h12 : b.Inserts U V)
    (h21 : b.Inserts V U) (h22 : b.Inserts V V)
    (hcomm : (U*V-V*U)*U^2 = 0) (hsq : (V^2-U^2+U^3)*U^2 = 0) :
    c.Err 12 (x*(y*(x*x))) (y*(x*(x*x))) ∧
      c.Err 12 (y*(y*(x*x))) (x*(x*(x*x)) - x*(x*(x*(x*x)))) := by
  have hF := h.size b.seed
  have hr := h.two h h11
  have hr₃ := h.prepend h11 hF hr
  have hr₄ := h.prepend h11 (h.size hF) hr₃
  have hr₅ := h.prepend h11 (h.size (h.size hF)) hr₄
  have hs := g.prepend h21 hF hr
  have hsr := h.prepend h12 (h.size hF) hs
  have hrs := g.prepend h21 (h.size hF) hr₃
  have hss := g.prepend h22 (h.size hF) hs
  have hu : U (V (U (U (b.lift 1)))) = V (U (U (U (b.lift 1)))) := by
    have he := DFunLike.congr_fun hcomm (b.lift 1)
    simpa only [pow_two,_root_.mul_apply_eq_comp,_root_.sub_apply,
      _root_.zero_apply,sub_eq_zero] using he
  have hv : V (V (U (U (b.lift 1)))) =
      U (U (U (U (b.lift 1)))) - U (U (U (U (U (b.lift 1))))) := by
    have he := DFunLike.congr_fun hsq (b.lift 1)
    simp only [pow_succ,pow_zero,one_mul,_root_.mul_apply_eq_comp,
      _root_.sub_apply,_root_.add_apply,
      _root_.zero_apply] at he
    exact sub_eq_zero.mp (by simp only [sub_sub_eq_add_sub, sub_add_eq_add_sub] at *; abel_nf at *; exact he)
  rw [hu] at hsr
  rw [hv,b.samp_sub] at hss
  exact ⟨(hsr.trans hrs.symm).mono (by decide), (hss.trans (hr₄.sub hr₅).symm).mono (by decide)⟩

end Compression
end Bost.Proj
