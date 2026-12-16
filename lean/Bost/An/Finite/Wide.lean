import Bost.An.Finite.RowMatrix

/-! # The convolution idempotent acting on rows -/
noncomputable section
open scoped Matrix.Norms.Operator unitInterval ENNReal
open MeasureTheory
namespace Bost.An.Rows

variable {H S : Type} [Group H] [Fintype S] [DecidableEq S] {b : S}
  {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
  {L : WordLen H} {a M ε : ℝ} {N m : ℕ} {p : Ell1 H R}

def wide (b : S) (p : Ell1 H R) (i : H) : Matrix S S (Ell1 H R) :=
  spread b (wordVal p [i])

omit [NormedAlgebra ℝ R] in
theorem wide_norm (b : S) (p : Ell1 H R) (i : H) : ‖wide b p i‖ = ‖p i‖ := by
  classical
  rw [wide,norm_spread,wordVal_singleton,Ell1.norm_single]

omit [NormedAlgebra ℝ R] in
theorem wide_moment (b : S) (h : Moment L a M (fun i => ‖p i‖ₑ)) :
    Moment L a M (fun i => ‖wide b p i‖ₑ) := by
  simpa only [← ofReal_norm,wide_norm] using! h

theorem wide_convolution (b : S) (h : p * p = p) (i : H) :
    HasSum (fun g => wide b p g * wide b p (g⁻¹*i)) (wide b p i) := by
  classical
  have he : HasSum (fun g => p g * p (g⁻¹*i)) (p i) := by
    have h' := (Ell1.summable_mul_conv p p i).hasSum
    rw [← Ell1.mul_apply,h] at h'
    exact h'
  have hu := (he.map (Ell1.singleHom i) (Ell1.continuous_single i)).mapL
    (spreadL (A:=Ell1 H R) b)
  simp only [wide,wordVal_singleton]
  refine hu.congr_fun fun g => ?_
  simp only [spread_mul,Ell1.single_mul_single,mul_inv_cancel_left]
  rfl

omit [NormedAlgebra ℝ R] in
theorem wide_list (b : S) (p : Ell1 H R) (i : H) (w : List H) :
    ((i::w).map (wide b p)).prod = spread b (wordVal p (i::w)) := by
  induction w generalizing i with
  | nil => simp [wide]
  | cons j w ih =>
    rw [List.map_cons,List.prod_cons,ih,wide,spread_mul,← wordVal_append]
    rfl

omit [NormedAlgebra ℝ R] in
theorem wide_prod (b : S) (p : Ell1 H R) (g : Fin (m+1) → H) :
    product (wide b p) g = spread b (wordVal p (List.ofFn g)) := by
  rw [product,List.ofFn_succ,wide_list]

theorem wide_hasSum (b : S) (p : Ell1 H R) :
    HasSum (wide b p) (spread b p) := by
  classical
  exact (p.hasSum_single.mapL (spreadL b)).congr_fun fun g => by
    rw [wide,wordVal_singleton]
    rfl

omit [NormedAlgebra ℝ R] in
theorem ell_norm_one (H : Type) [Group H] (h : ‖(1:R)‖ ≤ 1) :
    ‖(1:Ell1 H R)‖ ≤ 1 := by
  classical
  rwa [Ell1.one_def,Ell1.norm_single]

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

omit [Group H] [NormedAlgebra ℝ A] [CompleteSpace A] in
theorem product_left {p : H → A} {e : A} (h : ∀ i, e * p i = p i)
    (g : Fin (m+1) → H) : e * product p g = product p g := by
  rw [product,List.ofFn_succ,List.map_cons,List.prod_cons,← mul_assoc,h]

namespace Scale
variable (d : Scale L a M N ε) {q : H → A} {P : Piece} {x : Chart H} {t : Fin x.m → ℝ}

theorem cell_left {e : A} (he : ∀ i, e * q i = q i) (P : Piece) (τ : I) (x : Chart H)
    (t : Fin x.m → ℝ) (F : Sections H A) (y : Chart H) :
    e * d.cell τ q P x t F y = d.cell τ q P x t F y := by
  let l := ContinuousLinearMap.mul ℝ A e
  have h := l.integral_comp_comm (d.cell_integrable τ q P x t F y)
  refine h.symm.trans ?_
  apply integral_congr_ae
  filter_upwards with u
  change e * (_ • (_ * _)) = _
  rw [mul_smul_comm,← mul_assoc,product_left he]

theorem op_left (hq : Moment L a M (fun i => ‖q i‖ₑ)) (hP : P.Long)
    {e : A} (he : ∀ i, e * q i = q i) (τ : I)
    (ht : t ∈ simplex x.m) (F : Sections H A) :
    e * ev x t (d.op τ hq hP F) = ev x t (d.op τ hq hP F) := by
  rw [d.op_eq hq hP τ ht F]
  rw [← (d.cell_summable hq hP τ ht F).of_norm.tsum_mul_left]
  exact tsum_congr (d.cell_left he P τ x t F)

theorem wide_fix (h : Moment L a M (fun i => ‖p i‖ₑ)) (hP : P.Long)
    (b : S) (τ : I) (ht : t ∈ simplex x.m) (F : Sections H (Matrix S S (Ell1 H R))) :
    copyRow b (ev x t (d.op τ (wide_moment b h) hP F)) =
      ev x t (d.op τ (wide_moment b h) hP F) := by
  rw [copyRow_spread]
  have hi (i : H) : spread b 1 * wide b p i = wide b p i := by simp [wide]
  exact d.op_left (q:=wide b p) (e:=spread b 1) (wide_moment b h) hP hi τ ht F

end Scale
end Bost.An.Rows
