import Bost.An.Finite.Coeff

/-! # The compressed matrices act by lifting, applying an operator, and sampling -/
noncomputable section
open scoped Classical Matrix.Norms.Operator unitInterval ENNReal
open MeasureTheory
namespace Bost.An.Rows.Scale

variable {H : Type} [Group H] {L : WordLen H} {a M ε : ℝ} {N : ℕ}
    (d : Scale L a M N ε) {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    {x : Chart H} {t : Fin x.m → ℝ} {P Q : Piece}

variable [CompleteSpace A] {p : Ell1 H A}

theorem integrate_nodes {S V : Type*} [Fintype S] [NormedAddCommGroup V]
    [NormedSpace ℝ V] [CompleteSpace V] {m : ℕ} {f : (Fin m → ℝ) → V}
    {g : S → (Fin m → ℝ) → ℝ} {w : S → V}
    (hc : ∀ i, ContinuousOn (g i) (simplex m))
    (he : ∀ u ∈ simplex m, f u = ∑ i, g i u • w i) :
    ∫ u in simplex m, f u = ∑ i, (∫ u in simplex m, g i u) • w i := by
  have hi (i : S) : IntegrableOn (fun u => g i u • w i) (simplex m) volume :=
    ((hc i).smul continuousOn_const).integrableOn_compact (compact_simplex m)
  simp_rw [← integral_smul_const]
  rw [← integral_finsetSum _ (fun i _ => hi i)]
  exact setIntegral_congr_fun (measurable_simplex m) he

theorem cell_lift (p : Ell1 H A) (P : Piece) (τ : I) (i : d.Index)
    (B : d.Mat (Ell1 H A)) {y : Chart H} (hy : y ∈ d.keptCharts) :
    d.cell τ (wide d.baseIndex p) P (d.chart i) (d.atNode i).val (d.lift B) y =
      ∑ j : ↥(d.mesh y).nodes, d.entry τ P i (d.node hy j) •
        (spread (d.node hy j) (wordVal p (d.word (d.node hy j))) * B) := by
  refine integrate_nodes (m:=y.m) (g:=fun j => d.density τ P i (d.node hy j))
    (fun j => d.density_cont τ P i (d.node hy j)) ?_
  intro u hu
  rw [d.ev_lift B hu,d.interp_in B hy,wide_prod,Finset.mul_sum,Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_smul_comm,smul_smul,copyRow_left]
  rfl

theorem row_lift (hp : Moment L a M (fun i => ‖p i‖ₑ)) (hP : P.Long)
    (τ : I) (i : d.Index) (B : d.Mat (Ell1 H A)) :
    ev (d.chart i) (d.atNode i).val (d.op (p:=wide d.baseIndex p) τ (wide_moment (p:=p) d.baseIndex hp) hP (d.lift B)) =
      ∑ j, d.entry τ P i j • (spread j (wordVal p (d.word j)) * B) := by
  rw [d.op_exact (p:=wide d.baseIndex p) (wide_moment (p:=p) d.baseIndex hp) hP τ (d.atNode i).property
    (d.lift B) (fun y hy u hu => (d.ev_lift B hu).trans (d.interp_out B hy u))]
  rw [partialOp,← Finset.sum_coe_sort,Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun y _ => d.cell_lift p P τ i B y.property

theorem mat_mul (hp : Moment L a M (fun i => ‖p i‖ₑ)) (hP : P.Long)
    (τ : I) (B : d.Mat (Ell1 H A)) :
    d.mat p P τ * B = d.samp (d.op (p:=wide d.baseIndex p) τ (wide_moment (p:=p) d.baseIndex hp) hP (d.lift B)) := by
  apply Matrix.ext; intro i k
  rw [Matrix.mul_apply,samp,collect_apply,d.row_lift hp hP,Matrix.sum_apply]
  exact Finset.sum_congr rfl fun j _ => by rw [Matrix.smul_apply,spread_mul_apply,
    d.mat_apply,smul_mul_assoc]

theorem mat_norm (hp : Moment L a M (fun i => ‖p i‖ₑ)) (hP : P.Long) (τ : I)
    (h1 : ‖(1:A)‖ ≤ 1) : ‖d.mat p P τ‖ ≤ d.X := by
  have hb := norm_one_matrix d.Index (ell_norm_one H h1)
  rw [← mul_one (d.mat p P τ),d.mat_mul hp hP τ]
  exact (d.samp_norm _).trans ((d.op_apply_bound (u:=wide d.baseIndex p)
    (wide_moment (p:=p) d.baseIndex hp) hP τ _).trans
    (mul_le_of_le_one_right d.xpos.le ((d.lift_norm _).trans hb)))

end Bost.An.Rows.Scale
