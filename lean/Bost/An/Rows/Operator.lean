import Bost.An.Rows.Term

/-! # Realization of the row kernels by bounded operators -/
noncomputable section
open MeasureTheory
open scoped unitInterval ENNReal
namespace Bost.An.Rows.Scale
variable {H : Type} [Group H] {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
  [CompleteSpace A] {L : WordLen H} {a M ε : ℝ} {N : ℕ}
  (d : Scale L a M N ε) (τ : I) {p : H → A} {P : Piece}
  (hp : Moment L a M (fun i => ‖p i‖ₑ)) (hP : P.Long)

include hp hP in
omit [CompleteSpace A] in
theorem term_summable (m : ℕ) (x : Chart H) {t : Fin x.m → ℝ} (ht : t ∈ simplex x.m)
    (F : Sections H A) :
    Summable (fun g : Fin (m+1) → H => ‖d.summand τ p P x t F g‖) := by
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun g => d.term_bound hP ht τ p F g hp) ((d.costs_summable hp m).mul_right _)

include hp hP in
omit [CompleteSpace A] in
theorem act_norm (m : ℕ) (x : Chart H) (t : Fin x.m → ℝ) (ht : t ∈ simplex x.m)
    (F : Sections H A) : ‖d.act τ p P m x t F‖ ≤ d.rate m * ‖F‖ := by
  have h := d.term_summable τ hp hP m x ht F
  refine (norm_tsum_le_tsum_norm h).trans ?_
  refine (h.tsum_le_tsum (fun g => d.term_bound hP ht τ p F g hp)
    ((d.costs_summable hp m).mul_right _)).trans ?_
  rw [tsum_mul_right]
  exact mul_le_mul_of_nonneg_right (d.costs_tsum hp m) (norm_nonneg _)

include hp hP in
theorem act_cont (m : ℕ) (F : Sections H A) (x : Chart H) :
    ContinuousOn (fun t => d.act τ p P m x t F) (simplex x.m) := by
  exact continuousOn_tsum (fun g => d.term_cont τ p P x F g)
    ((d.costs_summable hp m).mul_right ‖F‖) (fun g t ht => d.term_bound hP ht τ p F g hp)

include hp hP in
theorem act_add (m : ℕ) (x : Chart H) {t : Fin x.m → ℝ} (ht : t ∈ simplex x.m)
    (F G : Sections H A) :
    d.act τ p P m x t (F + G) = d.act τ p P m x t F + d.act τ p P m x t G := by
  change _ = (∑' g : Fin (m+1) → H, d.summand τ p P x t F g) +
    ∑' g : Fin (m+1) → H, d.summand τ p P x t G g
  rw [← ((d.term_summable τ hp hP m x ht F).of_norm.tsum_add
    (d.term_summable τ hp hP m x ht G).of_norm)]
  refine tsum_congr fun g => ?_
  simp only [summand,map_add,mul_add,smul_add,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun J _ => integral_add (d.term_integrable τ p P x t F g J)
    (d.term_integrable τ p P x t G g J)

omit [CompleteSpace A] in
theorem act_smul (p : H → A) (P : Piece) (m : ℕ) (x : Chart H) (t : Fin x.m → ℝ)
    (c : ℝ) (F : Sections H A) :
    d.act τ p P m x t (c • F) = c • d.act τ p P m x t F := by
  rw [act,act,← tsum_const_smul'']
  refine tsum_congr fun g => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [← integral_smul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  dsimp only
  rw [map_smul,mul_smul_comm,smul_comm]

def homogeneous (m : ℕ) (hp : Moment L a M (fun i => ‖p i‖ₑ)) (hP : P.Long) :
    Sections H A →L[ℝ] Sections H A :=
  let f : Sections H A →ₗ[ℝ] Sections H A := {
    toFun F := sect (fun x t => d.act τ p P m x t F) (d.act_cont τ hp hP m F)
      (d.rate m * ‖F‖) (fun x t ht => d.act_norm τ hp hP m x t ht F)
    map_add' F G := by
      apply ev_ext
      intro x t ht
      rw [map_add,ev_sect _ _ _ _ x ht,ev_sect _ _ _ _ x ht,ev_sect _ _ _ _ x ht]
      exact d.act_add τ hp hP m x ht F G
    map_smul' c F := by
      simp only [RingHom.id_apply]
      apply ev_ext
      intro x t ht
      rw [map_smul,ev_sect _ _ _ _ x ht,ev_sect _ _ _ _ x ht]
      exact d.act_smul τ p P m x t c F }
  f.mkContinuous (d.rate m) (fun F => sect_norm (mul_nonneg (d.rate_nonneg m) (norm_nonneg F))
    (fun x t ht => by
      rw [ev_apply x ht]
      exact d.act_norm τ hp hP m x t ht F))

theorem homogeneous_apply (m : ℕ) (x : Chart H) {t : Fin x.m → ℝ} (ht : t ∈ simplex x.m)
    (F : Sections H A) :
    ev x t (d.homogeneous τ m hp hP F) = d.act τ p P m x t F := by
  rw [ev_apply x ht]; rfl

theorem homogeneous_norm (m : ℕ) : ‖d.homogeneous τ m hp hP‖ ≤ d.rate m := by
  refine ContinuousLinearMap.opNorm_le_bound _ (d.rate_nonneg m) fun F =>
    sect_norm (mul_nonneg (d.rate_nonneg m) (norm_nonneg F)) fun x t ht => ?_
  rw [d.homogeneous_apply τ hp hP m x ht]
  exact d.act_norm τ hp hP m x t ht F

theorem represents : d.Represents τ p P (fun m => d.homogeneous τ m hp hP) where
  formula m x _ ht := d.homogeneous_apply τ hp hP m x ht
  summable := Summable.of_nonneg_of_le (fun _ => ContinuousLinearMap.opNorm_nonneg _)
    (d.homogeneous_norm τ hp hP) d.rate_summable

def op (hp : Moment L a M (fun i => ‖p i‖ₑ)) (hP : P.Long) :
    Sections H A →L[ℝ] Sections H A := ∑' m, d.homogeneous τ m hp hP

theorem norm_series {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (T : ℕ → E →L[ℝ] E) (h : Summable (fun m => ‖T m‖)) (hr : ∀ m, ‖T m‖ ≤ d.rate m) :
    ‖∑' m, T m‖ ≤ d.X := by
  have hh : ‖∑' m, T m‖ ≤ ∑' m, ‖T m‖ := norm_tsum_le_tsum_norm h
  exact hh.trans ((h.tsum_le_tsum hr d.rate_summable).trans d.rate_tsum)

theorem op_norm : ‖d.op τ hp hP‖ ≤ d.X :=
  d.norm_series (E:=Sections H A) (fun m => d.homogeneous τ m hp hP)
    (d.represents τ hp hP).summable (d.homogeneous_norm τ hp hP)

end Bost.An.Rows.Scale
