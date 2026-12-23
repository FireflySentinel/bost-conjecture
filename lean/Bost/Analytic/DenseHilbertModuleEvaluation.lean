module

public import Bost.Analytic.HilbertModuleComplete
public import Mathlib.Analysis.Normed.Operator.Extend

@[expose] public section

noncomputable section

namespace Bost.Analytic.HilbertModule

variable {B C V : Type*}
    [NonUnitalNormedRing B] [StarRing B] [CStarRing B] [NormedSpace ℂ B] [StarModule ℂ B]
    [NonUnitalNormedRing C] [StarRing C] [CStarRing C] [NormedSpace ℂ C] [StarModule ℂ C]
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    {M : HilbertModule ℂ B} {N : HilbertModule ℂ C}
    (J : V →L[ℂ] M.V) (L : V →L[ℂ] N.V)

def extendDenseEvaluation : M.V →L[ℂ] N.V :=
  LinearMap.extendOfNorm L.toLinearMap J.toLinearMap

omit [StarModule ℂ B] [StarModule ℂ C] in
theorem extendDenseEvaluation_apply {q : B → C} (hn : ∀ b, ‖q b‖ ≤ ‖b‖)
    (hJ : DenseRange J) (h : ∀ x y, N.inner (L x) (L y) = q (M.inner (J x) (J y))) (x : V) :
    extendDenseEvaluation J L (J x) = L x := by
  refine LinearMap.extendOfNorm_eq (f := L.toLinearMap) (e := J.toLinearMap) hJ
    ⟨1, fun y => ?_⟩ x
  change ‖L y‖ ≤ 1 * ‖J y‖
  have hNorm : ‖L y‖ ^ 2 ≤ ‖J y‖ ^ 2 := calc
    _ = ‖N.inner (L y) (L y)‖ := (N.inner_norm _).symm
    _ = ‖q (M.inner (J y) (J y))‖ := congrArg norm (h y y)
    _ ≤ ‖M.inner (J y) (J y)‖ := hn _
    _ = _ := M.inner_norm _
  rw [one_mul]
  nlinarith [norm_nonneg (L y), norm_nonneg (J y)]

theorem inner_eq_of_dense (F : M.V →L[ℂ] N.V) {q : B → C} (hq : Continuous q)
    (hJ : DenseRange J) (h : ∀ x y, N.inner (F (J x)) (F (J y)) = q (M.inner (J x) (J y)))
    (x y : M.V) : N.inner (F x) (F y) = q (M.inner x y) := by
  have h₁ : Continuous fun z : M.V × M.V => N.inner (F z.1) (F z.2) :=
    N.continuous_pairing.comp ((F.continuous.comp continuous_fst).prodMk (F.continuous.comp continuous_snd))
  have h₂ : Continuous fun z : M.V × M.V => q (M.inner z.1 z.2) := hq.comp M.continuous_pairing
  exact hJ.induction_on₂ (isClosed_eq h₁ h₂) h x y

theorem extendDenseEvaluation_inner {q : B → C} (hq : Continuous q) (hn : ∀ b, ‖q b‖ ≤ ‖b‖)
    (hJ : DenseRange J) (h : ∀ x y, N.inner (L x) (L y) = q (M.inner (J x) (J y))) (x y : M.V) :
    N.inner (extendDenseEvaluation J L x) (extendDenseEvaluation J L y) = q (M.inner x y) := by
  refine inner_eq_of_dense J (extendDenseEvaluation J L) hq hJ ?_ x y
  intro u v
  exact (congrArg₂ N.inner (extendDenseEvaluation_apply J L hn hJ h u)
    (extendDenseEvaluation_apply J L hn hJ h v)).trans (h u v)

omit [StarModule ℂ B] [StarModule ℂ C] in
theorem rightLinear_of_dense_inner (F : M.V →L[ℂ] N.V) (hF : DenseRange F) {q : B → C}
    (hmul : ∀ b d, q (b*d) = q b * q d)
    (h : ∀ x y, N.inner (F x) (F y) = q (M.inner x y)) (x : M.V) (b : B) :
    F (M.right b x) = N.right (q b) (F x) := by
  let v := F (M.right b x) - N.right (q b) (F x)
  have hv : ∀ y, N.inner (F y) v = 0 := by
    intro y
    change N.inner (F y) (F (M.right b x) - N.right (q b) (F x)) = 0
    rw [N.inner_sub_right, N.inner_right, h, h, M.inner_right, hmul, sub_self]
  have hClosed : IsClosed {z : N.V | N.inner z v = 0} :=
    isClosed_eq (N.continuous_inner_left v) continuous_const
  have hZero : N.inner v v = 0 := closure_minimal (by rintro _ ⟨x,rfl⟩; exact hv x) hClosed (hF v)
  have hNorm : ‖v‖ ^ 2 = 0 := (N.inner_norm v).symm.trans (by rw [hZero, norm_zero])
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg v]))

end Bost.Analytic.HilbertModule
