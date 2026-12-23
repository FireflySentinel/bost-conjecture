module

public import Bost.LocallyCompact.RegularRepresentation
public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
public import Mathlib.Analysis.CStarAlgebra.CStarMatrix

@[expose] public section

noncomputable section
open Set MeasureTheory
open scoped ENNReal InnerProductSpace

namespace Bost.LocallyCompact

variable {G H : Type*} [MeasurableSpace G] (μ : Measure G)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]

local notation "V" => HaarL2 (H := H) μ

theorem dense_haarIndicatorSpan :
    Dense (Submodule.span ℂ {x : V | ∃ (S : Set G) (hS : MeasurableSet S) (hfinite : μ S ≠ ∞) (v : H),
      indicatorConstLp 2 hS hfinite v = x} : Set V) := by
  let X : Submodule ℂ V := Submodule.span ℂ {x : V |
    ∃ (S : Set G) (hS : MeasurableSet S) (hfinite : μ S ≠ ∞) (v : H), indicatorConstLp 2 hS hfinite v = x}
  intro x
  change x ∈ X.topologicalClosure
  refine Lp.induction ENNReal.ofNat_ne_top (fun v => v ∈ X.topologicalClosure) ?_ ?_
    X.isClosed_topologicalClosure x
  · intro v S hS hμ
    exact X.le_topologicalClosure (Submodule.subset_span ⟨S,hS,hμ.ne,v,rfl⟩)
  · intro v w _ _ _ hv hw
    exact X.topologicalClosure.add_mem hv hw

theorem opNorm_le_of_inner_on_dense {S : Set V} (hS : Dense S) (T : V →L[ℂ] V)
    {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x ∈ S, ∀ y ∈ S, ‖⟪T x,y⟫_ℂ‖ ≤ C * ‖x‖ * ‖y‖) : ‖T‖ ≤ C := by
  have hall (x y : V) : ‖⟪T x,y⟫_ℂ‖ ≤ C * ‖x‖ * ‖y‖ := by
    have hclosed : IsClosed {z : V × V | ‖⟪T z.1,z.2⟫_ℂ‖ ≤ C * ‖z.1‖ * ‖z.2‖} :=
      isClosed_le (((T.continuous).comp continuous_fst).inner continuous_snd).norm
        ((continuous_const.mul continuous_fst.norm).mul continuous_snd.norm)
    exact closure_minimal (fun z hz => h z.1 hz.1 z.2 hz.2) hclosed (hS.prod hS (x,y))
  apply ContinuousLinearMap.opNorm_le_bound T hC
  intro x
  by_cases hx : ‖T x‖ = 0
  · rw [hx]
    positivity
  · have hbound := hall x (T x)
    rw [inner_self_eq_norm_sq_to_K,norm_pow] at hbound
    change ‖(‖T x‖ : ℂ)‖ ^ 2 ≤ C * ‖x‖ * ‖T x‖ at hbound
    rw [Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),pow_two] at hbound
    exact le_of_mul_le_mul_right hbound (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hx))

theorem inner_sum_haarIndicators {I : Type*} [Fintype I] [CompleteSpace H] [NormedSpace ℝ H]
    (S : I → Set G) (hS : ∀ i, MeasurableSet (S i)) (hfin : ∀ i, μ (S i) ≠ ∞)
    (hdisj : Pairwise fun i j => Disjoint (S i) (S j)) (x y : I → H) :
    ⟪(∑ i, indicatorConstLp 2 (hS i) (hfin i) (x i) : V),
      ∑ j, indicatorConstLp 2 (hS j) (hfin j) (y j)⟫_ℂ =
      ∑ i, μ.real (S i) • ⟪x i,y i⟫_ℂ := by
  classical
  rw [sum_inner]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [inner_sum]
  simp_rw [L2.inner_indicatorConstLp_indicatorConstLp]
  rw [Finset.sum_eq_single i,inter_self]
  · intro j _ hji
    rw [(Set.disjoint_iff_inter_eq_empty.mp (hdisj (Ne.symm hji))), measureReal_empty, zero_smul]
  · simp

theorem norm_faithfulCoefficientMatrix {I A B : Type*} [Fintype I] [DecidableEq I]
    [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (φ : A →⋆ₙₐ[ℂ] B) (hφ : Function.Injective φ) (M : CStarMatrix I I A) :
    ‖CStarMatrix.mapₙₐ φ M‖ = ‖M‖ := by
  apply NonUnitalStarAlgHom.norm_map
  intro X Y h
  apply CStarMatrix.ext
  intro i j
  apply hφ
  exact congrArg (fun N : CStarMatrix I I B => N i j) h

end Bost.LocallyCompact
