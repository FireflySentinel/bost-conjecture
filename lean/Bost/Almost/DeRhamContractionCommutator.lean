module

public import Bost.Almost.DeRhamContractionShift

@[expose] public noncomputable section

open Set Filter Topology MeasureTheory ContinuousLinearMap
open scoped ENNReal

namespace Bost.Lafforgue

theorem conjugation_error_bound {R : Type*} [NormedRing R] {F : Type*} [FunLike F R R]
    [RingHomClass F R R] (φ : F) {c : ℝ} (hc : 0≤c) (hφ : ∀ A, ‖φ A‖≤c*‖A‖)
    (j B P j' B' P' : R) {ε M : ℝ}
    (hj : ‖j-j'‖≤ε) (hB : ‖B-B'‖≤ε) (hP : ‖P-P'‖≤ε)
    (hj₀ : ‖j‖≤M) (hB₀ : ‖B‖≤M) (hj₁ : ‖j'‖≤M) (hB₁ : ‖B'‖≤M) :
    ‖(φ j-j)-(φ j'-j')‖≤(c+1)*ε ∧
      ‖((j*B+P+B*j)-φ (j*B+P+B*j))-((j'*B'+P'+B'*j')-φ (j'*B'+P'+B'*j'))‖≤
        (c+1)*((4*M+1)*ε) := by
  have hε := (norm_nonneg _).trans hj
  have hM := (norm_nonneg _).trans hj₀
  have hsub (A A' : R) {δ : ℝ} (h : ‖A-A'‖≤δ) :
      ‖(φ A-A)-(φ A'-A')‖≤(c+1)*δ := by
    have he : (φ A-A)-(φ A'-A')=φ (A-A')-(A-A') := by rw [map_sub]; abel
    rw [he]
    calc
      _ ≤ ‖φ (A-A')‖+‖A-A'‖ := norm_sub_le _ _
      _ ≤ c*δ+δ := add_le_add ((hφ _).trans (mul_le_mul_of_nonneg_left h hc)) h
      _ = _ := by ring
  have hmul (A C₀ A' C₀' : R) (hA : ‖A-A'‖≤ε) (hC₀ : ‖C₀-C₀'‖≤ε)
      (hAn : ‖A‖≤M) (hC₀n : ‖C₀'‖≤M) : ‖A*C₀-A'*C₀'‖≤2*M*ε := by
    have he : A*C₀-A'*C₀'=A*(C₀-C₀')+(A-A')*C₀' := by noncomm_ring
    rw [he]
    calc
      _ ≤ ‖A*(C₀-C₀')‖+‖(A-A')*C₀'‖ := norm_add_le _ _
      _ ≤ ‖A‖*‖C₀-C₀'‖+‖A-A'‖*‖C₀'‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ ≤ M*ε+ε*M := add_le_add (mul_le_mul hAn hC₀ (norm_nonneg _) hM)
        (mul_le_mul hA hC₀n (norm_nonneg _) hε)
      _ = _ := by ring
  have hH : ‖(j*B+P+B*j)-(j'*B'+P'+B'*j')‖≤(4*M+1)*ε := by
    have he : (j*B+P+B*j)-(j'*B'+P'+B'*j')=(j*B-j'*B')+(P-P')+(B*j-B'*j') := by abel
    rw [he]
    exact ((norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add (hmul j B j' B' hj hB hj₀ hB₁) hP))
      (hmul B j B' j' hB hj hB₀ hj₁))).trans_eq (by ring)
  refine ⟨hsub j j' hj,?_⟩
  have he (H H' : R) : (H-φ H)-(H'-φ H')=-((φ H-H)-(φ H'-H')) := by abel
  rw [he,norm_neg]
  exact hsub _ _ hH

theorem conj_commutator_eq {R F : Type*} [Ring R] [FunLike F R R] [RingHomClass F R R]
    (φ : F) (j B P : R) :
    (j*B-φ j*φ B)+(P-φ P)+(B*j-φ B*φ j)=(j*B+P+B*j)-φ (j*B+P+B*j) := by
  simp only [map_add,map_mul]
  abel

theorem map_commutator_eq {R S F : Type*} [Ring R] [Ring S] [FunLike F R R] [RingHomClass F R R]
    (φ : F) (Θ : R → S) (hm : ∀ x y, Θ (x*y)=Θ x*Θ y) (ha : ∀ x y, Θ (x+y)=Θ x+Θ y)
    (hs : ∀ x y, Θ (x-y)=Θ x-Θ y) (j P B : R) (J' P' B' Jg Pg Bg : S)
    (hJ : J'=Θ j) (hP : P'=Θ P) (hB : B'=Θ B) (hJg : Jg=Θ (φ j)) (hPg : Pg=Θ (φ P))
    (hBg : Bg=Θ (φ B)) :
    (J'*B'-Jg*Bg)+(P'-Pg)+(B'*J'-Bg*Jg)=Θ ((j*B+P+B*j)-φ (j*B+P+B*j)) := by
  subst hJ hP hB hJg hPg hBg
  rw [← conj_commutator_eq φ j B P]
  simp only [ha,hs,hm]

end Bost.Lafforgue

namespace Bost.Lafforgue.Chart

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]
    (C : Chart V Q) {t : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

local notation "Y" => C.wLp t p

theorem contractionGroupModel_error (g : Q) (j B P j' B' P' : Y →L[ℂ] Y) {ε M : ℝ}
    (hj : ‖j-j'‖≤ε) (hB : ‖B-B'‖≤ε) (hP : ‖P-P'‖≤ε)
    (hj₀ : ‖j‖≤M) (hB₀ : ‖B‖≤M) (hj₁ : ‖j'‖≤M) (hB₁ : ‖B'‖≤M) :
    let φ := C.chartConjugation (s := t) (p := p) g
    let lam := Real.exp (2*|t| * C.orbitLength g)+1
    let H := j*B+P+B*j
    let H' := j'*B'+P'+B'*j'
    ‖(φ j-j)-(φ j'-j')‖≤lam*ε ∧ ‖(H-φ H)-(H'-φ H')‖≤lam*((4*M+1)*ε) := by
  exact conjugation_error_bound (C.chartConjugation (s := t) (p := p) g) (Real.exp_pos _).le
    (C.chartConjugation_norm_le g) j B P j' B' P' hj hB hP hj₀ hB₀ hj₁ hB₁

end Bost.Lafforgue.Chart
