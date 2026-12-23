module

public import Bost.Lafforgue.Poincare.EquivariantTestApprox

@[expose] public section

open Set Filter Topology MeasureTheory ContinuousLinearMap
open scoped ENNReal

namespace Bost.Lafforgue

set_option backward.isDefEq.respectTransparency false

theorem rankSum_approx_dense_range {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {D : Set X} (hD : Dense D) (N : ℕ) (a : Fin N → X) (b : Fin N → X →L[ℂ] ℂ)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ a' : Fin N → X, (∀ i, a' i ∈ D) ∧
      ‖(∑ i,(b i).smulRight (a i))-(∑ i,(b i).smulRight (a' i))‖ < ε := by
  let M := ∑ i,‖b i‖
  let δ := ε/(M+1)
  have hδ : 0 < δ := by dsimp [δ,M]; positivity
  choose a' ha' hdist using fun i : Fin N => Metric.mem_closure_iff.1 (hD (a i)) δ hδ
  refine ⟨a',ha',?_⟩
  refine (opNorm_le_bound _ (by dsimp [M]; positivity : 0 ≤ δ*M) fun x => ?_).trans_lt ?_
  · simp only [sub_apply,sum_apply,smulRight_apply]
    rw [← Finset.sum_sub_distrib]
    calc _ ≤ ∑ i,‖b i x • a i-b i x • a' i‖ := norm_sum_le _ _
      _ ≤ ∑ i,(‖b i‖*‖x‖)*δ := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [← smul_sub,norm_smul]
        exact mul_le_mul ((b i).le_opNorm x) (by simpa only [dist_eq_norm] using (hdist i).le) (norm_nonneg _) (by positivity)
      _ = _ := by
        simp only [mul_assoc,← Finset.sum_mul]
        dsimp [M]
        ring
  · dsimp [δ]
    rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
    nlinarith

theorem rankSum_of_apply_eq {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {N : ℕ} {R : X →L[ℂ] X} {a : Fin N → X} {b : Fin N → X →L[ℂ] ℂ}
    (h : ∀ x, R x = ∑ i,b i x • a i) : R = ∑ i,(b i).smulRight (a i) := by
  apply ContinuousLinearMap.ext
  intro x
  rw [h]
  simp only [sum_apply,smulRight_apply]

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]

namespace Chart

variable (C : Chart V Q)

noncomputable def hatTestRankOp {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
    {N : ℕ} (a b : Fin N → ℂ × (V → Lam V)) (ha : ∀ i,C.IsTestF (a i).2) (hb : ∀ i,C.IsTestF (b i).2) :
    (ℂ × C.wLp s p) →L[ℂ] (ℂ × C.wLp s p) :=
  ∑ i,(C.hatPairCLM (C.hatTest (-s) q (b i) (hb i))).smulRight (C.hatTest s p (a i) (ha i))

theorem hatTestRankOp_apply {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
    {N : ℕ} (a b : Fin N → ℂ × (V → Lam V)) (ha : ∀ i,C.IsTestF (a i).2) (hb : ∀ i,C.IsTestF (b i).2)
    (x : ℂ × C.wLp s p) :
    C.hatTestRankOp (q := q) a b ha hb x =
      ∑ i,C.hatPair (C.hatTest (-s) q (b i) (hb i)) x • C.hatTest s p (a i) (ha i) := by
  simp only [hatTestRankOp,sum_apply,smulRight_apply,C.hatPairCLM_apply]

theorem hatTestRankOp_embed {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
    {N : ℕ} (a b : Fin N → ℂ × (V → Lam V)) (ha : ∀ i,C.IsTestF (a i).2) (hb : ∀ i,C.IsTestF (b i).2)
    (x : ℂ × C.wLp s p) :
    C.hatEmbed s p (C.hatTestRankOp (q := q) a b ha hb x) = C.finRankOp a b (C.hatEmbed s p x) := by
  have he := C.hatRankLin_embed (q := q) a b ha hb (fun _ => 1) x
  rw [C.hatRankLin_apply] at he
  simp only [one_smul] at he
  rw [C.hatTestRankOp_apply]
  exact he

theorem dense_hatTest {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ∞) :
    Dense {x : ℂ × C.wLp s p | ∃ a : ℂ × (V → Lam V), C.IsTestF a.2 ∧ C.hatEmbed s p x = C.ambOf' a} := by
  let D := {f : C.wLp s p | ∃ ω : TForm V,ω.IsTest ∧ (f : C.Amb) = C.ambOf (C.frmT ω)}
  have hd : Dense ((Set.univ : Set ℂ) ×ˢ D) := dense_univ.prod (C.dense_test (s := s) (p := p) hpt)
  apply hd.mono
  rintro x ⟨_,ω,hω,hx⟩
  exact ⟨(x.1,C.frmT ω),⟨ω,hω,rfl⟩,Prod.ext rfl hx⟩

theorem rankSum_approx_hatTest {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
    (hp1 : 1 < p) (hpt : p ≠ ∞) (hqt : q ≠ ∞)
    (T : (ℂ × C.wLp s p) →L[ℂ] (ℂ × C.wLp s p)) (hT : IsRankSum T) (ε : ℝ) (hε : 0 < ε) :
    ∃ (N : ℕ) (a b : Fin N → ℂ × (V → Lam V)) (ha : ∀ i,C.IsTestF (a i).2) (hb : ∀ i,C.IsTestF (b i).2),
      ‖T-C.hatTestRankOp (q := q) a b ha hb‖ < ε := by
  obtain ⟨R,⟨N,a,b,hb,hRp⟩,hR⟩ := IsRankSum.approx_with_dense_functionals
    (C.hatLiftScalar_testDual_dense (s := s) (p := p) (q := q) hp1 hpt hqt) hT (ε/2) (half_pos hε)
  obtain ⟨a',ha',hA⟩ := rankSum_approx_dense_range (C.dense_hatTest hpt) N a b (ε/2) (half_pos hε)
  choose a'' haT haE using ha'
  choose y b' hbT hbE hbP using hb
  let b'' := fun i => ((y i).1,b' i)
  let A := C.hatTestRankOp (s := s) (p := p) (q := q) a'' b'' haT hbT
  have he : A = ∑ i,(b i).smulRight (a' i) := by
    apply ContinuousLinearMap.ext
    intro x
    rw [C.hatTestRankOp_apply,sum_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [smulRight_apply,hbP]
    have hai : a' i = C.hatTest s p (a'' i) (haT i) := (C.hatEmbed_injective s p) ((haE i).trans (C.hatTest_embed s p (a'' i) (haT i)).symm)
    have hbi : y i = C.hatTest (-s) q (b'' i) (hbT i) := Prod.ext rfl (Subtype.ext (hbE i))
    rw [hai,hbi]
  have hR' : R = ∑ i,(b i).smulRight (a i) := rankSum_of_apply_eq hRp
  refine ⟨N,a'',b'',haT,hbT,?_⟩
  change ‖T-A‖ < ε
  calc _ = ‖(T-R)+(R-A)‖ := by congr 1; abel
    _ ≤ ‖T-R‖+‖R-A‖ := norm_add_le _ _
    _ < ε := by rw [← hR',← he] at hA; linarith

end Chart

end Bost.Lafforgue
