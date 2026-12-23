module

public import Bost.Lafforgue.Poincare.EquivariantRegularizerFull
public import Bost.Lafforgue.Poincare.TransposeActions

@[expose] public section

open Set Filter Topology MeasureTheory ContinuousLinearMap
open scoped ENNReal

namespace Bost.Lafforgue

set_option backward.isDefEq.respectTransparency false

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]

namespace Chart

variable (C : Chart V Q)

theorem hatLiftScalar_output_test {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ∞)
    {m : V → ℝ} (hm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) m) (hmc : HasCompactSupport m)
    (φ : ContDiffBump (0:V)) (P : C.wLp s p →L[ℂ] C.wLp s p)
    (hP : ∀ f, ((P f : C.Amb) : V → Lam V) =ᵐ[C.vol] C.cutConvRaw m φ (f : C.Amb))
    (x : ℂ × C.wLp s p) :
    ∃ a : ℂ × (V → Lam V), C.IsTestF a.2 ∧ C.hatEmbed s p (C.hatLiftScalar P x) = C.ambOf' a := by
  let u := C.cutConvRaw m φ (x.2 : C.Amb)
  have hf := C.locallyIntegrable_of_memLp_wt Fact.out hpt x.2.2
  have hu := C.cutConvRaw_isTest hm hmc φ hf
  refine ⟨(x.1,u),hu,Prod.ext rfl ?_⟩
  exact AEEqFun.ext ((hP x.2).trans (C.pt_coe_ambOf (C.cutConvRaw_continuous hm.continuous φ hf).aestronglyMeasurable).symm)

theorem hatLiftScalar_input_test {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
    (hp1 : 1 < p) (hpt : p ≠ ∞) {m : V → ℝ} (hm : Continuous m)
    {R : ℝ} (hm0 : ∀ x, R < ‖x‖ → m x = 0)
    (φ : ContDiffBump (0:V)) (P : C.wLp s p →L[ℂ] C.wLp s p)
    (hP : ∀ f, ((P f : C.Amb) : V → Lam V) =ᵐ[C.vol] C.cutConvRaw m φ (f : C.Amb))
    (ℓ : (ℂ × C.wLp s p) →L[ℂ] ℂ)
    (hTestRep : ∃ (y : ℂ × C.wLp (-s) q) (b : V → Lam V), C.IsTestF b ∧ (y.2 : C.Amb) = C.ambOf b ∧
      ∀ x, ℓ x = C.hatPair y x) :
    ∃ b : ℂ × (V → Lam V), C.IsTestF b.2 ∧
      ∀ x : ℂ × C.wLp s p, ℓ (C.hatLiftScalar P x) = C.pairHat (C.ambOf' b) (C.hatEmbed s p x) := by
  obtain ⟨y,b,hb,hy,hℓ⟩ := hTestRep
  obtain ⟨y',hy',hy1,hy2,hyT⟩ := C.cutConvTranspose_test hp1 hpt hm hm0 φ P hP y hb hy
  refine ⟨(y'.1,C.cutConvDualRaw m φ b),hyT,fun x => ?_⟩
  rw [hℓ,← C.hatTranspose_pair hp1 hpt,← hy']
  change y'.1*x.1 + _ = _
  unfold pairHat pairing ambOf'
  rw [← hy2]
  rfl

theorem hatLiftScalar_testDual_dense {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
    (hp1 : 1 < p) (hpt : p ≠ ∞) (hqt : q ≠ ∞) :
    Dense {ℓ : (ℂ × C.wLp s p) →L[ℂ] ℂ | ∃ (y : ℂ × C.wLp (-s) q) (b : V → Lam V),
      C.IsTestF b ∧ (y.2 : C.Amb) = C.ambOf b ∧ ∀ x, ℓ x = C.hatPair y x} := by
  intro ℓ
  obtain ⟨y,hy⟩ := C.exists_hatDualRep (q := q) hp1 hpt ℓ
  apply Metric.mem_closure_iff.2
  intro ε hε
  obtain ⟨z,⟨ω,hω,hz⟩,hzy⟩ := Metric.mem_closure_iff.1 ((C.dense_test (s := -s) hqt) y.2) (ε/2) (half_pos hε)
  let v : ℂ × C.wLp (-s) q := (y.1,z)
  let ℓ' := C.hatPairCLM (p := p) (q := q) v
  refine ⟨ℓ',⟨v,C.frmT ω,⟨ω,hω,rfl⟩,hz,fun x => rfl⟩,?_⟩
  rw [dist_eq_norm]
  refine (opNorm_le_bound _ (by positivity : 0 ≤ 2*‖y-v‖) fun x => ?_).trans_lt ?_
  · rw [sub_apply,hy,C.hatPairCLM_apply,← C.hatPair_sub_left]
    exact C.norm_hatPair_le _ _
  · change 2*max ‖y.1-y.1‖ ‖y.2-z‖ < ε
    rw [sub_self,norm_zero,max_eq_right (norm_nonneg _)]
    rw [dist_eq_norm] at hzy
    linarith

theorem IsRankSum.approx_with_dense_functionals {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {D : Set (X →L[ℂ] ℂ)} (hD : Dense D) {T : X →L[ℂ] X} (hT : IsRankSum T) (ε : ℝ) (hε : 0 < ε) :
    ∃ R : X →L[ℂ] X, (∃ (N : ℕ) (a : Fin N → X) (b : Fin N → X →L[ℂ] ℂ),
      (∀ i, b i ∈ D) ∧ ∀ x, R x = ∑ i,b i x • a i) ∧ ‖T-R‖ < ε := by
  obtain ⟨N,a,b,h⟩ := hT
  let M := ∑ i, ‖a i‖
  let δ := ε/(M+1)
  have hδ : 0 < δ := by dsimp [δ,M]; positivity
  choose b' hb' he using fun i : Fin N => Metric.mem_closure_iff.1 (hD (b i)) δ hδ
  let R := ∑ i, (b' i).smulRight (a i)
  refine ⟨R,⟨N,a,b',hb',fun x => by simp [R,sum_apply]⟩,?_⟩
  have he' (i : Fin N) : ‖b i-b' i‖ < δ := by simpa only [dist_eq_norm] using he i
  refine (opNorm_le_bound _ (by positivity : 0 ≤ δ*M) fun x => ?_).trans_lt ?_
  · rw [sub_apply,h]
    have hR : R x = ∑ i,b' i x • a i := by simp [R,sum_apply]
    rw [hR,← Finset.sum_sub_distrib]
    calc _ ≤ ∑ i, ‖b i x • a i-b' i x • a i‖ := norm_sum_le _ _
      _ ≤ ∑ i, δ*‖x‖*‖a i‖ := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [← sub_smul,norm_smul]
        exact mul_le_mul_of_nonneg_right (((b i-b' i).le_opNorm x).trans
          (mul_le_mul_of_nonneg_right (he' i).le (norm_nonneg _))) (norm_nonneg _)
      _ = _ := by dsimp [M]; rw [← Finset.mul_sum]; ring
  · dsimp [δ]
    rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
    nlinarith

theorem compactAnticommutator_testApprox {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.region s p)
    (S B : (ℂ × C.wLp s p) →L[ℂ] (ℂ × C.wLp s p))
    (hS : AnticommutatorOn (C.Ehat s p) S B) (hSc : IsCompactOperator S) (hBc : IsCompactOperator B)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (N : ℕ) (a b : Fin N → ℂ × (V → Lam V)) (F E : (ℂ × C.wLp s p) →L[ℂ] (ℂ × C.wLp s p)),
      (∀ i, C.IsTestF (a i).2 ∧ C.IsTestF (b i).2) ∧
      (∀ x, C.hatEmbed s p (F x) = C.finRankOp a b (C.hatEmbed s p x)) ∧
      ‖S-F‖ ≤ ε ∧ ‖E‖ ≤ ε ∧ AnticommutatorOn (C.Ehat s p) (S-F) E := by
  let q : ℝ≥0∞ := (1-p⁻¹)⁻¹
  let : p.HolderConjugate q := ENNReal.HolderConjugate.inv_one_sub_inv' Fact.out
  let : Fact (1 ≤ q) := ⟨by dsimp [q]; simp⟩
  have hqt : q ≠ ∞ := ((ENNReal.HolderConjugate.lt_top_iff_one_lt q p).2 hz.1).ne
  obtain ⟨P,W,φ,A,B',hP,hW,hφ,hφ1,hco,hG,hstrong⟩ := C.exists_cutConv_regularizer_sequence hz
  let Q := fun n => C.hatLiftScalar (P n)
  let C' := fun n => C.hatConvGraphDefect hz (P n) (W n)
  choose L hL hR using fun n : ℕ => C.cutConv_graph_regularizer_hasDeriv hz (show 0 < (n:ℝ)+1 by positivity)
    (φ n) (P n) (W n) (hco n) (hG n)
  have hQnorm (n : ℕ) : ‖Q n‖ ≤ max 1 A := (C.norm_hatLiftScalar_le (P n)).trans (max_le_max le_rfl (hP n))
  have hQ := C.hatLiftScalar_sequence_strong P hstrong
  have hD := C.cutConvDualMap_sequence_strong (q := q) hz.1 hz.2.1 hqt P φ hφ hφ1 hQnorm hco
  have hC := C.hatConvGraphDefect_sequence_tendsto hz P W hW hstrong
  have hRank (n : ℕ) (δ : ℝ) (hδ : 0 < δ) :
      ∃ R : (ℂ × C.wLp s p) →L[ℂ] (ℂ × C.wLp s p), IsRankSum R ∧ ‖Q n-R‖ < δ := by
    apply C.hatLiftScalar_rankSum_approx (P n) _ δ hδ
    intro η hη
    exact C.cutConvOp_rankSum_approx hz (GraphCutoff.contDiff_cut _).continuous (show 0 < 2*((n:ℝ)+1) by positivity)
      (fun x hx => GraphCutoff.cut_eq_zero (by positivity) hx.le) (φ n) (P n) (hco n) η hη
  let D := {ℓ : (ℂ × C.wLp s p) →L[ℂ] ℂ | ∃ (y : ℂ × C.wLp (-s) q) (b : V → Lam V),
    C.IsTestF b ∧ (y.2 : C.Amb) = C.ambOf b ∧ ∀ x, ℓ x = C.hatPair y x}
  have hDense : Dense D := C.hatLiftScalar_testDual_dense hz.1 hz.2.1 hqt
  let Fprop := fun R : (ℂ × C.wLp s p) →L[ℂ] (ℂ × C.wLp s p) =>
    ∃ (N : ℕ) (a : Fin N → ℂ × C.wLp s p) (b : Fin N → (ℂ × C.wLp s p) →L[ℂ] ℂ),
      (∀ i, b i ∈ D) ∧ ∀ x, R x = ∑ i,b i x • a i
  have hApprox (δ : ℝ) (hδ : 0 < δ) : ∃ R, Fprop R ∧ ‖S-R‖ < δ := by
    obtain ⟨R,hR',hErr⟩ := compact_rankSum_approx S hSc Q (.of_forall hQnorm) hQ hRank (δ/2) (half_pos hδ)
    obtain ⟨R',hR'',hErr'⟩ := IsRankSum.approx_with_dense_functionals hDense hR' (δ/2) (half_pos hδ)
    refine ⟨R',hR'',?_⟩
    calc _ = ‖(S-R)+(R-R')‖ := by congr 1; abel
      _ ≤ ‖S-R‖+‖R-R'‖ := norm_add_le _ _
      _ < δ := by linarith
  obtain ⟨n,R,E,hRp,hSn,hEn,hA⟩ := hS.exists_regularized_approx hSc hBc Q C' L hQnorm hQ hD hC hL hR Fprop hApprox ε hε
  obtain ⟨N,a,b,hab,hRp'⟩ := hRp
  let m := GraphCutoff.cut (V := V) ((n:ℝ)+1)
  have hm := GraphCutoff.contDiff_cut (V := V) ((n:ℝ)+1)
  have hmC : HasCompactSupport m := GraphCutoff.hasCompactSupport_cut (by positivity)
  choose a' haT haE using fun i : Fin N => C.hatLiftScalar_output_test hz.2.1 hm hmC (φ n) (P n) (hco n) (a i)
  choose b' hbT hbE using fun i : Fin N => C.hatLiftScalar_input_test hz.1 hz.2.1 hm.continuous
    (fun x hx => GraphCutoff.cut_eq_zero (by positivity) hx.le) (φ n) (P n) (hco n) (b i) (hab i)
  refine ⟨N,a',b',Q n |>.comp (R.comp (Q n)),E,fun i => ⟨haT i,hbT i⟩,?_ ,hSn,hEn,hA⟩
  intro x
  change C.hatEmbed s p ((Q n) (R ((Q n) x))) = _
  rw [hRp',map_sum,map_sum]
  have hpair (i : Fin N) : C.pairHat (C.ambOf' (b' i)) (C.hatEmbed s p x) =
      (b' i).1 * (C.hatEmbed s p x).1+C.pairing (b' i).2 (C.hatEmbed s p x).2 := by
    unfold pairHat ambOf' pairing
    congr 1
    apply integral_congr_ae
    exact (C.pt_coe_ambOf (C.testF_aesm (hbT i))).mono fun z hz => congrArg (fun v : Lam V => Lam.bil V v ((x.2 : C.Amb) z)) hz
  simp only [map_smul]
  apply Prod.ext
  · rw [Prod.fst_sum]
    simp only [Prod.smul_fst,smul_eq_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [hbE i x]
    rw [haE i,hpair i]
    rfl
  · rw [Prod.snd_sum]
    simp only [Prod.smul_snd]
    apply Finset.sum_congr rfl
    intro i _
    rw [hbE i x]
    exact congrArg₂ (fun (c : ℂ) (v : C.Amb) => c • v) (hpair i) (congrArg Prod.snd (haE i))


end Chart

end Bost.Lafforgue
