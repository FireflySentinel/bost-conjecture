module

public import Bost.Amenable.HigsonKasparovAffineFunctor
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Bost.Analytic.C0OpenClosed

@[expose] public noncomputable section

open Set Filter Topology Metric
open scoped ZeroAtInfty

namespace Bost.Amenable.HigsonKasparov

def LocallyUniformCauchy {X B : Type*} [TopologicalSpace X] [NormedAddCommGroup B] (f : ℕ → X → B) : Prop :=
  ∀ K : Set X, IsCompact K → ∀ ε > 0, ∃ N : ℕ, ∀ i ≥ N, ∀ j ≥ N, ∀ x ∈ K, ‖f i x-f j x‖ < ε

theorem locallyUniformCauchy_comp {X Y B : Type*} [TopologicalSpace X] [TopologicalSpace Y] [NormedAddCommGroup B]
    {f : ℕ → Y → B} (hf : LocallyUniformCauchy f) (g : X → Y) (hg : Continuous g) :
    LocallyUniformCauchy (fun n x => f n (g x)) := by
  intro K hK ε hε
  obtain ⟨N,hN⟩ := hf (g '' K) (hK.image hg) ε hε
  exact ⟨N,fun i hi j hj x hx => hN i hi j hj _ (mem_image_of_mem g hx)⟩

theorem locallyUniformCauchy_spectral {X Y U V : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [CStarAlgebra U] [CStarAlgebra V] (ev : X → (U×U) →⋆ₐ[ℂ] V)
    {f : ℕ → Y → U} (hf : LocallyUniformCauchy f)
    (p q : X → Y) (hp : Continuous p) (hq : Continuous q) :
    LocallyUniformCauchy (fun n x => ev x (f n (p x),f n (q x))) := by
  intro K hK ε hε
  obtain ⟨N,hN⟩ := hf (p '' K ∪ q '' K) ((hK.image hp).union (hK.image hq)) ε hε
  refine ⟨N,fun i hi j hj x hx => ?_⟩
  rw [← map_sub]
  refine (NonUnitalStarAlgHom.norm_apply_le (ev x).toNonUnitalStarAlgHom _).trans_lt ?_
  change max ‖f i (p x)-f j (p x)‖ ‖f i (q x)-f j (q x)‖ < ε
  exact max_lt (hN i hi j hj _ (Or.inl (mem_image_of_mem p hx))) (hN i hi j hj _ (Or.inr (mem_image_of_mem q hx)))

theorem locallyUniformCauchy_bottFunction {f : ℕ → C₀(ℝ,ℂ)}
    (hf : LocallyUniformCauchy (fun n x => f n x)) (m : ℕ) :
    LocallyUniformCauchy (fun (n : ℕ) (x : StageSpace m) => bottFunction (f n) x) :=
  locallyUniformCauchy_spectral bottSpectralEval hf bottRadius (fun x => -bottRadius x)
    (continuous_bottRadius m) (continuous_bottRadius m).neg

theorem locallyUniformCauchy_stageTransition {m n : ℕ} {f : ℕ → Stage m}
    (hf : LocallyUniformCauchy (fun n x => f n x)) :
    LocallyUniformCauchy (fun j x => stageTransition m n (f j) x) := by
  have hs := locallyUniformCauchy_spectral (splitSpectralEval (m:=m) (n:=n)) hf
    splitPositive splitNegative (continuous_splitPositive m n) (continuous_splitNegative m n)
  have hc := locallyUniformCauchy_comp hs (splitStageCoordinates m n) (splitStageCoordinates m n).continuous
  intro K hK ε hε
  obtain ⟨N,hN⟩ := hc K hK ε hε
  refine ⟨N,fun i hi j hj x hx => ?_⟩
  change ‖splitSpinHom m n (splitSpectralEval (splitStageCoordinates m n x)
    (f i (splitPositive (splitStageCoordinates m n x)),f i (splitNegative (splitStageCoordinates m n x))))-
    splitSpinHom m n (splitSpectralEval (splitStageCoordinates m n x)
    (f j (splitPositive (splitStageCoordinates m n x)),f j (splitNegative (splitStageCoordinates m n x))))‖ < ε
  rw [← map_sub]
  exact (NonUnitalStarAlgHom.norm_apply_le (splitSpinHom m n).toNonUnitalStarAlgHom _).trans_lt (hN i hi j hj x hx)

theorem locallyUniformCauchy_stageAffineFunction {m : ℕ} {f : ℕ → Stage m}
    (hf : LocallyUniformCauchy (fun n x => f n x)) (u : RealVec m ≃ₗᵢ[ℝ] RealVec m) (b : RealVec m) :
    LocallyUniformCauchy (fun n x => stageAffineFunction u b (f n) x) := by
  have hc := locallyUniformCauchy_comp hf (stageAffineHomeo u b).symm (stageAffineHomeo u b).symm.continuous
  intro K hK ε hε
  obtain ⟨N,hN⟩ := hc K hK ε hε
  refine ⟨N,fun i hi j hj x hx => ?_⟩
  change ‖stageFiberAction u (f i ((stageAffineHomeo u b).symm x))-
    stageFiberAction u (f j ((stageAffineHomeo u b).symm x))‖ < ε
  rw [← map_sub]
  exact (NonUnitalStarAlgHom.norm_apply_le (stageFiberAction u).toNonUnitalStarAlgHom _).trans_lt (hN i hi j hj x hx)

theorem locallyUniformCauchy_stageOfAffineIso {m n : ℕ} {f : ℕ → Stage m}
    (hf : LocallyUniformCauchy (fun j x => f j x)) (e : RealVec m ≃ᵃⁱ[ℝ] RealVec n) :
    LocallyUniformCauchy (fun j x => stageOfAffineIso e (f j) x) := by
  have he := dim_eq_of_affineIso e
  subst n
  simp only [stageOfAffineIso_same]
  exact locallyUniformCauchy_stageAffineFunction hf e.linearIsometryEquiv (e 0)

theorem locallyUniformCauchy_affineTransition {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {P Q : FiniteAffineStage H} (h : P ≤ Q) {f : ℕ → finiteAffineAlg P}
    (hf : LocallyUniformCauchy (fun j x => f j x)) :
    LocallyUniformCauchy (fun j x => finiteAffineTransition h (f j) x) :=
  locallyUniformCauchy_stageOfAffineIso (locallyUniformCauchy_stageTransition hf)
    ((finiteAffineAdaptedChart H P Q h).trans (finiteAffineChart H Q).symm)

theorem cauchySeq_mul_stage_of_locallyUniform {m : ℕ} {f : ℕ → Stage m}
    (hf : LocallyUniformCauchy (fun j x => f j x)) (C : ℝ) (hC : 0 ≤ C) (hb : ∀ n, ‖f n‖ ≤ C)
    (a : Stage m) : CauchySeq (fun n => f n*a) := by
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  let K := {x : StageSpace m | ε/(8*(C+1)) ≤ ‖a x‖}
  have hK : IsCompact K := Bost.Analytic.isCompact_c0_superlevel a (by positivity)
  obtain ⟨N,hN⟩ := hf K hK (ε/(4*(‖a‖+1))) (by positivity)
  refine ⟨N,fun i hi j hj => ?_⟩
  rw [dist_eq_norm (f i*a) (f j*a)]
  apply lt_of_le_of_lt _ (half_lt_self hε)
  apply (BoundedContinuousFunction.norm_le (half_pos hε).le).mpr
  intro x
  change ‖f i x*a x-f j x*a x‖ ≤ ε/2
  rw [← sub_mul]
  apply (norm_mul_le _ _).trans
  by_cases hx : x ∈ K
  · have h₁ := hN i hi j hj x hx
    have h₂ : ‖a x‖ ≤ ‖a‖ := a.toBCF.norm_coe_le_norm x
    have h₃ := mul_le_mul h₁.le h₂ (norm_nonneg _) (by positivity : 0 ≤ ε/(4*(‖a‖+1)))
    refine h₃.trans ?_
    have hA : 0 < ‖a‖+1 := by positivity
    rw [div_mul_eq_mul_div]
    exact (div_le_iff₀ (by positivity : 0 < 4*(‖a‖+1))).mpr (by nlinarith [mul_nonneg hε.le (norm_nonneg a)])
  · have h₁ : ‖f i x-f j x‖ ≤ 2*C := by
      have hni : ‖f i x‖ ≤ C := ((f i).toBCF.norm_coe_le_norm x).trans (hb i)
      have hnj : ‖f j x‖ ≤ C := ((f j).toBCF.norm_coe_le_norm x).trans (hb j)
      linarith [norm_sub_le (f i x) (f j x)]
    have h₂ : ‖a x‖ < ε/(8*(C+1)) := lt_of_not_ge hx
    refine (mul_le_mul h₁ h₂.le (norm_nonneg _) (by positivity)).trans ?_
    rw [← mul_div_assoc]
    exact (div_le_iff₀ (by positivity : 0 < 8*(C+1))).mpr (by nlinarith [mul_nonneg hε.le hC])

theorem cauchySeq_stage_mul_of_locallyUniform {m : ℕ} {f : ℕ → Stage m}
    (hf : LocallyUniformCauchy (fun j x => f j x)) (C : ℝ) (hC : 0 ≤ C) (hb : ∀ n, ‖f n‖ ≤ C)
    (a : Stage m) : CauchySeq (fun n => a*f n) := by
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  let K := {x : StageSpace m | ε/(8*(C+1)) ≤ ‖a x‖}
  have hK : IsCompact K := Bost.Analytic.isCompact_c0_superlevel a (by positivity)
  obtain ⟨N,hN⟩ := hf K hK (ε/(4*(‖a‖+1))) (by positivity)
  refine ⟨N,fun i hi j hj => ?_⟩
  rw [dist_eq_norm (a*f i) (a*f j)]
  apply lt_of_le_of_lt _ (half_lt_self hε)
  apply (BoundedContinuousFunction.norm_le (half_pos hε).le).mpr
  intro x
  change ‖a x*f i x-a x*f j x‖ ≤ ε/2
  rw [← mul_sub]
  apply (norm_mul_le _ _).trans
  by_cases hx : x ∈ K
  · have h₁ := hN i hi j hj x hx
    have h₂ : ‖a x‖ ≤ ‖a‖ := a.toBCF.norm_coe_le_norm x
    have h₃ := mul_le_mul h₂ h₁.le (norm_nonneg _) (norm_nonneg a)
    refine h₃.trans ?_
    have hA : 0 < ‖a‖+1 := by positivity
    rw [← mul_div_assoc]
    exact (div_le_iff₀ (by positivity : 0 < 4*(‖a‖+1))).mpr (by nlinarith [mul_nonneg hε.le (norm_nonneg a)])
  · have h₁ : ‖f i x-f j x‖ ≤ 2*C := by
      have hni : ‖f i x‖ ≤ C := ((f i).toBCF.norm_coe_le_norm x).trans (hb i)
      have hnj : ‖f j x‖ ≤ C := ((f j).toBCF.norm_coe_le_norm x).trans (hb j)
      linarith [norm_sub_le (f i x) (f j x)]
    have h₂ : ‖a x‖ < ε/(8*(C+1)) := lt_of_not_ge hx
    refine (mul_le_mul h₂.le h₁ (norm_nonneg _) (by positivity)).trans ?_
    rw [div_mul_eq_mul_div]
    exact (div_le_iff₀ (by positivity : 0 < 8*(C+1))).mpr (by nlinarith [mul_nonneg hε.le hC])

end Bost.Amenable.HigsonKasparov
